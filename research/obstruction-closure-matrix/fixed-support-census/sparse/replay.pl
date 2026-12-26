# Compare the sorted rows and verify the claimed parametric family and exceptions.
use strict;
use warnings;
use FindBin;
use Digest::SHA qw(sha256_hex);

sub run {
    my ($name) = @_;
    open my $pipe, '-|', $^X, "$FindBin::Bin/$name.pl" or die "$name: $!";
    my $n = <$pipe>;
    chomp $n;
    my @rows = <$pipe>;
    close $pipe or die "$name failed";
    print "$name visited $n triples\n";
    return join("", @rows);
}

my $raw = run("blockers");
die "two enumerations differ" unless $raw eq run("direct");
my @rows = split /\n/, $raw;
print scalar(@rows), " identical rows, sha256 ", sha256_hex($raw), "\n";
my (%counts, %hits);
for my $row (@rows) {
    my ($u, $v, $w, $hit, @D) = split / /, $row;
    $counts{scalar @D}[$hit]++;
    if ($hit) {
        die "repeated terminal set" if exists $hits{"$u $v $w"};
        $hits{"$u $v $w"} = join(" ", @D);
    }
}
for my $n (sort keys %counts) {
    printf "%d blocked pairs, %d fail APs, %d hit APs\n",
        $n, $counts{$n}[0] // 0, $counts{$n}[1] // 0;
}
print scalar(keys %hits), " triples hit all three APs\n";
for my $x (map { 2 * $_ } 1 .. 45) {
    my $k = join(" ", $x, 182 - $x, 182 + $x);
    my $y = 182 + 2 * $x;
    $y = 546 - $y if $y > 273;
    my $d = join(" ", sort { $a <=> $b } (182 - 2 * $x, 182, $y));
    die "family mismatch $k" unless exists $hits{$k} && delete($hits{$k}) eq $d;
}
print "45 parametric rows verified. Remaining A | D\n";
for my $k (sort keys %hits) {
    print "$k | $hits{$k}\n";
}
