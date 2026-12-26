# Count terminal triples by generating necessary obstructions at 182.
use strict;
use warnings;

my (%seen, @rows);

sub check {
    my ($u, $v, $w) = sort { $a <=> $b } @_;
    return if $u == $v || $v == $w;
    return if $seen{($u * 546 + $v) * 546 + $w}++;

    my @A = ($u, $v, $w);
    my %member = map { $_ => 1 } (@A, 546);
    my %blocked;
    for my $x (@A) {
        $blocked{$x / 2} = 1 if $x % 2 == 0;
        for my $y (@A) {
            return if $member{$x + $y};
            $blocked{$x + $y} = 1 if $x + $y < 546;
            $blocked{$x - $y} = 1 if $x > $y;
        }
    }
    my @D = sort { $a <=> $b } grep {
        $_ < 273 && $blocked{546 - $_} && !$member{$_} && !$member{546 - $_}
    } keys %blocked;
    return if @D < 3;
    return unless $member{182} || $member{364} || ($blocked{182} && $blocked{364});

    my $hit = 1;
    for my $j (1 .. 3) {
        $hit = 0 unless grep { $_ % $j == 0 && $_ <= 161 * $j } @A;
    }
    push @rows, join(" ", @A, $hit, @D);
}

# Either 182 or 364 occurs, or 182 is a sum, positive difference or half.
for my $h (91, 182, 364) {
    for my $u (1 .. 544) {
        for my $v ($u + 1 .. 545) {
            check($h, $u, $v);
        }
    }
}
for my $u (1 .. 544) {
    for my $v ($u + 1 .. 545) {
        next unless $u + $v == 182 || $v - $u == 182;
        check($u, $v, $_) for 1 .. 545;
    }
}

print scalar(keys %seen), "\n";
print "$_\n" for sort @rows;
