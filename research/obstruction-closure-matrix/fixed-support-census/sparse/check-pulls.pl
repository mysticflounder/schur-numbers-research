# Verify each NoFive certificate from all x+y=z, including repeated summands.
# No folded-triple pruning or search is needed.
use strict;
use warnings;
use FindBin;

my %remaining;
open my $rows, '-|', $^X, "$FindBin::Bin/blockers.pl" or die "$!";
my $head = <$rows>;
while (<$rows>) {
    my ($u, $v, $w, $hit, @D) = split;
    next unless $hit;
    die "not three doubly blocked pairs" unless @D == 3;
    $remaining{"$u $v $w"} = \@D;
}
close $rows or die "blockers failed";
my $n = scalar keys %remaining;
my (%lengths, $pulls, $checked);
open my $proof, '<', "$FindBin::Bin/pulls.txt" or die "$!";
while (<$proof>) {
    my @data = split;
    die "bad number" if grep { !/^[1-9][0-9]{0,2}$/ } @data;
    my @A = splice @data, 0, 3;
    my $D = delete $remaining{"@A"} or die "unexpected triple @A";
    die "bad certificate for @A" unless @data && @data % 4 == 0;
    $lengths{scalar(@data) / 4}++;
    my %class;
    my $closed = 0;
    while (@data) {
        die "redundant step" if $closed;
        my ($u, @pick) = splice @data, 0, 4;
        die "bad multiplier" unless $u <= 272;
        ++$pulls;
        # Store lists of actually equal sites for each signed residue.
        my %site;
        for my $x (@A) {
            $site{$x} = $site{546 - $x} = [546 - $x];
        }
        for my $j (0 .. 2) {
            my $d = $D->[$j];
            my $p = $pick[$j];
            die "bad orientation" unless $p == $d || $p == 546 - $d;
            $site{$d} = $site{546 - $d} = [$p];
        }
        my @at;
        for my $i (1 .. 161) {
            my $r = ($i * $u) % 546;
            die "zero residue" unless $r;
            my $raw = $site{$r} // [$r, 546 - $r];
            $at[$i] = [map { @{$class{$_} // [$_]} } @$raw];
        }

        my $common;
        for my $x (1 .. 80) {
            TRIPLE: for my $y ($x .. 161 - $x) {
                ++$checked;
                my %same = map { $_ => 1 } (@{$at[$x]}, @{$at[$y]}, @{$at[$x + $y]});
                for my $d (@$D) {
                    next TRIPLE if $same{$d} && $same{546 - $d};
                }
                for my $p (keys %same) {
                    for my $q (keys %same) {
                        next TRIPLE if $same{$p + $q};
                    }
                }
                if (!defined $common) {
                    $common = \%same;
                } else {
                    for my $p (keys %$common) {
                        delete $common->{$p} unless $same{$p};
                    }
                }
            }
        }
        if (!defined $common) {
            $closed = 1;
        } else {
            my @sites = keys %$common;
            die "step forces no equality" unless @sites >= 2;
            $class{$_} = \@sites for @sites;
        }
    }
    die "unclosed triple @A" unless $closed;
}
close $proof or die "$!";
die "missing certificates" if %remaining;
print "$n terminal triples checked, $pulls pullbacks, $checked ordinary sums\n";
for my $len (sort keys %lengths) {
    print "$lengths{$len} certificates of length $len\n";
}
