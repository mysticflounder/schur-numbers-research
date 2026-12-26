# Independently enumerate every triple. Test insertion by sum-freeness.
use strict;
use warnings;

sub sum_free {
    my %in = map { $_ => 1 } @_;
    for my $x (@_) {
        for my $y (@_) {
            return 0 if $in{$x + $y};
        }
    }
    return 1;
}

my $count = 0;
my @rows;
for my $u (1 .. 543) {
    for my $v ($u + 1 .. 544) {
        for my $w ($v + 1 .. 545) {
            ++$count;
            # At 364 there is no half blocker. Doubling 182 gives 364.
            next unless $u == 182 || $v == 182 || $w == 182
                || $u == 364 || $v == 364 || $w == 364
                || $v - $u == 364 || $w - $u == 364 || $w - $v == 364
                || $u + $v == 364 || $u + $w == 364 || $v + $w == 364;
            my @sites = ($u, $v, $w, 546);
            next unless sum_free(@sites);
            my %in = map { $_ => 1 } @sites;
            # Generate potential low endpoints, including those blocked by 546.
            # Filter using the ordinary sum equation before accepting a pair.
            my %possible;
            for my $x (@sites) {
                for my $y (@sites) {
                    $possible{$x - $y} = $possible{$x + $y} = 1;
                }
                $possible{$x / 2} = 1;
            }
            my @D = sort { $a <=> $b } grep {
                0 < $_ && $_ < 273 && int($_) == $_ && !$in{$_} && !$in{546 - $_}
                    && !sum_free(@sites, $_) && !sum_free(@sites, 546 - $_)
            } keys %possible;
            next if @D < 3 || !($in{182} || $in{364} || grep { $_ == 182 } @D);
            my $hit = ($u <= 161 && (grep { $_ % 2 == 0 && $_ <= 322 } @sites)
                && (grep { $_ % 3 == 0 && $_ <= 483 } @sites)) ? 1 : 0;
            push @rows, join(" ", @sites[0..2], $hit, @D);
        }
    }
}
print "$count\n";
print "$_\n" for sort @rows;
