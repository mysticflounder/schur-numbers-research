# Count distinct A, supports and the divisibility of the split labels.
use strict;
use warnings;

my (%rows, %aset, %support, %d7, %d13, %both);
while (<>) {
    my @D=split;
    my @A=splice @D, 0, 4;
    my @S=sort { $a <=> $b } (@D, map { $_ <= 272 ? $_ : 546 - $_ } @A);
    my $s=scalar @S;
    $rows{$s}++;
    $aset{$s}{"@A"}=1;
    $support{$s}{"@S"}=1;
    my $seven=!(grep { $_ % 7 } @S);
    my $thirteen=!(grep { $_ % 13 } @S);
    $d7{$s}+=$seven;
    $d13{$s}+=$thirteen;
    $both{$s}+=($seven && $thirteen);
}
for my $s (sort {$a<=>$b} keys %rows) {
    printf "s=%d rows=%d distinct_A=%d distinct_supports=%d rows_on_7=%d rows_on_13=%d rows_on_both=%d\n",
        $s,$rows{$s},scalar(keys %{$aset{$s}}),scalar(keys %{$support{$s}}),
        $d7{$s},$d13{$s},$both{$s};
}
