import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2466049 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2039929) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 17046839422) (lf 2885984291) (lf 2885984291)) (lf 516143) (lf 52233044189267)) (node (node (lf 385041) (lf 3326217) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 125358553464916) (lf 128104984289447) (lf 128104984289447)) (lf 8412634141899923931268) (lf 122610245099727)) (node (node (lf 6641530511650192507012) (lf 3342673) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243495) (lf 129207314768067) (lf 60480119652390)) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 5704933443) (lf 8389533773))) (node (node (node (lf 873787397950718084) (lf 17181941948) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078338083) (lf 102265856147496) (lf 29140078338083) (lf 29140078338083)) (lf 139650796044446) (lf 53332555817045)) (node (node (lf 927837191354318982) (lf 3277077) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 128657491050586) (lf 1400875) (lf 1400875)) (lf 118211393167559) (lf 53332622934096)) (node (node (lf 118208171548823) (lf 3244397) (lf 118208171548823) (lf 118208171548823)) (lf 7583703087) (lf 114362968260804) (lf 62129454227529)) (node (node (lf 10537361557) (lf 14228185172) (lf 10537361557) (lf 10537361557)) (lf 279256166205636634) (lf 414377900465750036) (lf 69826572574767))) (node (node (node (lf 1237127) (lf 17114718399) (lf 1237127) (lf 1237127)) (node (lf 125905692598437) (lf 119858847760436) (lf 125905692598437) (lf 125905692598437)) (lf 6644342851) (lf 105180088500219139439820828)) (node (node (lf 3422740499) (lf 3309861) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 131957099724906) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147973) (lf 1153045214162190496)) (node (node (lf 119307817394327) (lf 139269) (lf 119307817394327) (lf 119307817394327)) (lf 3557187603) (lf 13893198023) (lf 132506789159081)) (node (node (lf 6375858207) (lf 16912539772) (lf 6375858207) (lf 6375858207)) (lf 4094124061) (lf 51682885550102) (lf 1144046262788374734))) (node (node (node (lf 368645) (lf 1157564759124345056) (lf 368645) (lf 368645)) (node (lf 319523) (lf 136351925076026) (lf 319523) (lf 319523)) (lf 55531042054213) (lf 69825364451407)) (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (lf 499757) (lf 1663051) (lf 6778560549)) (node (node (lf 1269787) (lf 14362001413) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 101553310987325458780586000) (lf 15973834922)) (node (node (lf 53328528793625) (lf 14362484822) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665309) (lf 136904298930389) (lf 132506789224625)))) (node (node (node (node (lf 548883) (lf 16712016089) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 109961363914776) (lf 3422871587) (lf 3422871587)) (lf 8523341855) (lf 52232909905947)) (node (node (lf 647199) (lf 3260685) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 138552693194836) (lf 97318121808009) (lf 97318121808009)) (lf 1630279) (lf 140202699612319)) (node (node (lf 1237015) (lf 3342675) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 5436448843) (lf 1908841)) (node (node (lf 2214830107) (lf 1187975) (lf 2214830107) (lf 2214830107)) (lf 101716906541208) (lf 5839151123) (lf 13429788193594113032236))) (node (node (node (lf 303109) (lf 69826438225983) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 119858042454056) (lf 55528894308389) (lf 55528894308389)) (lf 4228358177) (lf 51133398294605)) (node (node (lf 401425) (lf 3227927) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 139652607492186) (lf 58827831861283) (lf 58827831861283)) (lf 963883583378350214) (lf 53332488618016)) (node (node (lf 963857191877664902) (lf 3211631) (lf 963857191877664902) (lf 963857191877664902)) (lf 91882494582086001678942224) (lf 6376005711) (lf 66528037642313)) (node (node (lf 12684861589) (lf 14630838362) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 118761551593620) (lf 69826438324303))) (node (node (node (lf 40134926082057) (lf 141304359002361) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 131953475846196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 3615931174303144902723) (lf 53332690034775)) (node (node (lf 3025491222364862709779) (lf 3260715) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053944578930204834) (lf 136355548954736) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 114912455598217) (lf 6778806307)) (node (node (lf 101715631349909) (lf 10200743941) (lf 101715631349909) (lf 101715631349909)) (lf 3959840803) (lf 16040714439) (lf 1117020815994978472)) (node (node (lf 12819112095) (lf 10201735192) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 999917878962077846) (lf 1144045712696787118))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (node (lf 95668787273862) (lf 117661166649416) (lf 95668787273862) (lf 95668787273862)) (lf 97926681115943859833552900) (lf 105784551419033653416149022)) (node (node (lf 83418980732527781374738436) (lf 3162439) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879686309) (lf 12175256455500821782594) (lf 15571132580)) (node (node (lf 10404224882845128286226) (lf 15033171973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366241058964) (lf 123709085573321) (lf 7584178277)) (node (node (lf 6509830173) (lf 15033573472) (lf 6509830173) (lf 6509830173)) (lf 139100905971885) (lf 136903762026649) (lf 1085498367650955440)))) (node (node (node (node (lf 1335429) (lf 136904835801273) (lf 1335429) (lf 1335429)) (node (lf 3615787041520735256611) (lf 123155503644696) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823216705583) (lf 414381199000682522)) (node (node (lf 1433745) (lf 3211535) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 125358687682646) (lf 128105521225897) (lf 128105521225897)) (lf 5302198343) (lf 8265145767599913156766)) (node (node (lf 47830836387863) (lf 3162463) (lf 47830836387863) (lf 47830836387863)) (lf 12819226795) (lf 6241787981) (lf 7047258153)) (node (node (lf 2214830101) (lf 11275395112) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 1744981) (lf 1957999))) (node (node (node (lf 1351813) (lf 69826371108926) (lf 1351813) (lf 1351813)) (node (lf 88255274414894044026257412) (lf 131952670539816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4161241120) (lf 68725718605853)) (node (node (lf 1450129) (lf 3244315) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 136354475212896) (lf 102816082665643) (lf 102816082665643)) (lf 40136939708425) (lf 141302345490593)) (node (node (lf 13745439023113) (lf 3342703) (lf 13745439023113) (lf 13745439023113)) (lf 132503030833321) (lf 6375989319) (lf 136905372803301)) (node (node (lf 2214846487) (lf 15301927012) (lf 2214846487) (lf 2214846487)) (lf 104466222637226) (lf 1761367) (lf 110621361578709332567638062))) (node (node (node (lf 110512261243017) (lf 141304358969569) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368103) (lf 109963645616186) (lf 1368103) (lf 1368103)) (lf 111063963566275) (lf 53332690001999)) (node (node (lf 84672462880915) (lf 3244337) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 139654620758136) (lf 3020251173) (lf 3020251173)) (lf 128107668971721) (lf 7181459523)) (node (node (lf 101715631349897) (lf 12080021509) (lf 101715631349897) (lf 101715631349897)) (lf 29140480991253) (lf 53331750412365) (lf 7449960523)) (node (node (lf 14966579355) (lf 12080783412) (lf 14966579355) (lf 14966579355)) (lf 4094074909) (lf 119311441764505) (lf 62129856716849))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 128656283091016) (lf 26940786663433) (lf 26940786663433)) (lf 117111747289283) (lf 123710025195727)) (node (node (lf 117108257235091) (lf 3162443) (lf 117108257235091) (lf 117108257235091)) (lf 1433647) (lf 120410416455883) (lf 127558718357668)) (node (node (lf 102815008792731) (lf 15704342533) (lf 102815008792731) (lf 102815008792731)) (lf 3422871575) (lf 132505178579145) (lf 8389484645)) (node (node (lf 123705863954585) (lf 15704662122) (lf 123705863954585) (lf 123705863954585)) (lf 1135011022429913244) (lf 136903761928345) (lf 811091)))) (node (node (node (node (lf 1597575) (lf 8389361724) (lf 1597575) (lf 1597575)) (node (lf 93469629776035) (lf 136349643374616) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866543) (lf 14899962010)) (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 138552827412566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5839118407) (lf 53332690051153)) (node (node (lf 5838725143) (lf 3318163) (lf 5838725143) (lf 5838725143)) (lf 16040583343) (lf 761933) (lf 8121032777)) (node (node (lf 6241361941) (lf 12483354682) (lf 6241361941) (lf 6241361941)) (lf 33539064487963) (lf 51132995510293) (lf 8523751535))) (node (node (node (lf 188423) (lf 17249067199) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 68725987057741)) (node (node (lf 1812111379) (lf 3244321) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 131956697071716) (lf 129205167038635) (lf 129205167038635)) (lf 360328107062231048) (lf 1013431976446263456)) (node (node (lf 13745371906056) (lf 57349) (lf 13745371906056) (lf 13745371906056)) (lf 1080961228892078224) (lf 14027448523) (lf 136904835899561)) (node (node (lf 4228112411) (lf 16107233392) (lf 4228112411) (lf 4228112411)) (lf 104466155389082) (lf 52232641372183) (lf 140203907735759))) (node (node (node (lf 237585) (lf 141304224686305) (lf 237585) (lf 237585)) (node (lf 3154452519) (lf 123157785346106) (lf 3154452519) (lf 3154452519)) (lf 46734412128323) (lf 69825498701855)) (node (node (lf 29139004465171) (lf 3195197) (lf 29139004465171) (lf 29139004465171)) (lf 4094042157) (lf 8560226109437932765320) (lf 6778806309)) (node (node (lf 7969822190145161576596) (lf 13422362629) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32988905898004) (lf 53331750395977) (lf 61030076801067)) (node (node (lf 8191210140627843104918) (lf 13422960712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 136903762043081) (lf 132507192074449))) (node (node (node (lf 1679517) (lf 3178761) (lf 1679517) (lf 1679517)) (node (lf 468396903785332744) (lf 139651399532616) (lf 468396903785332744) (lf 468396903785332744)) (lf 125907840344261) (lf 140202833862871)) (node (node (lf 99516339658901) (lf 3342667) (lf 99516339658901) (lf 99516339658901)) (lf 7449485359) (lf 129207314784459) (lf 7449894951)) (node (node (lf 120409073885339) (lf 16643981317) (lf 120409073885339) (lf 120409073885339)) (lf 4161159190) (lf 8855378520966094717072) (lf 8389484589)) (node (node (lf 1008894837821472912) (lf 16644186232) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 516155) (lf 9150562459341049888920) (lf 2089209))))) (node (node (node (node (node (lf 548869) (lf 17249018089) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 92369177608216) (lf 3422855203) (lf 3422855203)) (lf 516127) (lf 52233044189211)) (node (node (lf 647185) (lf 3178765) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 128657088397396) (lf 128105521160359) (lf 128105521160359)) (lf 8412670170696942895236) (lf 140202699612375)) (node (node (lf 7822122132367603810436) (lf 3162451) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449468967) (lf 981897982156300482) (lf 57181181886502)) (node (node (lf 837756402579759250) (lf 17046741118) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 5704933395) (lf 8389533741))) (node (node (node (lf 1089541) (lf 2072764) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 109962437656616) (lf 55528894275619) (lf 55528894275619)) (lf 139650795946142) (lf 53332555817037)) (node (node (lf 1187857) (lf 3326229) (lf 1187857) (lf 1187857)) (node (lf 58826892337187) (lf 131956025983066) (lf 58826892337187) (lf 58826892337187)) (lf 118211393151171) (lf 53332622934048)) (node (node (lf 118208171532435) (lf 3309933) (lf 118208171532435) (lf 118208171532435)) (lf 3288703017) (lf 1695823) (lf 66527500738633)) (node (node (lf 12684861595) (lf 14362001415) (lf 12684861595) (lf 12684861595)) (lf 279256166205571098) (lf 50583239688212) (lf 8523735147))) (node (node (node (lf 1368199) (lf 17114587327) (lf 1368199) (lf 1368199)) (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (lf 5033746499) (lf 105181121531399715726917660)) (node (node (lf 5570224147) (lf 3162411) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 136355146301546) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107132035271) (lf 827491)) (node (node (lf 119307280507017) (lf 1187845) (lf 119307280507017) (lf 119307280507017)) (lf 483379) (lf 14966972619) (lf 136904835670185)) (node (node (lf 3468267126628559306774) (lf 17046683655) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 8389107771) (lf 423386199232135190) (lf 1144046262788374702))) (node (node (node (lf 630789) (lf 1157564758855909600) (lf 630789) (lf 630789)) (node (lf 385063) (lf 138550948364346) (lf 385063) (lf 385063)) (lf 55531042086981) (lf 69825364451359)) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (lf 11879686315) (lf 58829979623499) (lf 468429893160960036)) (node (node (lf 50031738724379) (lf 14362386518) (lf 50031738724379) (lf 50031738724379)) (lf 103366442524836) (lf 101553901283135817486237712) (lf 130857655943338)) (node (node (lf 6509830175) (lf 14630469649) (lf 6509830175) (lf 6509830175)) (lf 139100906021045) (lf 123709622493337) (lf 141303419117745)))) (node (node (node (node (lf 548899) (lf 16712016057) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 116558433779736) (lf 6644097059) (lf 6644097059)) (lf 4228341807) (lf 423388948615282762)) (node (node (lf 647215) (lf 3293453) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 139652204838996) (lf 128104984289445) (lf 128104984289445)) (lf 47833655337027) (lf 140202699579599)) (node (node (lf 1677910035) (lf 3195229) (lf 1677910035) (lf 1677910035)) (lf 12819243183) (lf 5167996997) (lf 7584161893)) (node (node (lf 1946378261) (lf 10200743943) (lf 1946378261) (lf 1946378261)) (lf 136351858458792) (lf 6107586627) (lf 13429734147099646853164))) (node (node (node (lf 565253) (lf 8523726942) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 123156577386536) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 68725718605909)) (node (node (lf 663569) (lf 3277079) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 125359358771296) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 963883583311200390) (lf 123710025179345)) (node (node (lf 963857191810515078) (lf 3244399) (lf 963857191810515078) (lf 963857191810515078)) (lf 97318524526761) (lf 7449747535) (lf 66528037642281)) (node (node (lf 846764701413228692) (lf 15033171975) (lf 846764701413228692) (lf 846764701413228692)) (lf 105016045559963) (lf 14497259668) (lf 69826438324271))) (node (node (node (lf 79790579942186610048679940) (lf 141304359002353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 136351522422836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13356277955) (lf 53332690034767)) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 138554572243056) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107668906181) (lf 876643)) (node (node (lf 119307817394325) (lf 10201636888) (lf 119307817394325) (lf 119307817394325)) (lf 3959840787) (lf 16040845519) (lf 1117024664621220008)) (node (node (lf 14966595743) (lf 11274616849) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 123709622509781) (lf 1974385))) (node (node (node (lf 9887797121271134814212) (lf 3195139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 95668720124038) (lf 119860189937736) (lf 95668720124038) (lf 95668720124038)) (lf 112713432342723) (lf 105785658228184424664121374)) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12685025453) (lf 12175328513094859710530) (lf 127558718357668)) (node (node (lf 10404368998033204142098) (lf 15033475168) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 132505178595529) (lf 8389533803)) (node (node (lf 6509830169) (lf 15301640209) (lf 6509830169) (lf 6509830169)) (lf 139100905971869) (lf 136904298930377) (lf 1153054011731607728)))) (node (node (node (node (lf 1597573) (lf 1153058409375531192) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 125354526933016) (lf 11208532131) (lf 11208532131)) (lf 69823216705567) (lf 423388398255423514)) (node (node (lf 1695889) (lf 3244303) (lf 1695889) (lf 1695889)) (node (lf 128105521160329) (lf 128657222615126) (lf 128105521160329) (lf 128105521160329)) (lf 5839069255) (lf 9371954918371161194654)) (node (node (lf 5838675991) (lf 3211615) (lf 5838675991) (lf 5838675991)) (lf 16040452267) (lf 663629) (lf 8121098345)) (node (node (lf 4093911069) (lf 12080021511) (lf 4093911069) (lf 4093911069)) (lf 34638710399027) (lf 51132995625029) (lf 7584211051))) (node (node (node (lf 1613957) (lf 69826371108926) (lf 1613957) (lf 1613957)) (node (lf 95119098552483) (lf 136350717116456) (lf 95119098552483) (lf 95119098552483)) (lf 34088887386144) (lf 53332555767885)) (node (node (lf 1712273) (lf 3277083) (lf 1712273) (lf 1712273)) (node (lf 129204361732267) (lf 138553498501216) (lf 129204361732267) (lf 129204361732267)) (lf 44535120453641) (lf 141302345441441)) (node (node (lf 18143619768329) (lf 3252619) (lf 18143619768329) (lf 18143619768329)) (lf 797232803100295312) (lf 7449731143) (lf 132506789388489)) (node (node (lf 4228128799) (lf 15704342535) (lf 4228128799) (lf 4228128799)) (lf 104466222637210) (lf 52232641470535) (lf 140203907735787))) (node (node (node (lf 6198790635083801870468) (lf 141304358904033) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751782947) (lf 116560715481146) (lf 2751782947) (lf 2751782947)) (lf 1613893) (lf 69825498701911)) (node (node (lf 1220629) (lf 3260721) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 139654889193596) (lf 4094009387) (lf 4094009387)) (lf 128107668906121) (lf 7181459491)) (node (node (lf 119309428007049) (lf 12080685108) (lf 119309428007049) (lf 119309428007049)) (lf 32988906012708) (lf 53331750412361) (lf 7449960491)) (node (node (lf 12819095703) (lf 12482723857) (lf 12819095703) (lf 12819095703)) (lf 8389107765) (lf 123709622509769) (lf 7583965233))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (node (lf 57727649128487) (lf 131954818023496) (lf 57727649128487) (lf 57727649128487)) (lf 125907840311491) (lf 140202833862875)) (node (node (lf 99516339626131) (lf 3195211) (lf 99516339626131) (lf 99516339626131)) (lf 3288719403) (lf 129206509478091) (lf 7449944103)) (node (node (lf 120407194837147) (lf 15704563818) (lf 120407194837147) (lf 120407194837147)) (lf 4228177943) (lf 132506252353741) (lf 7181475917)) (node (node (lf 123705863938201) (lf 16107044881) (lf 123705863938201) (lf 123705863938201)) (lf 1135011022429847708) (lf 9150593986187843240136) (lf 811059)))) (node (node (node (node (lf 1335443) (lf 2097405) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 138548666662936) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 122060489179290)) (node (node (lf 1433759) (lf 3178773) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 139652339056726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98530627489893313900199942) (lf 53332690051105)) (node (node (lf 84023517438318590189256710) (lf 3342687) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8781505959783715651750) (lf 14027432139) (lf 8121032745)) (node (node (lf 6241624093) (lf 13422362631) (lf 6241624093) (lf 6241624093)) (lf 34638576050203) (lf 50583239802948) (lf 7584211023))) (node (node (node (lf 319495) (lf 141304358887647) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 109963242962996) (lf 125905692565667) (lf 125905692565667)) (lf 4765294659) (lf 68725987057693)) (node (node (lf 3422724115) (lf 3277089) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 136354743648356) (lf 102816082649251) (lf 102816082649251)) (lf 468414498119122952) (lf 1153045214564909216)) (node (node (lf 17593863946248) (lf 1105925) (lf 17593863946248) (lf 17593863946248)) (lf 434227) (lf 14027448519) (lf 128108474212521)) (node (node (lf 6375596059) (lf 16643981319) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 51682885648454) (lf 140203907735727))) (node (node (node (lf 368657) (lf 141303956250849) (lf 368657) (lf 368657)) (node (lf 335911) (lf 125356808634426) (lf 335911) (lf 335911)) (lf 55531042021443) (lf 52232909938767)) (node (node (lf 46731190509587) (lf 3277117) (lf 46731190509587) (lf 46731190509587)) (lf 401453) (lf 8560262138234951729288) (lf 55531981545509)) (node (node (lf 7969822186296669536392) (lf 13422862408) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447589) (lf 62127843418185) (lf 495454789460115498)) (node (node (lf 1318945) (lf 14227767313) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 119311441666201) (lf 132507192074417))) (node (node (node (lf 1679533) (lf 3211529) (lf 1679533) (lf 1679533)) (node (lf 468400752277372936) (lf 117661971955796) (lf 468400752277372936) (lf 468400752277372936)) (lf 125908377215173) (lf 123710025162911)) (node (node (lf 117108525703317) (lf 3178833) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 120410416439491) (lf 6644359207)) (node (node (lf 102815008776339) (lf 16644087928) (lf 102815008776339) (lf 102815008776339)) (lf 3355754518) (lf 8855446076609906966672) (lf 8389533797)) (node (node (lf 1008894837687255184) (lf 16912449553) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228341807) (lf 9150593986187843141784) (lf 2040023))))) (node (node (node (node (node (lf 286727) (lf 17249018073) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 98966247473176) (lf 6644080675) (lf 6644080675)) (lf 1040447) (lf 51133398278219)) (node (node (lf 385031) (lf 3195149) (lf 385031) (lf 385031)) (node (lf 128104447402121) (lf 131955623329876) (lf 128104447402121) (lf 128104447402121)) (lf 8412670172895966150788) (lf 122610245099679)) (node (node (lf 7822230220957683957892) (lf 3195219) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449600047) (lf 1053955576194228418) (lf 60480119423014)) (node (node (lf 981871590655615122) (lf 1187847) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 6107619411) (lf 8389435469))) (node (node (node (lf 73733) (lf 17181941948) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 116559507521576) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 68725987057755)) (node (node (lf 139273) (lf 3162391) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 136354072559706) (lf 58827831877675) (lf 58827831877675)) (lf 927851487757353094) (lf 436900847076114464)) (node (node (lf 711652314142883974) (lf 3342701) (lf 711652314142883974) (lf 711652314142883974)) (lf 7583703085) (lf 5436465227) (lf 66527500738601)) (node (node (lf 10805813397) (lf 14362402902) (lf 10805813397) (lf 10805813397)) (lf 270248416591036442) (lf 119311307415701) (lf 7449960527))) (node (node (node (lf 1630343) (lf 140203773386943) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 125356405981236) (lf 125906229502117) (lf 125906229502117)) (lf 5570617411) (lf 105181121517887267174711324)) (node (node (lf 3422773267) (lf 3195179) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 138554169589866) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013061) (lf 7181475939)) (node (node (lf 119309428007063) (lf 1089553) (lf 119309428007063) (lf 119309428007063)) (lf 417827) (lf 16040714443) (lf 1117024664621449416)) (node (node (lf 10805829787) (lf 17046757502) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 14967054551) (lf 1080995317913600174))) (node (node (node (lf 368669) (lf 1157563659344281824) (lf 368669) (lf 368669)) (node (lf 96218610196643) (lf 139650460008506) (lf 96218610196643) (lf 96218610196643)) (lf 97926090784102505085681668) (lf 69825364418639)) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (lf 11611234469) (lf 58829979639883) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 14630469637) (lf 50031738740763) (lf 50031738740763)) (lf 103366442524820) (lf 101553901350691461298487312) (lf 15772237994)) (node (node (lf 2214830105) (lf 14630920282) (lf 2214830105) (lf 2214830105)) (lf 139100906021037) (lf 136903762026697) (lf 1153054011731804368)))) (node (node (node (node (lf 9518817198302440767492) (lf 16711884985) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422904355) (lf 117657945423896) (lf 3422904355) (lf 3422904355)) (lf 4228341791) (lf 423388948615282714)) (node (node (lf 9961593105864873607174) (lf 3326221) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 119861129461846) (lf 128105521160357) (lf 128105521160357)) (lf 4899528771) (lf 140202699579551)) (node (node (lf 47830433718291) (lf 3277149) (lf 47830433718291) (lf 47830433718291)) (lf 16040468655) (lf 630859) (lf 8121032805)) (node (node (lf 4093878299) (lf 10201653272) (lf 4093878299) (lf 4093878299)) (lf 136351858458776) (lf 6107586579) (lf 13429788193594112835628))) (node (node (node (lf 1122437) (lf 8523726910) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 125355600674856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094042145) (lf 51133398294557)) (node (node (lf 1187977) (lf 3162395) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 128657893703776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1646665) (lf 141302345490649)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 132503030849709) (lf 6375989323) (lf 62129453998121)) (node (node (lf 1302559) (lf 15033491552) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 118761551593620) (lf 8523735119))) (node (node (node (lf 79791760533807327459983364) (lf 141304359002337) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 138550545711156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 69825498701915)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 139654083887216) (lf 1417261) (lf 1417261)) (lf 119310502109321) (lf 811075)) (node (node (lf 119307280490633) (lf 11274616837) (lf 119307280490633) (lf 119307280490633)) (lf 1482805) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 10671579287) (lf 11275477032) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 119311441764553) (lf 7584211025))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 117111478853827) (lf 105785658223678075989245982)) (node (node (lf 86321931657363) (lf 3227975) (lf 86321931657363) (lf 86321931657363)) (lf 12684992677) (lf 12175328519692063703115) (lf 127558718357668)) (node (node (lf 10404369013426501156891) (lf 15301640197) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228276263) (lf 132506252353743) (lf 7584178253)) (node (node (lf 87046200935750735069642768) (lf 15302008932) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 851282596235411612) (lf 123709622395033) (lf 9445818464106941382832)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 128653061865496) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 122610245001371)) (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 131955757547606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5302181955) (lf 9371954918370892693662)) (node (node (lf 47830836371475) (lf 3244383) (lf 47830836371475) (lf 47830836371475)) (lf 12819226791) (lf 6241755205) (lf 7584161865)) (node (node (lf 6241394717) (lf 12080701492) (lf 6241394717) (lf 6241394717)) (lf 34638710399019) (lf 51132995624981) (lf 69826572574827))) (node (node (node (lf 1105927) (lf 17249067247) (lf 1105927) (lf 1105927)) (node (lf 99517145063587) (lf 138549740404776) (lf 99517145063587) (lf 99517145063587)) (lf 4161142816) (lf 68725987057749)) (node (node (lf 1204243) (lf 3178785) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 139653010145376) (lf 102815948431523) (lf 102815948431523)) (lf 44535120437257) (lf 141302345375905)) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (lf 1080961229026328720) (lf 7449862223) (lf 132506789388457)) (node (node (lf 6375612447) (lf 15704580202) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 52232641470487) (lf 132507192090831))) (node (node (node (lf 7379382255801213173892) (lf 141304224751857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751782947) (lf 117660227125306) (lf 2751782947) (lf 2751782947)) (lf 46734143692867) (lf 53332690001951)) (node (node (lf 29138736029715) (lf 3309873) (lf 29138736029715) (lf 29138736029715)) (lf 368683) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 6789122479188201341064) (lf 12482723845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32988906012692) (lf 62127843434569) (lf 7181459531)) (node (node (lf 14966579351) (lf 12483436602) (lf 14966579351) (lf 14966579351)) (lf 8389107757) (lf 136904298930391) (lf 508967238012370992))) (node (node (node (lf 1417349) (lf 3326211) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 136352864600136) (lf 26940786647049) (lf 26940786647049)) (lf 125908377182403) (lf 123710025195679)) (node (node (lf 117108525670547) (lf 3244363) (lf 117108525670547) (lf 117108525670547)) (lf 3288719399) (lf 120410282221763) (lf 7047012391)) (node (node (lf 102814874558611) (lf 16107044869) (lf 102814874558611) (lf 102814874558611)) (lf 34088216215574) (lf 132506252353737) (lf 7181475885)) (node (node (lf 725166411895472272) (lf 16107315312) (lf 725166411895472272) (lf 725166411895472272)) (lf 1135011022027194524) (lf 8265118743802991411352) (lf 679987)))) (node (node (node (node (lf 1597587) (lf 17181941948) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 139648178307096) (lf 29139809902627) (lf 29139809902627)) (lf 105015844126878) (lf 14698496154)) (node (node (lf 1695903) (lf 3195157) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 123159932829786) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 113812943986883) (lf 53332689952801)) (node (node (lf 87421443301523) (lf 3178861) (lf 87421443301523) (lf 87421443301523)) (lf 1450033) (lf 13758980293) (lf 7047028777)) (node (node (lf 3394471143134332141588) (lf 13422878792) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 2287666513556575436826) (lf 50583239802900) (lf 7584210991))) (node (node (node (lf 581639) (lf 141304358756543) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 116560312827956) (lf 125906229436579) (lf 125906229436579)) (lf 5033730115) (lf 68725718556749)) (node (node (lf 5570207763) (lf 3178789) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 138553766936676) (lf 129204361715875) (lf 129204361715875)) (lf 468418346611163144) (lf 1153045214564843680)) (node (node (lf 17593863929864) (lf 1089543) (lf 17593863929864) (lf 17593863929864)) (lf 3959857203) (lf 14966989007) (lf 136905372803273)) (node (node (lf 4228112407) (lf 16644104312) (lf 4228112407) (lf 4228112407)) (lf 4094124085) (lf 51682885648406) (lf 140203773485263))) (node (node (node (lf 630801) (lf 1157564759124410608) (lf 630801) (lf 630801)) (node (lf 3154436131) (lf 128655343566906) (lf 3154436131) (lf 3154436131)) (lf 46734412161093) (lf 69825364451415)) (node (node (lf 46732801122323) (lf 3309885) (lf 46732801122323) (lf 46732801122323)) (lf 4094009381) (lf 8560262142083443769480) (lf 7047258181)) (node (node (lf 7969822190145161576584) (lf 14227767301) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 62128917192781) (lf 131407411765419)) (node (node (lf 2214846493) (lf 14228267092) (lf 2214846493) (lf 2214846493)) (lf 95509714816837451367415836) (lf 136903762043033) (lf 141303419314385))) (node (node (node (lf 918828892453732484) (lf 3227913) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 468400752277356552) (lf 119860995244116) (lf 468400752277356552) (lf 468400752277356552)) (lf 125908377247941) (lf 140202833862863)) (node (node (lf 117110136316053) (lf 3211601) (lf 117110136316053) (lf 117110136316053)) (lf 4228243499) (lf 129206509461699) (lf 7449665575)) (node (node (lf 120407194820755) (lf 16912449541) (lf 120407194820755) (lf 120407194820755)) (lf 4161060886) (lf 5839167571) (lf 7584129101)) (node (node (lf 1335331) (lf 16912621692) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 9150593986187708924056) (lf 2089175))))) (node (node (node (node (node (lf 286739) (lf 17249018041) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 51133398278171)) (node (node (lf 385055) (lf 3244301) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 136353669906516) (lf 101716705222821) (lf 101716705222821)) (lf 8412670172896167501956) (lf 140202699612367)) (node (node (lf 7822230220957885309060) (lf 3227987) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879702699) (lf 1679437) (lf 60479716769830)) (node (node (lf 1286173) (lf 1105937) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 5839151171) (lf 8389435437))) (node (node (node (lf 172037) (lf 2089087) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 117659019165736) (lf 55528357437477) (lf 55528357437477)) (lf 4228358193) (lf 53332555816989)) (node (node (lf 270353) (lf 3211543) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 138553095848026) (lf 58827831894059) (lf 58827831894059)) (lf 963880284776317062) (lf 53332622835744)) (node (node (lf 963853893275631750) (lf 3162479) (lf 963853893275631750) (lf 963853893275631750)) (lf 7583703081) (lf 5436465223) (lf 57731139051561)) (node (node (lf 12684894365) (lf 14630469639) (lf 12684894365) (lf 12684894365)) (lf 279255615845777434) (lf 14497259716) (lf 7449960495))) (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 128654940913716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644359235) (lf 1826911)) (node (node (lf 5570256915) (lf 3244331) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064430763) (lf 139653681234026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035269) (lf 6778806339)) (node (node (lf 88520954912905) (lf 1187973) (lf 88520954912905) (lf 88520954912905)) (lf 417811) (lf 14966972615) (lf 1117024664621449384)) (node (node (lf 10805829783) (lf 10200743953) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 14967038103) (lf 1144046262788145326))) (node (node (node (lf 630813) (lf 3162371) (lf 630813) (lf 630813)) (node (lf 92370185240710) (lf 116561655005256) (lf 92370185240710) (lf 92370185240710)) (lf 97926681079912863791333380) (lf 69825364418591)) (node (node (lf 83417800140907063963435012) (lf 3342661) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12684992683) (lf 58829979607107) (lf 15571132612)) (node (node (lf 50031738707987) (lf 14630821978) (lf 50031738707987) (lf 50031738707987)) (lf 101167217803412) (lf 132505178595533) (lf 130857655943338)) (node (node (lf 53328528777241) (lf 15033171985) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 119311307448473) (lf 1153054011731804336)))) (node (node (node (node (lf 1204357) (lf 141303956185305) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 119856968712216) (lf 6644129827) (lf 6644129827)) (lf 8523341883) (lf 423388948615217178)) (node (node (lf 1302673) (lf 3162383) (lf 1302673) (lf 1302673)) (node (lf 101716705222793) (lf 123159664394326) (lf 101716705222793) (lf 101716705222793)) (lf 47834058006599) (lf 9371954918371161194702)) (node (node (lf 2080579607) (lf 3342685) (lf 2080579607) (lf 2080579607)) (lf 11745452199) (lf 5436448837) (lf 7047258185)) (node (node (lf 6241361947) (lf 11274616839) (lf 6241361947) (lf 6241361947)) (lf 136351858360472) (lf 102157552558725185994768402) (lf 13429788190295175299116))) (node (node (node (lf 1220741) (lf 8523595838) (lf 1220741) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 128654135607336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4161241136) (lf 68725718605901)) (node (node (lf 1319057) (lf 3195163) (lf 1319057) (lf 1319057)) (node (lf 10994736881380318609451) (lf 131956428636256) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 44535120453701) (lf 141302345490641)) (node (node (lf 18143619768341) (lf 3309935) (lf 18143619768341) (lf 18143619768341)) (lf 132503030849705) (lf 7449731147) (lf 66527500509225)) (node (node (lf 2214846491) (lf 15301640199) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 14295793812) (lf 8523735087))) (node (node (node (lf 79791760605864921497911300) (lf 141304358969585) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113757855876) (lf 139650057355316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 138555109113976) (lf 3288703019) (lf 3288703019)) (lf 128106595131529) (lf 811043)) (node (node (lf 119309428007061) (lf 11275378728) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834773) (lf 1712209) (lf 7449960547)) (node (node (lf 12819095707) (lf 12080021521) (lf 12819095707) (lf 12819095707)) (lf 4094074925) (lf 136903762043093) (lf 7584210993))) (node (node (node (lf 1417361) (lf 3227907) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 125357748158536) (lf 26940786663461) (lf 26940786663461)) (lf 125907571876035) (lf 123710025195735)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (lf 846773498580123812) (lf 113813212455107) (lf 15369535652)) (node (node (lf 10404369013426366930962) (lf 15301910628) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228276247) (lf 123709085556937) (lf 7584178221)) (node (node (lf 123705863954589) (lf 15704342545) (lf 123705863954589) (lf 123705863954589)) (lf 1135011022429913260) (lf 136904298930329) (lf 1153054011328954544)))) (node (node (node (node (lf 1335431) (lf 8389369917) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 14899962058)) (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 136353804124246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5839052867) (lf 1843297)) (node (node (lf 5838659603) (lf 3277151) (lf 5838659603) (lf 5838659603)) (lf 16040452263) (lf 630853) (lf 7584161833)) (node (node (lf 4093878293) (lf 12482723847) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 46734814781461) (lf 62129856929871))) (node (node (node (lf 73735) (lf 17249067231) (lf 73735) (lf 73735)) (node (lf 125905424130211) (lf 139649252048936) (lf 125905424130211) (lf 125905424130211)) (lf 4026925088) (lf 53332555767837)) (node (node (lf 1543675923) (lf 3211553) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 128658162139236) (lf 129204227498147) (lf 129204227498147)) (lf 468418346611163204) (lf 1153045214564909264)) (node (node (lf 17593863946260) (lf 3219847) (lf 17593863946260) (lf 17593863946260)) (lf 1080961229026295952) (lf 4058707078566841499718) (lf 136904835899593)) (node (node (lf 2080595991) (lf 16107044871) (lf 2080595991) (lf 2080595991)) (lf 103366643761306) (lf 47834326425623) (lf 132507192090799))) (node (node (node (lf 7379454313395251101828) (lf 141304224751841) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154452519) (lf 119859250413626) (lf 3154452519) (lf 3154452519)) (lf 55530236715075) (lf 69825498701903)) (node (node (lf 46730922074131) (lf 3178813) (lf 46730922074131) (lf 46730922074131)) (lf 3288703013) (lf 7969930299079227113608) (lf 6778806341)) (node (node (lf 7969714099905612644488) (lf 12483338298) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140413874196) (lf 62128917192783) (lf 7181459499)) (node (node (lf 14966841503) (lf 13422362641) (lf 14966841503) (lf 14966841503)) (lf 8389107741) (lf 123709622509721) (lf 141303419363561))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 468400752277372964) (lf 138551887888456) (lf 468400752277372964) (lf 468400752277372964)) (lf 117111747322053) (lf 123710025162959)) (node (node (lf 117110136283283) (lf 3260747) (lf 117110136283283) (lf 117110136283283)) (lf 4228259887) (lf 129206375243971) (lf 7449894983)) (node (node (lf 120407060603027) (lf 16107217008) (lf 120407060603027) (lf 120407060603027)) (lf 4161159206) (lf 8265082710607389065360) (lf 8389484621)) (node (node (lf 1008894837821505680) (lf 16643981329) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1564735) (lf 9150593986187843240088) (lf 6577340466)))) (node (node (node (node (lf 1597603) (lf 17181941948) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 98967321215016) (lf 55528088969251) (lf 55528088969251)) (lf 139650796044462) (lf 122060489179290)) (node (node (lf 1695919) (lf 3227925) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 125358956118106) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118210990497987) (lf 53332555735073)) (node (node (lf 118207768879251) (lf 3195245) (lf 118207768879251) (lf 118207768879251)) (lf 3288719401) (lf 14027432133) (lf 66528037642341)) (node (node (lf 10805813403) (lf 14227767303) (lf 10805813403) (lf 10805813403)) (lf 279256166205636650) (lf 46734747664404) (lf 69826572574799))) (node (node (node (lf 1122439) (lf 17114718431) (lf 1122439) (lf 1122439)) (node (lf 99517413531813) (lf 117659824472116) (lf 99517413531813) (lf 99517413531813)) (lf 5570601027) (lf 68725718556701)) (node (node (lf 1812127763) (lf 3227941) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 139653278580836) (lf 129205167055019) (lf 129205167055019)) (lf 468418346611146760) (lf 9445746397715736690848)) (node (node (lf 88520954929301) (lf 1106053) (lf 88520954929301) (lf 88520954929301)) (lf 3557187619) (lf 16040730831) (lf 136905372803241)) (node (node (lf 6375596055) (lf 16912449543) (lf 6375596055) (lf 6375596055)) (lf 4094124077) (lf 47834259308566) (lf 140203773485231))) (node (node (node (lf 237573) (lf 1157564759124410592) (lf 237573) (lf 237573)) (node (lf 3154436131) (lf 131953878499386) (lf 3154436131) (lf 3154436131)) (lf 55530505183301) (lf 52232909938719)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (lf 368677) (lf 8560262142083443753096) (lf 7047258149)) (node (node (lf 7969822190145161560200) (lf 14228168788) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 62128917192777) (lf 15973834954)) (node (node (lf 2214846489) (lf 14362001425) (lf 2214846489) (lf 2214846489)) (lf 103916399665325) (lf 123709622493385) (lf 141303419314353))) (node (node (node (lf 253969) (lf 3260681) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 123159530176596) (lf 128104447402149) (lf 128104447402149)) (lf 7822338331541218279556) (lf 140202833862815)) (node (node (lf 117110136348821) (lf 3244369) (lf 117110136348821) (lf 117110136348821)) (lf 7449468971) (lf 129207314800843) (lf 60480119652422)) (node (node (lf 120409073901723) (lf 16912523388) (lf 120409073901723) (lf 120409073901723)) (lf 34088216215574) (lf 6107603027) (lf 7584129069)) (node (node (lf 2617548835) (lf 17046683665) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 1794139) (lf 17047683286))))))
set_option maxRecDepth 524288 in
private def p2466049 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c64dc6cb0dfd326619d8352992f12246254c9581a6322a649c38f06cd3246121874a991f10a43514c8d871603f41c74c8b88a616b2644c2290dc5321e3eb875e990b10144184c838e621fba59cc49b16720232640c25b0e0131fe2af86a098fb1fec4fc4c7b86761fda63cc22906a531de3ca875f13e131d65e68a0098e72ed45004c71877a0e82637c4890b7505160a7814501a131b62be8be29107220c3ba806a98d70eec40c4c699402319e12d8c65880a0dda631cc471391318612d8c5f864e09ea5bfcb7f06a931760f586a298b715f42de4c598dce27b262bc57d188d315619d835498a71ecc3f54c518afa166a627c55f189b19243504c4b8f221bfa624c7951055311e08985bc988b1c8c5934c438776208a620c57d0b3930fe425881c987b212c40d4c3b8f461bfa61cc65310552e8e2308ba2986f124c3814c358f461c02619c7910e0130c61fc837704de10ba617c0fd06d130b622b848b097530ae2c38b029853191c30b4c27822630961fc837898471b842cd4c2186961fda60fc8591049307612d8702983718dc60cc5810b062bf260bc9851286028c06b80e115f9305642a881a98270d0c3fb4c11880a20b43c887e8981f079406f813690d724dc4354c0d83d610da605c1e9160f2c1c0464c09891216fa603c1130b7d301616e82d7086d300e19d837898031d6c28684e897ff1e8c5de4bfd83c6100c21a4bfb81be0d525fcc7fd13c12dae0718b6a97ef07ac3534bf5877a10c25f9c33d077a0d4a434c00d10ce1dcc4348bf1910601aa5f7c0b301621fba5f6ca010f2a27d25f5c76b13e92fa62be8be097cf0d04581c86916052f963f589f497c7124c2dd4be181c616725efc3d310312f76071835491e324d447843f1889a147424243ef87e201dc1f74bdb8ae61fba5ecc51f0dcd2f5e55585d515212f56376896e97a7012409e4bd19536173c5454bcf8e1e1c445114bcd8c8e2ed25e5c7ef17930c343f24bc7846e1ba25e2c26505352f0e32486a2978308f43744bbf881e2dea5c9cb9312e12ef6202882c975725e45d58bbb96be25425dcc65317692ede1938405085d2ed6202882e976700a4012825b0e3a09e25d5cbab00c225245d98b8b17212ece2f48b9196e225725c5c0fd0b550186089806096c32d244b648d9926e2362584cb0912152d56365871316a7124c37f406196be01824a0c24316a521ce1e183a080c714a45c540618212043c03089610ffa2604202896100c625040158027004a2d54447889510d221cc47d8917105a20bc09e87990f5a191c0ed81eb12ea19a44b48565165e25742e585c90d7e12242ba8b90922324d4488406180c225425a8c02b004a1ca45d14add8056009c5b040619766043c084806112fa009c012813d03d625a44268859130225d449cc405169901864b0802b004e009409e81eb12d201842e5895d0b3e2cbc3fa89390ffa260249cc94112721014416882f06ee14d433483031133246c43bc08d10ee2262030c025004e25e409e81eb12d220544b0806300c2250401587fd1302217420287cb16a220bc32385350b9212245aa87a3111e2254434887311f6247448b85650cd212e4597895912ba2b745a4878a9767044c5d54bb187920e825d7c55f0d4d2eb62c286490c192eae3fd896097531fd42cf4ba7889612925d2c7ad10552e8e2af84be97430f8c4114b9f80fa2e7623e86ee97371e645ccc6c30dfd2e5e3618702972b1b0c3cc870b0e012e4e3b8896c972312e44ac4b8f862a02825c6c6570d4e2e2e295882a97131f343544add8e121c3438d896d15ba25325c3c7a30e0d2e1623b85a6915b24d44564b8383ae108a5c0c82f0a6a20b25bfc3bb103d2df6046816b112222be49b88ae96f7194c4174b798b7614cc4154b778f3e20aa5bac3610ddd2dce014802707a60d625b8c02b004e2daa5b7c2430e761ba25b6c85910352dae2be859e96d30f0c40c4b67909a206a5b2c4ff0c3d2d8e23885a696c318d42d14b2f8056009c5974b5f8052009c5944b5d8c9a20ba5aac941127220bc416853516a92d6e1f1881c96b3090c3744b57877a0e7a5aac7af01192d4e39a86e896a3214c4168980969f11ec3784b4d8f3220b25a4c6c316912d2e4ba877b12d92d2601580290dc52d1e3128818968b124437f4b438d861b8a5a0c33d167f00a40138356967b12642dd8b3b8a6a1bfa59cc89311db24cc4764b378d961fda59ac5850cb62cce24c85ba9663122437f4b2f8afe167a596c8b3119324b44644b2b867a0f241a94b2986760d5a593c4610dc52c9616087669647114c2cd4b218232045c5764b1f8ed22aaa58ec0d30b392c464418b1096370ecc0eb86189633060430c4b1782260de258ac4610b352c4e12d837696231dfc0354b0f906a2072586c0dd0b392c2e37786e70e72091a57dc00d04562bea584c937116d2c1e448886d80d621b44424b058f261c02581c86700192c06280876495ff039457ec00d15f701ac433893511052be6447893511f52bde1f2882295eb13fc579c6870c2d2bc6207882c95df127427d845095db09841318aeb801a0234435893711212ba6448808c95cf1dec5574ae5889a1d7a571c21b0ddd2b8623d86e695bf03f42d64add88f6090c3764adb8e26292256cc71315092b5e56b8abb0e162b2256bc70d0e262ae256ac02f019a06840c1808f00f9) (ReplayFast.packedGroup 6 0x261e4e28020927726d40104937933a008249ac995004124ce4c68020925b26c4010491f9322008248cc9990041242e4d48020921326240104907930e008204bc0970041025604a8020808b011401040438086008201fc03f004100d601a802091bf24ec010409981320082020c041004101ae46f806a801b237c006488191be2202451c8df1145023648c808c911324b44444875925a21d2438c92d10e123de49688f691a724b4469487f925a21fa446c933111921be499886e917f24cc45f48a9926622a244fc933113d21f6499887c8b1f24dc2c74905926e247a481c937121523ce49b88f2918b24dc462489d926e227244bc935112d230e49a88c2914b24d4452458f920a163a44bc9030b1d2256484858e911b241c2c7408d912e0232444c895011901ae446806a910f221c0354875911201aa006c875001921c6438800c90df21bc0064b2180722c82576c03b15d9219e01488669a9b1b0c6a64b558f262d525c3c6cb170d36361c38d8c9b070e1c6c1411b8072046a194c0a9065107b605381ec81d3009c07440eb804e03aa118c029046108b6014822c845f00a4117449b807a126a233c02b08cd119601584648ac302ac2b0404d804a0132025c0250095159605585648ac702ac2b1404f804a013a073c02701cd36261728d889bb302c46ec4ba7808a2e9a255c0450955129e02284a68953011425444a5808a1292241c0330905015e01f80568aef02cc2bb457b816615ea2bcc0b30af104060178100820700bc0814105805e0412199c0b106650cde0588336867302c419c41f5815e07d20fcc0af03f1014e01f805283f702bc0fd4055807e0152092c041024904a60208128824f01040934269808609a2095c041025511fe019847e820f00bc083433581620cd2127c031049d07de05781f684cf010c133426b808609aa242c033090912060198480890f00cc243424d80620932124c0310491092e018824a848f00c41234d8b805e362a698c51d1a610fc601983f09bb708d411f82c490cf1b0c36686cf001a08bc43389351179376617183349baf01ec1fa4dd589fe185a6e9c6810c2d37463f3853f0fdd373e3c887e69b9b014426e4dcb89fe15326b4cd691509372632386b89b8f1054416489180a2057a442cdb90f5202344488937110a1de43bb806a9b8b1d7c28e86e69b8707441d94dc18b0a29ea6dfc2b9076136f60cc8818911f223c0464dbb8926358a64dc493193511a625e84bf087611a26dcc63b1b6f0f6c40c4db5860a0c0c1bb4db3882e36c632c882e9b5f06641aa4dad988e1fd41bd488b80d624644454dab8cba36a62c285ba9b4f189453e4da588a612da6adcd5b1501368e19d8da182260dea6cfc44f0ebd36763618a809b371dac544486b90d60032472c93311c9366617b82f506ed365e15f83b09b2b086c3784d9387760ec26c8c0d306a9363e47e88e3926e238a6c6c7430be2204a6c5c0cd034204126c4c2150499361e02881549b0b085c1d84d8380a217c40ae4d818226282a6bfc2e5076135f63b88a829af7098436787009af311e437846eb846e1baa6bbc7a3105535d62b18af995f202326b9c2c1076135c610d83529adf11bc3734d6b9ad62a126b6c7691505358e6b186fe9ad71dec5444d698ed62a0a6aeca851aba2a226b3c4fd08a135962c28a7c9ac71fc42df4d6188f21b9a6afc08d111e21e2474c93511d135763bd8a809ab71dec54244218686103c1d0441f8842026c20f4d5989261702686c63b1a1a20626abc4170cce20ba6aaca2b155e2ad452c8d53864e0ffc2174d5186260b126a7c07900f60fb26a6c70d0e05352e1b383630352040a6a4c3c314b9351e1a18d4587f20dda6a1c4af0d412e3e0218b8e9a830cbc3dd87ec9a7f00bc01985ac9a7b0bac1f64d3b86161f9a69cc30b0fd534de2e785aa9a6b26f40504d338ff21ff454b488f926a223a698c44d0a0934be01780330b5d249e49a89269a5b08941e7833f06a534ae19e83529a53118425b4d2783d610c2692cca113e9348e3c88c38997302cc0568489092632e2690c4931a3f096c3824d1d864e1f52641c9ed016602c46414d1b85821d9268cc5010ebd345e3bd89fc9a2b166c3fa83789a271fd42ce4d118d861c446444c4b8912312a687cd090fd534360c986a29a171b2c3d18c809a131e445de4d0784861bba682c3f913a9340e1e983549897312c3af4d018f221d8267fc4610b45338e67189f499fb1ff45004cfb816602b44c4809309ba137c23684aa99f31fe45004cf78ff6278263bc79118ed327e3af8c9e9953214c6544cf584b633ce024827899e310146014cef8f2220b2676cb6913a933ae32e8bb499d319345da4ce78b0a2f8a672c5850c9216ea671c93914013386270875e99bf1c5466ec49319b7157c25b4cd98e662b8266bc64d190933563c88c8099a71b9c648cc910ddd33461b98704999f1fcc1bb4ccd86f22c841bb489391260232665c79119562d4a664c4930b7d331e2498c06998b1c645a94cc38b0a19245f14cc18abe32fe0f586a8997b16143248c4699771cd44e64cb989ae276265bc5030ebd32d63fc89f8996716146234cb187922062657c83f0ebd32b608480d098a7314c4f84cab8f661b2c4f84c1d8d863072654c77b13e9329e3f98700994b1f1c3af4ca381fa057a650c7991055327e3b489f0993b)) (q (ReplayFast.packedGroup 6 0x27ac05280ab06aa034c2d7845308f6275c39784be9e9b11ec2d34f4b9a5639fc7a4c21d15f93d1e2c480bf0b793d1623a85a69e870cf473f835510ea02e47a0c8b302d53cf67678f3d1e762ad279ececf081e3cec79e4f3f905a0cf41e482ff073d3cf619e83c9073e20b43a982a10f221d845564f3b8c6a32c23acc75905592de63328b789e7314cc2dd4f378f062fc2796c66517493be632b8ef89dcb223c7968ae89d9f3b947674f358f322922799c0e102793cc64478ae91d7a3c8c2ce859b08c6116c5f880db10d53cbe791859a9e5b2fc422c886a9e571b24363886a9e531e8c5564f27837e0de2792cebd17c23c8e2c0858310d53c8634f84be9e3f223c574889310de2fc475e84589e3b085c1614f1b87fe3c267848bf29e330ef46934f178afa2a6a78ac0a5015209f2789c1610c311c9e23087271e23166c3f88b269e1f0be418182769e1b0bfc5834f09905e195c32c882d1dd60874014833d1e1208940148ebd0f5e2ba2784cb0d1e1216042cd8f0b88821fda784c87110de22cc449816b1e0f0bfc1d34f058b3a168c759846317e13c0e1dd816107413c064478ae917e23af423185a29dff223c4498ae917e23af422c886f161b160c58644598b0211642cd4e3f86f236d471f811a9dfb166c77dc4530ddd3be603186a09def03742cf4b2d82d62cb41564ef58ff62a52779cdf90ca61fec5134ef1856e1d82777c3bd1ddb078c2184eeb867a0f1c774c0e506a93b9640d8ee515a53b9e00c801500853b966fc8ee3867a2bc44148b1314693b86024827a9dbf14343ad4edd93421d8276dc049097d3a9611486c30f5e3a92769c33d07fe0ef47694ed995761da45644ed79bf2194c3fd8a989dab1e645654b7d85fe2df2769c355074210bc69384310172062418f80e9113e224a768c5431a613b3e40d8a4c9d9b1b3c5754ecb8cc6198474c86d310d62ba4764c4110f5620b2763c57f13ce25a44d5833d04521fdc73f83570d8e1b2407280dd16062fc4762c6291c753b0e3988ec18f322aba75fc45315c53af631b863310d939fe19e8e7e9d770d5c2cbc7f10b2e1b8a75cc79915e13ade10e822518313ad629284ea9a3b157c68e4eb38b02160c5814eb18c663a12757c57f0c422c52756ce810fc93aae08d83789d530e7c41682a11a013a9e2c6886e9d4b1b8c574851710d93a8e3c6806b12493a861148c949d3f1cbc5374c958dc632541ab4e9d90362a9a74dc7a315e13a663688e978b161fda74ac25904aa2baa749c54f0d413a460f486a29d1f0784746c88f11c13a2e2e885a69d13086c5f94e878c463a162ac86a09d07114c3734e8197b215da73fc3c51cfb08941a94e7b88ce039c45188e69cf3103c7144e7781c639d6310859c9ce737e45694e7184361ba2737c25b1c5139b610d8e6b8e621ba2734c327085d399e20783789ccb226c0744e638a9e1e443f24e6188f61cdc3734e5f949a38b451a4e5d882610445834e5b825e1a8a72cc0e910e2228272bc16715f9395644f88869ca714645f84e518abe12f2727c0ab014e1a9a726caab1522192454f49e593ca006400a80171215390e233800d11cd12be223859d0b360374257850f1c85392e19e87f69c9320bc5544e478ed22b2a718ce3102d139160d880bf031205a2721c46711c239063678b029c7f22a44494e3d8c6638ee231859a9c731b0c3fb4e378c92295271aca410c9228fa719ca7f14fa192453d4e31915e2ba2717c5850b7938b61de89b09c5738ac7168a9d0cba2a3a716c64d0ca62a32715cab5153619245544e2986860dda713c2b30ec5389655886251549151e29e854709b9388e1fc83c3085d38862ae8557160d387e52e8e1d87f20e8270dc4c509961fa270cc92d0ee224ea70bc1130b8138560e881849c27012413e4e11956a18945544e0f957e1c9451b4e0d86260c5c10c4e0b8ee22b0a704c2c10ec1381e0ea81289c0b151c2554c358d9630d2701c1d103053806049808f0d2937fe5638dfd8ee22afa6f6cded158237ee3b88ab89bf3103c4174df78686103c1cf4c1d957e307451b4df58a961f1c349c09b0d291a3e349809d0d1d37ce04c80950d2937c623684d69bdf1e4c5564057815a015a6f6c76b0ef62ada6f5c77b157537a65558625153d379e0898a0e9bcb0b8c3b04de3921618944b949c1803627026f0c77b1489377e03c81829bbb1b0c6ecc25b1b131fdc38185b78b6e0dea65bc76117371bbc4d0c215134127161148b2a938303dc4dec36706ca0bb412449b98362223a4dac50109f212042d349b1867a31e24d6c3f9085d26a623a89a58a0211424d0c2e5048d26661a183f916252656572847d196d26463858b9a931b1c345a4402192ee00824c4c9631331261e4af899492ff25fc4c8497392d626324b3c97b1311251e4c18986927725cc49d493792b624da49ac953126924ce4a58932925b25bc496491f929e247a48cc9571231242e4b3890a8143251c0504909928e2422483c945120d00fe016803e806b24f401a48df8046237a4cec0311b1124fe1838dd880af00b402b4053805a014a02ac02d00a90136052804c80970294025404f814a013a026c0370099012e01b804a809f00dc02740a1927e028200cc0190141005e00b80a0802b00540504021937200824ccc9a5004126564d0802093232704010498d935a00824c4c9bd0041) (ReplayFast.packedGroup 6 0xd5282dc73b20b3014426d5057958e2c163658b04a0ab1b94290505388ee3e92828c01700320102827c5ed0bbe282a826c733169d412e3308ba4a093161c43550478e621b9a822c4530b4d410e05580a5097e275a820c661105540fe32e8a90a07b15fc306503b8196040281cc5870fed40de1cf82d184020b441565035840a08ba819c0dd10dd40c63b58ac2a05f059c0b180e8a05b0c84217502b8ed22a4a44cc8990cd140a62498a66a04f0cf47d98a3107fe0ef441687910f2a3e2c5175025815602a43ea5023815e02cc35e50218f4220b278acf15045227aa80fc1a50d81407622e84b6a03702bc05986c0a0331b143fb5017807a00e42df501590f20132809c66f0d75403603589009f6737e47d9900ca023222457489170cd215fc436900f88ba18a42cd500d867a26dc4ba89f307fe0ef473f8bf306aa0e841cf8b81105a08740dd80b903160bfc046888915d221ac46588b3055a3a640b5500b9c5a2a7a804c5df1e99401e24990058dfe1fc42dd50039dda2ba2800c7831ffe1e045f84fff8c760f3440c4ffd9a1a3a145f84ffb85f20c0c13d4f9183d610d27bcc34306f238fc2c180b7017e3e442ce4c3198623de27fcc6cf04aa1c027fbc5a71feb11347f9c51d09013fc63bf886c9fdf0eec2104fed8c323fae76385ae9fd30ffc6934fe78ef62afa7f2c6d10f153f8e24984b69fc31fec54d49ad864e26b27efc77d0efe3f7643e88869fb707ac0744fd98d423f5e0da86a89fab15fc2cd4c318c0628dc19e83bd18622fca7e9c48b1f813f460f481990d453f3e23d8fa49f9b045c4374fcb81a616ba7e4c769158d3e962e685a69daf02dc08d4ecf8ba216aa736c2f704f535562068ae88c073b3c3018ed7145635545598e6d1f493f1e7ae81ec9cdb38b45958e6d15553e9676b8ecf0c0635545598aaf081e20b43ca8aad0f221dec55587611d863e927a9c33d17b9083e1078f529f8b1ba410d8b2a9de71dec5554d55872221541de8d549daf3b5c77986029e7f1ba4377873708fd3b5e76b8603081e3cfa7e1c47b0b593f062c385ba9f7f1dec5094e21815638827dec77b14dd3eee3c38bf09daf180c76b8ef29f6b16143fb4ed78c063b3c7da8ed69f7315f42dd4fb590aa3ed27dbc2511c513ed67d983ff16f63bd27d9c3ff1f630ef47344f859f0a185a301cecf0c06205442f4faf913e03a27d6c2e70ec13eae2ab84ea9f531bbc7d3c9a10ec93e964d086e89f4718dc0728c409f4306c41bc4f9f91860ab27cec9230f1d3e5e3138f969f371da456146038c063e667bb8a2a9f2f058c30646038c0637e27c9c04909753e160e8861c9ebb222445d4ee38d4e14443514ed38a321a82763c1a1019a0402301cee30c9a191c19e8603145218640b083ff1d8d180e32b86590c9a180c2c8840f1eba269c4f18ed29ebb191c19e8f1b8c3205847634e51807a00dc728899a9e1316ac783c0d318860d52765c33d1f253b1e62183a08c073c245598df914fe28ac4f3896913560cf478d8a9d0cc2198c7638aab1dd639fc76586290c0621b47c28ae91e0e20b2765c57f13ce25a44d5833d161a1fdc2cd8ecb08a62ab4377821b134234ac3b2876109c21e44308839710593c6e53f89e7135617fc775840f105a2e046218b7d867a0d541d0839f01ba06ec5be4f099e1237e432689a713c628a478d8a7c9e133d747848bb49f2b3e3c5744f93878e36ba784c33d0c8e3c24512861902c2263c4a689cb0cae1964207882d1f230e9c1d082d305fe3af45744f8f8a3221b2784c6570cb23e3c34d85ff1e1202a420784349ebb37e419e86590cae194c7ae89cb129a263c512840f15e22c3471f8e291b6a038c5f08ae906ae07fc7914f5d8cae19647ae8f8f93b6267c7694f5d9f1217fc784c33d081e3d747844f8d843a0d5a5fdc33d078e2fea7c5c39f05421d827c4c0ab014e1aa27c3c3cb05aa0e7a7c2c41308222ba27c1c553091e12f27c0c1091ccf0d0c7334f7f87fe3dc2767cecf1ef33de45274f7d8e661ba27bdc39f07460d2c0b54f79943e3dde2078e6e9eeb1d7c7b9c51b0aed3dc61e18d269eb3117425f4f4393a2005400c801712693c3631a8b689d9f3b3c7868f431c2232c26d3c6351b4d3d0e7868ecf1eb228ac7a18a289eb33c347678f59081e2a741e4833d19620e84301882e9eb33c34767840f1e8625944f18f589edf1c243744f438c4a32c279ec79915093c3679e8f0d146e2ad42ff8ecf07f23d0a7b6c87511660de47b5c1b7017e05aa7a1ccb107920cf41aa80d31cfe2a2c4d88abf1b7227fc4c086390b5e221c23d889f074229e47a180b9036e06bc074804902753da638486ec9ecf06f40d9813a9ecb07043288ae89ec71b0c38886e29e1b3cf42ff8ecf1e1a28ac20789e712d20cf41e48cb10a3239fc7a7818f07413d3e320887512193c3679e8ecf081e3d3c7864f61802e247a786c82f0cae19646dc898f129a272c1e48cb10c720cf4695839f105a0b7c7864f5f802e259a7a7cf4f1e7f20bc19e8653167e3cfc3fd89de9e7f36e419e8f3f1ebb00e41bc4f4f8bfe3d3c5af8f589e7f195c32c8cb10c7239fc4368f3f15d13d6e72a80e89eb30cf41e48cb11b720e8441786390cb23d0a742c6391d093d5e05b85890b793d5600380e89ea71d5c1564061804e009403081389ea313e42bb4f4f867a0f244fb89db1362))) (q (q (ReplayFast.packedGroup 6 0xbc016840506f204240ab81db086144a68638983080a447c4a5800f0026004424589890bae0cec017802d06f204240ab81db21c5446e3fb882d0df20dda887c3190845431e00780130022446c245c48b218e1fe44c150f7857e10641dc4e158ce63852869c62b17bd431e20280130022003c88f894b091616c42f79129070e247c7aec33b16252f5642b881a8d670f4c217448ba256257c34b911f12960cec0098011001e259c89785ed12b63d744c18bd51dd23d6435984011b3210d40f688b7117221f42454f598676100c08c83788d670cec895895f002600440078967223e252c89785ed17aa3ba44ad857d069a251449e802f005a3d6443d8ae9091e16ec2df85290212045c25b84bd08ba1154025826d0716055435990d306a60eec1e990c6a1a7251449e80231e9308947a44f59867644ac4af80130022003c4b3911f129644bc2f68f5d13062f54774895b0afa251449e8023091621e443e888f091e16ec2df8529022e12dc22e8455110e21ac1e7822106a53ba61e88ee88917004c008800f09160eec1e9882112fd2f564ad803300621c243918bd489170d541a980dd128a24f4011848b10d60874110804b1eb1122e4a2802308aa122c62884b709761444887804a84e70c74128802d00621c241398299129d3d7688f894b225e17b44ad912b12be15f434b833b128a24f4202837921d2046487b913321a610c421781ed1b323d72899c665091e16ea869c3bb001e0044009840521d20cec1bc811921a6431a87bc00f0022004c895895f080a43a419d83790232434c87b897ea1a7101419d8945127a008c1e9882d17be0d4c5c08db50c7a434a87bc34d06761014895895f00260044007896706f20424017911f129600b489786b302aa0e2c13681190bda256c34b8859004243dc878913306424392899d0e9128a24f40118ae9111e21e445a804b03da10c41e78f5990da43ac7ac512f869a447c4a585b122520e2c0098011001e259c136912b12be15f42d8911f12960cec4a2893d005e00b4011800f225e44cc0ab8109025644b4830837b0b7e06b41dd835506a603740ff909697eb0fe45fa513383b6208c1dd8431080a2d9c4c151318f2a20b2410c84d104144be895895f0afa447c4a5833b069a251449e807500e600bc01680130022008c007897f07ea0f4c1aa835301ca0374896815703b610c421b8c050802100c8658867167a2ba4447886d119a1e04194512d8b620cec0098011001e042409581cd06f2074c1fc83b3123144ae88f894b0bc634fa894c02f005a003c0ad815f224f071c0955125928a24f4891c82f17022262890c86b20c9447e007801100260cec697895f223225fc6218bdca23b096c48f511b8ffa262288cc3d317b94336866896aa22f161432485bca22b044c889c1eb01c604da888c25b1b45443e112886ca21b1ea44474f69806600c47b4510b882e0de4884c1bf105d441e05c8168a20b105c0878378a2071cec3785101806600c487fc7350de143f630683f702c20eca46dc87511b543ee3b58020a1f304642de50f78e1200cc018871f17a943d63448616a19700cc01890caa1e731ac1b44eef87fa3bba6d8c4131b6143c63cf8665106143be21a8193085d43b61908db50fa943ae287851118a143a68738431032a064462050e78336065c62050e5988610ba871cc43086110ae3ea842b0d5143861118f22a1bf10143c88830a1bb105c57450db8cca2dda86cc55f0d51435e06e8354a14b00cc01890a4a1ab08ac1e78352a1a70b7c58350d1882a36d441650cf857e1d82866c0130022003c31a8d2f130d432e38690a2a1933acc3fb86db8db6167a36bc7f70dae166a863c81d12fd028633f80a0a18b3acc861c8bd0459430636386c9160542fe1938276a17b0c9c85dc25b04ed42e635e880f0d7142de2498c9ca16b057c0ad81c703ed42ce3b48020a163027c20e50af860a2c1a856c70302223a52855c77b004142a6231845b15f9429e5ef8934a14b1dec851c6ef12dd42862a1861ca13f072c0fb509d8b9616aa7e6c25b0d9a3f341bd509b81fa0d9284cc3bb06d1425e24b849915d5201e1f483eb00f9170e2e18807103539de2bf8e76a12b1ba410d907e8b87170c55f880b21171ba410d908a96ff038c2cf46ed8aea13722e1cad30ff62a6c376845316fe0e1c50e833b07a6422c2e18354a127112c25550918aea1b022e1c22b04460cec06f80d5022627fc4e189810b85423e3288e168b871b0c3c2888717e221bc2c384970b8611242969078a1172b4c83fc3d319312dfe6888a368ddb0cec4058b7f15a6422c1c38a370dda0f4c1a94dcf863a373a5bfc80b100e2dfc51b86ed067620741dd835296ff201c406838716fd1bb610d82290dd92dfe19d8a1d20fe2dfa846c33b18491bb63768abea117203450e907f2113420c569508787f22992842c3b307720b9c1fa50838676340a840c3b305ce0ee283fc0d301c616b454542fb838a1ae2155c2fb040e0aaa83ec3270e561f5283dc3d703ca10da83cc37920c241de201888ea0eb1fcc1a950738b563b1c4da861ca0e3072c0fa506f93d2005c00a897295f7088c57d506d8d920cfc3fb506b807a21b483250698fee0de41bb86cd0216043c576506787920d52092c1cd02494196298906383822ba2830c37906020dea82fc587091616fa82ec0d50682) (ReplayFast.packedGroup 6 0x4c008800f06da00cc0f490e912d6174c4c44983868e160c3fb4957901a0db403a8953005e00c42f38c928b2f00b40188741053104ce0098011001e20344b38723006625ec218842f00ea251449e802305b604cc0ca8519110e2fc445f859706fa0ddc0d887f3068e0d1443784570dc608b413a831f097e12ec293888e8b2f25140998519004600cc0098011001e20344b3897b085e0b6c218819510da23f4467872300e60bd44c1832912be09c423084bf09761a7c22fc5270ac904ce01980130022003c406896712f610bc16d8723086201d44a9802f006238542cb845f0a261e1425f897f04e244e44a7836712ae0e041a1893302660de22cbc0130022003c406896712f638543918033086210bc2cb8983130d38560098011001e00cc03a89531c52246440c913912fd260e4a280231c2a21b4467802f006201d44a9836700e620341b682f5065209b41c785e31306078c4b54e1586da07a40f2896b0bc6252a4c1c02f006201d44a9836700e620344a2893d00462fc4436888f116e233c194826d04e20e3c096912f03da3e0c4b1459780260044007880d12ce1c8c019897b0862251449e802308c2168c2cd81910fea160c2c08597110e0ddc0ff886e92f701d44a9802f006242624adc1eb18ba028635485290ac501ce0098011001e42941b680130022003c039896b00ea254c89c8957068600cc1bc802f00620d9c1b483bb085e0c9c4a783811266044c4c485cb12be10c409785d312b6042c0f283251c520984050857f169a0e84485898302c219cc30c40a1928a24f4011859d0b3e145422a8afc80e700cc03a8953005e00c41b38369077610bc218832703d6253c1c0894a806701d44a9802f006242640078011002601d44a983f9123244e44bf840513060fdc03990cb12ee00cc3d9897b10a602844238e1521ed25ee009800f002201d44a983f9123244e44bd40a190a60284423403380260044007803300621bbc70c50cb80260044007807512a60fe48a150a38d5234fe3e98436901b0db403a8953005e00c44068366891715f4663436d80ea254c017803106d20eec00780110026122c1a18919227225fc40c807512a600bc018836907760db2619c17f0c310db60078011002601d44a9848b0686246489c897f1a7e257c31e863f06da260c2028945127a008c4168b81105e10c421782f9036a0b6c583436d801e0044009807512a6122c1a18919227225fc3f990f31a7e257c31a862b12d6242c339914507761fe44b390a307ee0db48a3897710a6211c8658c32a28f122c0078011002601d44a983432287246489c90a5a14a25fa851c673006600c48a190a2a28b01d44a9802f00620da28a1c00f0022004c03a89530686246489c897f08621dec0ed897710a61aea89cc02f006244d61f18368a24b24cc88dc11306f943ce03a8953005e00c487950cd88b6166a245c07512a600bc0098011001e00c424583f9123243341b483bb07c625ee4bd897ea19b122c2028983001e004c00890cd109a214c88d897ea19b004c008800f09160fe448c840513060fdc03a8953006600bc01887fd12c60da42d683bb07c6257c4bf857d219a211c59b893b0f66446e8528020a19b004c008800f0ce6404c48540a18cfa0282809c62b103125ee866881889170ddc809848b12f5404e400837906ee0944084807512a600bc01680130022003c018836706d20eec218842f03b606c418e8d9902ae24cc1c78113025e07ac14c898912d634fc4af912512fe34fc4af80130022003c809890b0afe446c89c5013806600c433790130b921ae442c84c30dde1d12892c00f002600444c4911d0ffa44944c1511d8afe18ac2ce448b80ea254c01780130022003c01883670706447203ac48b226a258c03a8983177225aa03ac7f900e945062af87d49cfb0f3c73e4075867601d489ec4011a5f098c1bb4075867644d44b1848b12d634bc4af8ee91eb201d41bc8377022e44ec130913ca27f10641d8513d8afa251449e80231dfe194484b85baa2770f3c1a9912d85ae10ba03ad135091634bc19d896312d6004c008800f12ce257c2be8f5900ea251449e80232276045c1b9912d0b76425c36787f6a25b251449e85b91eca44b4628893d004644f4367844110d544f68658702a2770cec89a8963091625ac774857d1eb2251449e802306f6316c2df86491eca1944457816d019244b4628843b15d944b64a280230d363af41e78c0506a5032606e80c8a23f0cec599c25b06f521fe1e8827383d210c203ad13512c6122c4b5911f12960cec4a2893d0026004400783f9077a2ccc4c380750bce256c21881e903c634ac1aa8e2906f210bc05b826f04e63664074889b1142223c43f804b1f0501d61a6807500e60e441f683bd07f244d44b1911f129600bc016843103b644b40ab4b33877a34ac89a896307f238a40ff8f5906763ba4245896b0afa251449e8023085e0b5c6cc8eff0ca22cca89cc7fd130544de2e885aca26b447c4a580130022003c89a912f130d44d63fe8983080a122c4b5911f0676251449e8023226a36cc417882d17021a6c6da843115d20f3c75e51358b620cec4a2893d161a36cc4168b811c7d44ce7ee804aa25f174469f512b917e08ba894c5310dfd431e31a8bde8917122c86389828917003c0088013225225fc1e9911f1296122c4c485d70676)) (q (ReplayFast.packedGroup 6 0x9e2669c0710f961dac4f886170a0211fc66951ed930a028c4a19191175147ae3fe8ca1140147a61ea842e99c7206c42c884d19c5479e2028b16a3cb140430b51e38f422ba28efc0b3015e477c35c51e181c627228efc66f15aa27828eec1fd1211476e1608908a3b33fc457451d783d634fe69f86a6a3ab0d0c6124ba997ba038c5d451d385b610ba8e8c7cf21c9473e41183bb18a947365908c5aa39706041db51c9913e039a8e3c58518f536f61ed8dbd06b1471607885faa01b40342b151c391fa158a8e0c091011e024c31a862b13d219cc4f251bf830227528dec3bb06b146ee0c0861ca37309ac14c4c53816602c43b88c52a36f1ecc4f851b58baa406a811c9e10cf2408a7c6c33f1f1946c61a2825318c941161d688229a4b439c4364cfb809204e25f2c15d02be032c0954ad58b6202cc056904517ca2b5465d89d919f627742be85bb091213743998d249977261405980b10146250c2498be30b8240143f885890b0e1e443cc87ad105e1c0c4fa81bd1d2a32ec3f44cfb8b6233ec399847b13ea32e48d7c7992009411605980ad01261c2438c91a713b12f9632989e9015e191c05986b895ab46ac4f4865313da46ac4f485b1104e024c04786950e1a200456a89c92362411405980b110561e443cc8be4a08b1b0c82286e3235e27a436188270b62088c11489cd236a124c4ec8cfb0e82218a8dac9850146250c2dd85c10e0640142c4858706061eb45bd886f037a224a56ac9ed104e16c4047809313d21a548d885ab208a2b5266bc61913c92b56096870d0d8626140518091011e250c04986e305be335c4f28ad513fa30e43bd8d0d0f0a3cb45bd87af00d621b44808ae9037a00b46ac91b38ac61a9a56ac06f00e2208c30c8ad507c63b1a66bc6c3130a028c4a1858500ea24f466b87f70b760c14088810d0406425a8d8c091011e024c4ee857d0b7632e422983f10b36188430b89e4a35f2e2c4e851ad8dc61fcc1ab51ab816602bc8d4cbcd0d71469e26e909309bd367e6cf84aaa34b11cc3af854908a1468e1f183b08b6f1fd42db4ff395ca3fca8d0ca651a1629728cfc363233b0f7c1f0807ca33721dc4985199857e1efc3b0519785ee40828cac8190f020f345f850ada00a16ec2e087ad0fe2161c2c490aca3270e0c1c28052a32311542cc835906aa0b7c101834115f93a9e2c58ea6a31f067c0c2518d833e060a8c5c60b207a20bc29781b90172062c182888911262ba4459886f1e5605a48c4c3490fed38c6309860b0372063c71851878afe1fda8c2c5750bbe1ada8c1ce850d421a8c2a98193160d460640c917f8d3610c28bec82d170200b417c8ae8a2f73514531517993060d14437517780d624943c551758db241d28b9c0f701fe0612850d0a10c3123de27588f7116545c64e4801700320054499516f867638e28b6c33b06ed45ae2ae8633228545a60f486370d45459e0d48100a2cb1e4c5235163943e266451c51619cde29528afc325160d457622985af03d6034c7294fc188763f028adc7cf22ab208c1dd8436900f09b425691551392176c8ac89e0801f003c4035051801e4142773c00f1dcd2e7e0078b9e812f003c04b4df3801e37ca04ac00f0129010600780408133003c04c4043801e010a022c00f0089352e0078d4a9617003c585407d801e01f28acc33b22af15f471c5155930a028c4a18f2581c607ac7698c93027a3c9443d804ea2a7197441551518bce04028a7c5e702ad453628e8502a2970bac19a51498346060a8a3c2e50585418e2949062a28b199c2048830a287194c3504afb88c6116c57d51218602448289cc1f50d7944be59e8497224b13b422450f38d863e5485290f2a20316fc29885bca1e73a54574827705b621b2852c2591e1e1c0284cc1b5026d3e56113821f15f93da62be859f04523b4c22d835706b20d04873886f05c2221a769c223067e0d5a729c113026d38560248edb08be12ea649c3cf04560d624bbc11112ed25ee0b283fd038525de32f8c5a92df0c8c113827686db01241b6496b87ae258e318881892bf198c417493d8b0a24f24abc7a31059254e2a7894f863a1fa24a5c4570d8e1b8a4a2c54f09b124f632e85bc80c7018c2b2480d90f2012a2cbcb0300960db624684ba8267102458340758cba20ba039c63518a100ce2be85be8063185c017c54b0ebd00b60d981b5105d008e1a087f680230c040084013841207fc1a9401185ea10ba007c07312ee003c4b780112202253a008c07512a600bc018800f12de0da41dd8033128a24f40118f69085e10c4191831f04b60ddc3f9837d0e061c040d88e150a6606547ca400f80260044007807312ee00cc03a8953005a00c44bd842f08620c740998937214a258c1b687410b2e0a7c128838122490db601980130022003c1b6897b086204cc49b90a512c6426421782db128a24f4011891f12ae0c7c4af8c931ca6252c2f6896b03c6203444988870ca2144c769480d80260044007880d12ce00cc4bd8431085e0b6c0998937213242944b1891f063e255c4af8c931ca615f43928075127a008c43e889f009a039c2cf86e108b609e4865c25310dd394e2be8033128a24f4011811303be311c1be85bf0a62094c4478e531dc942961b680130022003c2ed85d3126607ac4b550998066004c008800f06da0d1c1bc810b022e252c2ed89889927) (q (ReplayFast.packedGroup 6 0x21b43bb91db13e11ea680d899513e21ea44fc885110b62fb23d4c99513e202cc05787a90d72191c5f5902318e52fae67189fd20362b545f547a999c627f44ca89f120361ea45f5ca0110a62faa3d4c06313ba178c4e485cb13c226544f887ab0f52261405184051aae47ca4cac791132a018c4ee84ad0ebe3fcc8ef85cb23e227828fac92717e1477e03185a713b9265680d91f510b627e44298a0100c627743c8809323e227842e591df132a169a8f8d01b23ea214c500885b13f2018c4ee898501462b542f189c9080a355c0898b8123e20df41818ae8a3ef161432e8be2a3eb27d48fa91f7140147ee03189dd13c2172c81151f7a3ee2fe28fcc1991e9d47de80d885113f21ca403189dd130a02cc05780a3128620dc35c879b0926178c4e481131c2e301c82f87f10fea16243818ccd03822bb27e5cfcb06a947d63cc89f4a3e72ba48f8c9851286044c82f8379068a0d1c435501b816602bc35e901b0ce631d28f7cf4f033246ae0ca8e52a037018c4ee901b0b9627842f189c9016602bc35e86470122023c0498cb313c946a6417816f837a16f2031cce313fa018c8d485d70bda27844ec857d23da46ac0b751ed87ae457e31f881882df018c8d485d713c215f40b78a0122be47b44c280a316f242bc44751ed80c6457c67189fd025a1a5c0518943116a2fc48e0c1ed07aa0b6c21b51ab8c7a11742cd51a982de46ac500515f82de280420491a913f2457c41751a9815e018c2f7816f140202cc8d4518b815e02b4036815f02ba032c082515f82de28040318091011e024c333866313c227942eb91de9e6f22ec65cc1ed08692fbe190915e82df05bc67189fd00c632e442889f910a627d40578bef0166470435c85ed13b21ca4315857d104e1a5c4c2894309262f8c2df81bf23da1bfc79b86cf0d9a167c25b80b70a5200348c54f3789261ca42be85bf0c7a18fc4c280a31286115408b8d7b16063cda8f6c985014632a43ce919097df018c65c8c510afa2fba65cc9e10bae408a5f7c06308a62fbc65c9023816602bc4f086790d7132e605780ad197231042df80d30212055a5f7c16f10a227e442989f50e26018c67189fd0146250c2eb85ed13c22764249845d08aa16ec2df859d037e02dc5f78b3d19572bb43814bef930a028c4a186cf10321e0c58190e717e105be03180af015a406c81185ef0bda15f44ec8bef02de166c229846113da167406984930b7e04240aa86e70dde0a343a5416f816602c40b787ea97df338c4fe80b3015e470435e416f80c6406c2f689d92046124c5f787090f2232ac37f406382de02cc05780630c8e1af2631c6d708cd018e031857d18c5479e7a191b58676479a0b7cce313fa05bc31e862b0c7e018c2be89c9102e46d28dfc7a11b8d46d60899101188e1a5c0518943236a0b6c035886d123646fc33581df080610c28dfc985014610148be8430a36b2614051842f08021014201919190ee462e48d866aa1bb038c1ac4f3988ce21bc05d859e995314d479c4c17930a028c20390dc838708f41b4416f982e018c2be89c919c627f40518943195227d44298a010b3a035c070859b10322da428b82e110ea21b4459816f038626140518f2d15d242be2038cd38f5e20b20e1c1110cce00b420481c29953018c2be89c919c627f405189430b3a166c5f4881901c2114c28b89d105c21dec03589ed11ce1bbc373821b04861c244e683271c2609f42338131087616fa60bc0630afa272467189fd0146250c60b8a0110a627d43bd89ed0b3a035c070859b20262da44bb851705c201ac43a91f111ce22cc2338169087a184260bcceb00c702cc05789e100c627e42ea91b50d72214463a40639392334c4f689e119c627f44c280a30122023c4a1809300c6191c33c866f14022794315857f0b3a166c415845b2315018e8f789e119c627f405980af0122023c04986b90ba627643918461195228043c287872322305c622806313ca33b63158fd480c7338c4fe89e1015e02cc35c85d313b211843c28787182e1dc44f8877b130a028c4a186190c2e0584280806319fe167c31f88170fea16042c1888710de07f41008909074a46fa031cce313fa1a5c051894301c201ac44589011182018c76d822d03fa080c48487f7030216546764c178fe21b1c3648c170b3d32a66718ca913f9334e4e489e119c627f44c280b3015e028c048808f1286024c66985d30d72191c33c866f14022794315857f0b3a03842cd9013207a182c415882f0a1642ba669ccd313b1477628091dca3b714048ed4cd393921644669808f0122024c8f789e123da47cc4f28bf91002338c4fe806d10ba46444e8861912820e3c1b280cd020546464c280a312860f4c5d48bdf08ba18fc8c851f399c627f48f8c57f0c56167407189d10b36404c229845d08aa0b8437386ef182e1c2410d8243139a012413c820b04121fda8f6cce313fa26140518091011e250c04986470cf219bc8f68a00a3df278467189fd130a02cc05780a30122023c4a1809320361af481185d30c8e19bc50089d923db2794315857f0b3a03842cd9013207a182c415882f08ba42be17081b90a5e42ba669c3bb139220044f08ce313fa164405980af0122023c037806d0126404c40c89e50c7e18f433786b90ba627648f689d119a627d41f98619128206044e6838f1a961c64024825b0436) (ReplayFast.packedGroup 6 0x24c323864d19ad0dce202916c815f0b7416c8276815b47fc4038f050daa01bc05680af07ee0fe44ea837313a20f8c8d18363121308541244373921228045fc8f05109627d405689cd064e345c11490ba815f24245008bf91e0a212c4fa80ad139a0c9c87240ad932a27540568d5f13a102b6782899d04a2201c1b989c9015e02b419d837b02123c1c0aa499d932a275440386d5016202b4048808f01260a5410d8ba318a60fdc6af8f43133a364c64c4d5f97423c125d1cf0506762e8a629c0ad0162201c14a821b132a27547828373139202bc1bc810902aa034c1ab8ba2932b3c144038373139202c405780ad07f20d0c1bb837904a2042414a815504362fcc4e883611045201e4848a0117f23c1442589f506e6272403189e9016202bc0568091011e024c4ca89d506860fe41bb837904a2042462989cd07023d0c5f983bd17ea086c1aa81e90532034c0ab8fdf100e357c4ec4fdf97f224245008f0510960dcc4e486d513ba179c3a24c53988626b24cacf05132a2e8e5d089d091b7236c1ee4995932a27745d18c5296632cc426b4c538d860cec4848a0117f23c1468b8ee9109627d41b989c9130a02bc05680a312861df43bf8c53110e2fc406980dd02ae04241bd907904c21e6c4378f21892a1bfa6afc06313d22fe44848a011e0a212c4fa8d1706e6028c4a184610abe12fc7ef804a97470cec4848a0117f23c1468b8ee900c627a41a6838b04da212c4fa83730146250c3be877f10da21ec025880717462762403c063100e27a24cac90914022fe4782834d071609b419d8d17109627d41b989c900c627a44c280a31e420eec64c89950b5617442f389e113b23d642af90ed0dc212dc25f848f1abe012a790c8231e0b27f43bd8f2113ea27f48ae8bf906e627243b889f11e0a321c3c287870fae1b5403189e9236e477431a90c913ba3fcc902c5e70b5547765fc87870f0a1dc44f88f05190e46dc3eb87610daa01bc40c8b6907762754160824906d146de1b989c900c627a44c280a30122023c4a1809301a603f407789dd0c6a47b42ce911d17e23acc8ee89e4a2bb0dcc4e48f2117f227f44fa877113e23c1464387d71a2e1b543a0838113b23fcc36190c910320eec84d89dd164e118410d85a301a60daa864c06313d218d44ee80fd0b5d3c864fe8091011e024c7a189f51e0a0f4c8648229139a1d044ec86e11a2e1e143c3837300c627a40518943103236e4445886d11aa21ec8ad804b1e4143263c2878706e6018c4f480a3128636f41a98359103221d41a08635114203a2782c909140202cc0588771236e1fa268bc70d13f12fe640d8bf898a73ba403189e9130a028c4a18ed319260d5c782863321922fc25fcc9fd121228043bd8c5313e9256e1fc8f7086e7256c4848a011a2e4814361837313ea482c42789f90e1a018c4f486e322ba2fe2905c9fd1212314c500520584360dcc09689091402018c4f48985014607ac3fe87f913c2044c09b8c0501a648144e8836706d20e3c1dd826d086210dc8ad82f708062334904c88f240f1264847520586e6345c4fe806313d21e143c381eb0146250c11483d31b7234fa8adc431086e0bdc1944d3f886210dc43682f7119e0ca268bc37313ea2424682cc3d1401256e1b989f51212280461e89fd13ba018c4f4863506e6242450080a312861e1c3c291ed10da23f44ad846118a22fe21b9cd1700c627a41b981eb10460eec1f18d0508610dce03189e90122023c0498f4306e607ac8ad437380c627a4385877d0d861bfc64f80a312861dfc41183bb03d634fc0088d2720d60dcc607520386760dea900c06d0c3147fe4848cf8a3fb1ebc4168301193d47ee3c28b06a3e70cec58b51f1803a0402671c06313d2024404780930c8e19344f28ce30c31477e16d82e1086d476e28c85130d51408e16f8bf0a03721b46f8c87b0099338e280806c993f1b0c3804c758d861c446404c7380da1d82637cc431931305e40485a692132ef43c887a313e2023c048809300c627a467489e50ebe1d84280806d179a1862036c08f00da242400d82c103052426048806f1212060416147a9889e1292031c06313ba1ea44ec85df015e02cc35c8c75015e02cc03189dd0f5227642ef86b90c8e0244047809323f619cc4f2858518de406c42989f5015e02cc03189dd0f5227642ef86b90ce620ec056809300e2135c6f8847b0a06327c4f64ad5832a10c24cac0d306aa03f44e847a98f52275403189dd016602bc4ca8a0115aa27e42f08c1695ab265450087a913aa018c4ee80b3015e2b544f085cb182f1ae43238df895ab338c4fe87a913aa265450083ff0786018c4ee86970146250c56a85e3086227240f28b6900ea10bc28c82db1e9d26563d489d52036018c4ee80b3015e47ec41b86b907f20d0c2f18b1713911ea680d806313ba1ea44ca8a0110a621448fd89f513f21ca460b85e31392044c6dd4c17932a280480d80b3015e20dc35c4995815e02cc03189dd132a27e42f086b90c8e1ea441549958f52018c4ee80b3015e26544f085cb0d722fb63238c84932b406c4138ce3100221743e589fd0f52018c4ee8697130a028c048808f01262b542f186ad139220ac41691450cca19741fb8407182e223c4f28903119a185c58c899510321464320806520f606640ca8beb97a60ca24cac0a312860eec1eb83d50762))))) (q (q (q (ReplayFast.packedGroup 6 0x1da452251dd84b6098411651b787aa0c9421751af8ed6291a7cfc3c306862da43c18e2907420e7c28c818f0ed62fc400882071f3d469602885f6a20f184430581bb220d46363b48a46a317094464f51798afa304a091c12301294596031828f00a545763f291478a723dca876c11d012943260e680cf2319425e1718332a0cb03140b450638ef62932828c2ed07613f7e10682ac9f2b1e8c63a4f1d8ee2291a787c34314713c1652d822914413b9e52f877b14b53ade06781829d2b28144ad8a389c8f1c8466dc46119b53806387870b14e537863bd8a489bbb018c00a90509b4f08a464c4d23a2ca2922687cda714fe18ac54e4aff8b02088c57f4d0585760ec267ec5390a3615ea67cc3f10c2d33de0fb81f9034a01440ad4ccb8afa1fda65ac3110ec1320e0318017003200544bf4c6989b6137428f848498a70c2c14e4c3b80a20a72608c317011f018c0474b8f8ee21dec54987b3152902b60568abc95f71c446ee44af8fe212ba301c34d0c051f0e03181a100f91f063e0809f0f8528063f9917893fb00a47ca49f980522bea4fac71b190127c601e90968c07209c30149ed80763a52277c4ef234927a63658c3a93c31c5485b49dd8156418a4ecc03d20c9170e3fc85c2841f0b5410749cd861e3c723d4c5410f5110ae10a9146824b033c09240b39bc22922056ce471589024e0318b8e811f005c773406d8c6a2062031c06d13b202b44f6808f0e121cdc39d8733139a27d4193825b04ee086c377845308f6132c0314091848e1bba047c9e113fa024c048808f016610ac7a14071843601c2031c0930122023c0598f4313ba27341c58063231647824f0c0930122023c0598f43015a42544f649858e56250e3658c80814711ec2d740638126024404780b31e86018c4f489850146250c2cf85a30fea18cc31b8eb706ad27561a1837a93a30fdc41649ad86862cda059c0ad13da01b44ec89ad13fa27e405689ed16b227344d689fd016627843fe882314020f8c202825b1c5227524d6c0b313c2018c4f480ad13da01b44ec89ad16b21b9c4e6845308f6277431a859b0ffa1fd463449ad8166278405689ed00da276439989f50ed627c43fe89d123d502ce03189e9015a27b403689d9135a27f405987090e761ccc4e689f5064e096c13b821b0dde114c23d807313b926b605689ed18221ba405689ed00c627a412189cd10460eec1f189d5177e26b45008c3d13e9304605689ed00da27644fcc73b0e6627344fa882307760f8c4d689d4816701b44ec80ad13da1b9c059847b13b902ce05689ed00c627a4058c6351d063142037c01b047a352a036c06f13f201b4641884f140202c405980ad13da1cc4608406f80de27843fe8c5298e718945b44c5380c6314c400806d016602c4500885f1a1d01be629880100c627a403680b3016201bc500885f1a461faa037c71918e6124c65a806f0e0532d638c80ad13da01b405880b318e61fa439a825b139901be037806313d2024404780930fe21b2c5f189f10c8e192457287612402279263bc90515d131ce665806c98a701b4682806313d201bc048808f0126314c41183e313aa37e457886470c9a1e444f286170c3234c42268c7298a702b44f6806d0122023c0498f4308561cd44e68807880a3d72215c0ad13da1ba410d8c6e80e3310c1a9406d93ea32d438a806f00c601b440d886313d2157c2298fe319ed01b64fa8cb5015a27b40378cf908ea2804049807100da140c63b842a80db27d44fe876b13e21e0c3c08063196a02b44f6806f19f211d450089e90abe10ac3c8876100da201c629442b996a28044fe842b13f220ac500806313d2194c67b442b93ea1e0c3c08cb51402018c4f4855f00de114c05189430e5220b4203842b18a618ec83584b699f301bc03884ad08fe113403189e913ba32d450089f50abe0244047809319f2279467e89f11e0a1fec70086169e0b27d43b589fd196a018c6afc863103533f6048809300de32d403884ad08fe1f1c5724cf98c9a18843504cb5996a27d4394806313d2157c03784530ffa3f8c4f04c0b83c6302a641c0ad1905338e40c86a305c200b48c14cbb86a60d6463ec34101d1035606a835698b3086c64c49d18122024c50087c70ec2338c3af49c993420ec2037c06f015a3162037c0ad13da1c2403789e1139227e439889f519f2124c03189e90ca646ba4e4c0ad13da1bbc4e480ad13da2004256874b0486086c0498091011e3d0c64c83bb10460f4c4fe49c980de27842498709015a27b43e58735139a2724377821b04b626144a187030e0a1fc43f986cb0d9e32a478787b11f9a24aa4e4c06313d202b44f68653197501be63e89f5015a27b439a89cd0e1233f44e886ef0436272412d82790ffa28040378cf58fe63192037cc3513e202b44f686ef047a018c4f4809100de1c04381879109661d843af82c319c61a848648ba113f9272605689ed0dde086c67a89c899fb31f467e4d178036040267ec0ad13da27d439a89cd04b60cec6328cfc98fb31f403189e91002157c3e587fd1402218c40d89fd0ed61e043c189f10f96018c4f48091011e024c4138c530c8e19344f2861719c6335e3e3876098a7018c4f48b77130a028c4a18d0d0d4e20ac436802d23c52dde32b8b7697f3195c5d24ba3896e1a645f1499d81fa26561c08366900f018c4f48091011e) (ReplayFast.packedGroup 6 0x323439e84810a3a2bcc30b86471a3642841d5882307ee4dba9b9d345264d4dc655b8a9114de4dae24989e8a64f1b8c3b88a47045228ba646d32721420eac411932107ee32349b586470a86346c9b7c82f26b94dae990932721420eac64683af003e1c2430b84f109fe12043a0882308a64daa9b6cac315761dc4567536ba68a027c1fb826904324d7410d882d0dc64d9a9b4c7a315854d9e3d18ab6991b42840bc809d003e1a1c57984f10a72120426584cf0e821ff4646936190a61ada646c07d03ee16ac6468be51d8e08e48cf5327813e02749b0932708454d965698a8b267a2ad29b1cad32586293a9b0c3f115e64d0a644cc89149d4d7e04f9340a6bb37fc569535b8dc62afa644ca3719122afa9acc33326af217c3f553558e724d0293ec38324f94d2e53b934b15954d4e1c18362a6a32af451a8d1114994d3e5698a990ca62aca99bd33715214d365668a950ca62aba990d32126854d2e54c89e115894d265668c3515814d1e2498a72a68b1b0c3658ab6a687027c04e8422a68309a410c533fa67e2a6a818d03115914cfe55a807315154cf631a859aa677086439d8268a6732a5c3298ab0a66f194c55553358c6a2aaa999c36306d20e0408153318d8a1b8a997ca8115061da4542502b952240ac54a532d942a1da450953218d0e4cb43fc9320a65b4cac2789264a657186c994c3ab10454c8699086e52652428423d847d075e0eac0bc874b043201f414082eea6534c84993c6e50d0e027c993873b04d208641d78618a64f007c23f851d0c2d4c965658acf153229dc5aa8ac4a64729348d7d1af14914c8699083ab21414c863a387452642428423b83af02f201f411982ef05020862990c3f1263f346c056cded01594c7652491e1a3c2291a98dcabb15921dec567531987ce01f298bc4c50a3e11fa98ac17903520eda989c5df0aea16ac90b86b8a623209c00a80190f221e8c49d876126020ae4983807ca61f2da448c530d980e039a985caed06ed4c1e0bc86190d0a171c2e293072613108c1d95307802a00fc1dd919d034e06a47a185ab02ae0cec4c38bdd22e14c16855892ca60701f4980c4f90ebd48468ce9210a5ff0734067812aa5fb1c3464f52fb8816355297cc1e10d4606fc09d52f784b24bd63d38700a5e719ec33b92b7802e4ada978c4610ee62bfe5938b0d0b462bfc2cd52ef86860da41f18a64a5db4284698861ca5d71fac3f2830705c61cd41994ff39fe61d7a974cc510b3615fc54652e78ba22e2a972c23f06d544ce0f481eb22654b8e43d804aa26f03f489b4e5782c6395a970c3f109b14b7e93c8a92a5bb1ba455e52db94ba4b663b58a5ea5af22b40b452d588ea1b9a969c8d522b54b460f583d30ef6456a967c6ad0b4d4b368158a90a5972a24964cd7d15014b1e3b58a98a58b2a5492d8a90a16724b4859893aa5870f4c21852c183d62ad295fc77b15a54af63748abea5774ad456652b98d5a1aac3f552b7802a00644a34f3383ca3cca95acac70ed22afa959c31d0fd54ac645f8886a55f140491752ada1f624ea955c019002a005c4c452a98c4a3172953c3c11c413c4e78983a088bf12ec22f84bea54b0a7414d82e906694a8e03e847d0b4d4a865378a77253f1dc4538529d94e24a6e3b58a72a4ab49545485299a52a2a6294bc5e30b554a569418a92a5270914377521d8cea4872948c7b7251f0cbc3f4510d8f56443280ed0eb20394a3607c8364991f194c31a8819191e2dea945c62b0c214a263ef82ee9ceb15fc73a52878c32185c0bc8f8f89f201f2359c3d30d6610c45ef82db22fa06547c7528587ca36fa838c6c120e21ada941c76b15294a063cc8a94a4ff0c9c7c8527d846a0d8a93dc3c307fe2da4218842f0c5e18c48e9886d22f949e63b88a90a4ef1e7c82052758ef62a42939c3f9073d0af615e80169f6f0fe47db5271a3a220b2937c6cb1c9549b63ee86baa4d70edc0e78184a4d31dac549526786762cda932c82324c70f9c930c3e500f9497e39d8b4ea4bb1e545de525b8ef62a6292cc7711531495e1b18c8d06d149563b48a94a4a71dc454952518926197453551d385c2474a896c2dd2259493e15a83b0a49b1ed43db8014a4971d7c3b283130f6a3d82924c0f12409491e386871b1459464e55e87251469018e0319192a33f018c8cf400f80c6003a5cfc063173d005e0318016802b018c00a401980c60062029c06300a50156031805480fb018c03e52458b02160c5765243834e426a126c2ed04993d7e03180191ebd34d603186870d1234d2696c86b1a5a21b2920c405159948fe91187f306f548f62028378a33b018c8ce523b913a22da91cc8fb11fa23fc447886d04be036c43752378d423f448064f9f87f23e7a91ac06300fa13d430b4f6180c600647b04dc383ae370a747c4691d1e1a9a919c4910aa612f2918c5ab0b5e177c240522f8eca1d7c18982c2a45b018c00b801500322462915c8410ebd48a61fc8ccca44f0c4416152258ca63282911c25b0e3a1c0a910c541089e140a90fc01f09fa0b1290ec06309f201f490dc1730c31486611b8e0c9d6f073475b5217834a07d290ac1d723fd34a63918d28a427065c436521182f20eda907c2b90ec148361cc860ca417418c52452018f46291a61dc7411875418e8318a44a3ff073c30c51eb8786404a8c6d18d1491478e2bf86d6a3c3)) (q (ReplayFast.packedGroup 6 0x42aca21943d1bbe32341fb93a708da51029d3cff50c3a0ebc3b24845a44e485421290ab288650f46ef8c8d08a620f442286870ce62b943af93c51fea132c40d892d0d86320c49683f7288d42ae2128ddf191a479458c9287125a0ae48558761128e0fdc67750ab991a377c2128b1923ca025c04c92150c320eac4118c83250e0ae48f287610f6642aa913c4251bbe32341fb83f1274e46ec30b92270ebe21142a580192881489e18c8ae5012d109690a8ddf196a489c212544b802a5102913d2151bbe32344218cb50c3237540c18077244e1d844208424a893005400c89870d0619cc4c4807320dd37566ea8014a6575094995847ea83b47944c38099255615f422986170c3250940c184cb098e067c35c941ca88f006483780150e121b8c3bd80210fd61d0418e891f04523d0c5c58f911265511630b86191fea4f449cb5443996a377aa1cc82f28372994527833d06a94cae03d922ea1630c643af4ddf991a377c37294032162506ca1c881b10460f941f3807d0a3a4cac41e8422a87332346ef90b107ee50e423a92ed286e06044219441928e50fe323882ea87332346ef86e52162506ca1c94030845506e04f8311061634c48dd861d012e0eac0bc8473283550f600a8543237550ee99f8ad2a873500c2298419286e1a1c33986830032005464192ab20de01cc4c3543796324edc30b5435958e29e45668b5515353e4e5388a2f15263e4c50a5379a6f24e12a19cac52863342c51a542f903218d46b4542ba85e50ac51f542f8676409ca16ca5d26ee2cdaa15ca39148e4f3c51e5411a8222b3aa14d3f715a5050e0a18294a3434684510542794ca0d0c9da54258a3a113423f54238f32297aa10ca6115a2409c5255161a2c2289aa0fcaaf155a4f84515541da67a41ba858d0b1083d506e177807ca83329548138a3ea82f1dac542541594f231b454d54139e32286aa08c76b15913e4e2498f92a7ff4ffc568540f80c22522858c843216150369bb8a5514a2502e6638a06a8132a0c53d8a6713c22a12a03d2ad12fd50169bb8a55188e281aa01c09d1a624e9aa00d3fd105a48046388955132e274c3598a6298e30cf463853ff92ae2b0a9feca8b14ca2b1c54d8a4f067a4f329fdd1af204e4b6a9fccc3114c94fde56393bf8ed62b32990cb4112a942c630c8617039e42c46984ddf9bbe32349768181276e185c1d58823242a0fdc9df9320a7eb217c3f58744a77f1064579801927b94ede698844d0131377e6ef9215276e4bb440d93d10b56132c7fa93bf0c2d3c167828a38a7e716ac9f8d3d125d94fbe5da8abea76f4edc20f53df8f462b12407d3c50fd6203c42f53b7991a4bb40e793b70d0e211441e8673278a4f7c18587eb01594f961c08364a78b131c28f8576a76f377c97681cf27a2185c28e844d276d377e6ef83f127ca4cac40d883d278a4e9c21153ed957e2b1c3628c88a7d7005401053e9a60a25fa9f2cc8d278a4f941fb932119f14f9e70c897ea7cb0fc49d38af327bd4f8612d8b04a78b377c1f883f70832187430b83ab10464c826efc3f1274e32349e293e11bbe10929f1ca5d27a7296c3b48a5e9bbf0fc49d38af31bbe4f4c30d53e187e24e9c21283f115e6377c9ba93df803200549eece1919054f6e3b8892c9bbf006400a8ddf09094f161f88617278a4f4c20f53d9a292208a9ebc1a31d6d4f560d18822a7a720f440d53c587e2185c9e280aca7a303349ce53cf86864f362be8b36a79740c456753c586160c6424387eb277f20f420f4e5f9cbe298a243c4c70a3e121a9d2c07900f60fca646cc8d242a005c9d293bf196a4f129dfc6e5277d4f261e98a44a78f08e417753c5a74a4bb41d58823191a34c430b9215002e10641fb9320a78708cc17753a5991a485400b831101264e943728218a7274e4c99253c194ee2b1454c8b5515954e4e9c98a5f176229229d2ccb501364e9400f801b25da060c9ce8079276f4e5c24053a5991a007c9d293b70dca4eec9df801702fe075c30d8d3109f20b0423f87610e661f1a9dfc315277b0aec10c53bb8832106c00b53b7a74a32341fb845307e2346c30b81d7002e024c20c82bb0c8e1c2410c821b105e4eda9dccac91f362aea9dbcabf26622b1a9d4c957156d4e9664693a90dca4e946988cb5002e075c65a91ff002d4ece417882d0f324d329d5ca5317ba281a65ac31919694e969d293b303ae4eaa9dacb13146d4ece30d81732757005c049831104314ea664693a9098e007c24283f1274e01e400b83190ebe4eac20f53b195a64eb69d68abea75f2b4c9d6c77b15994eae00d81830c36005c1858319107a1fac40d80aca753007c23f80790a3a4e969d293a783ae073c30d53a58036060c30e53a394b64e863b88a5ca73f4e6c6188ee6a73b06840c15391a72229229cdcc3114c54e6654d8c3714f14e5e26585aaa72b0cf45d85393a7222ec45288a5513c229729c8ca3f148e278451d4c8d991a4e3e04f809d0839366e5418d9b150949a69348a98a71b1dac567538b82b605740d28104a7131b2c380538794be29245578f19142d4e16542857d15294e0e3658a82a7032b3c5658ac5146a4dfe3c98984a6fb096c515537b950a29245b58a16a6f31dac2be8a92a6ef29542be8a52a66b4cd454053758d0e186a990c64726dd323604f932121420ebc64686e50e6a4d02646d321003e) (ReplayFast.packedGroup 6 0x218c1f6883b1f59032e0658040aa2f0fc4a8b8616aa5752bca9586732a5b19bc3ff54c9a9921ab440d49bd871e26f2a95d4f1295e203ca948d5e9adb35b45405529906e206aa92c183057a152c30d54d9aa3e13e4a6b876105665362a8fc75f06261d92a8ccaf114b553e633994b90c2e186426584c707e21ae40e29444a9e3203ca7c864729e22ed49d854f58566549c04b54f1901e53c4a7a8745099613042638dcb29f21a24a8b84772a3216ac069951f2a4a01f2a93c2650431549621294530f7e0cac159831b04fe0bbc78783bb2a42548c3bd83551499548e1aa8a44aa430d54524551f81ea53eea7d951d8f7e546ea6b8096aa3316ac07b80ff00fa53ec3df8ef1012d545e24283f100f201ec30e8e03003648baa8aca99151229345b58a1aaa272b2c5699511a96e2d32a87c233043154365318af115a5542e0fb914eaa13026c3e394e2aa0f185c27f85ab288a534ca82c09b0f8d540e3df950185661d82a7fd4a529fb05f404a54fb99064c1600b9304a9f353c430c861729ea203c3a284cb19f211dc26785ab288a534c3e180cd038a07343c8875d012a08cc10c825105060574a7bd31b281e53dc97e8abca9ef3b9c97e89eb1f3e2ae2a7ac80f0e8d53ce778807ca9e3203c05654ef847e0d8aa76c85d0d7a07140fa428d86ca0a341b454eb95ce2aaaa74c5451a6152b633a8671002d4fcea5692ed0b561a249e8480fa7e6203ca47874100f21474a5c861d1f0a380c926875ea9bf0d0c1d2480fa7e61d24265880f1036208c3eb94df08ee16ac00781a91f5a0fb2a13c405284d539e1e483a4a9af0af43b0509783aa0342407d09727e6535ca47874100f201ec28e848329721874a6a8f851c06006c9268763058616ac04f832f2572203aa68cf8509f2026ca71861903aa19d406894d126b1538e0b9817d29a201f2a6bd0970e92130426594d71f0a0fc42d594e329cb1a143ff54e38c32068475b85c90ffd535e9f994d70f221edc92687b5002e3d847af892d29c3096c97e54d7a7e61d2484b84cb29be11dc2d5944529aa191c27f94d6a9bf0fc43af54dd986220ac53254d78ec2535c15e94d90566536ea508c82a9b301f416180f5012d535e07f80f700fa3bc44a38df91231535630b94c70c39528600a8f61245a3d0c4e2892ca12f52843a084c709964fcc3d9875f0ec213e41f885ab29a620dc3f58307212d534e30c94450f860334a68cef10129533e9e88368a99b2a645f18a76a9970fe41d354c584c252fe5818ffc9e1f0cec78754a995262ab4a5a8b7aa7e752fca5794c509965324242807b07e2187403c8e0300360b249f98741084a099c3ff81d10d02529440d87d72951532697685ab298f07449e854c5a97e52bc32393f31fea1874411816107762ed453294c386863872a60c5b70e0552fe9f9936f295d52f62cf857d24a72a449298a98a6df4d74323936f296e103c9d1512782be2704893815aa977132c26386b6a9570ffc52d53139716185ca559312a9733fd430b54b787fe298aa5ac3ff14b952ce1148a4ca7e730f4a5084cb098e4d843fe874127e552c634386891bbd529600a8182a6c319cc9b053f3a95e1a249f98e1908a65292a57ccf9295b185ca2294ab813a34c2a54c7df06355296a528771294f2a04548933518a152966a494a3950601b455654a19fea12043a480790a3e187457990f50c2e060c00a87bb065e527e41b87eaa93b5284a4e83f914c2296c528949f14a9528655e8a77159e2a64a4fc4931a99527674a93952745526ea2788190ee2352274ace95148552663cc87a31581525e338854ca92b1cc439e8480a9270c4418582eea6f74dec54a5459889a1d9465a8ae5075e187c0eb9458a9232f7c522548f8e6a1d04240548d9526194c556548ba402255ca44cf5d145d521e527833b27695216371892c824b04942e454838eca1d8427f8791105a4adaa40ca99149a47cc50d547f923e3d7449a4dcb8d0e1ef46e5547d9e863d747b0547b857251e63d98760a8ef32d415c87610eca13fc3e35475875e187aa39cb13145d51c66189111944228e452a9111140d5066a0c8a9aa8c32da4a30546f996a1072149c15705260562a36cc51130d51ae5458a4f17c22872a34ca890afa2a62a24c0972891519e541895715154b6652e92d914c5519652a8113140d518e7f18a6ca8c3294c9bb859aa8bf086404b545d94a62a2c8138a3ca8b7289493f8a0aa8b3152c00c545794c62acc54c8bbf15a551567738a62a84f30c4a138a5516f62962a29c01728a5504e5318ab328262932a29cc83002a4c12a28cb6914c1513e5b48a5a9a730c6469c52279de62aca70cca63133228d26efcc830032005c00a8e18991b314454048459512314454c442587ee32346ef8425108a1b9465a922708ea4854a26944f287a0264a25544fa89a32d458c92870c32026415c83ab0ec20bbc3ed87c6a89b210c9439447857221043b054438a3a1d92913cddf108a32d42128c8d07ee489ca2181d7287a511c2379440a88f510c0eb8ddf196a489c64683f7284a1d7c2a580192895510e9138ddf108a109464683f723ca2c6430b8947284a1ccc9d3cb4d0041489e42184250836377c4228cb50dca32341fb845323ca2c6430b8987013213e4a1287fd0e76262448f857d1626167c19d80d31e8642ae8ce8368908b21149139215084a))) (q (q (ReplayFast.packedGroup 6 0x2174aa9402f89fe00baab7ca592adb194c52a556baa124f42ab4c07d05660cac1775567976a4adaab2c85d0c321af40cf94ecaac720ac54d900714f1555e7658f4eaa4b19bc2e593d6a8af509423f932b0ebe1d94a8f80790036549404e87c6a14319bc9eb4e1d8c32191c8219457176a26045328f9f1599340694b838e96ef4e940a182fb0dca1b5422987091a021d2c23f955707de4e941dd874d0ffe557c70e80f7132a16ac2e286191baa068c17883f3059a0b9c3b08791281e5434821953b1032146431d888b10da248c3c58b77176a3e7c5324b779ca2410c34c918113b2070425b8ae916ee29e270ed14921423872aabc3ef274a517caa59556aac3025caa255579c3a1ffc07b909c9a034e940a1885d05f61b9422984cb098211ec39d8e192aae24fcaaf93d70d02191c1dd8e1d0b8e0054a8f861501a206a41f9956105ce3402ab0d539105601b455a53d78c324f5c2e4555f813a54243428618aaaf050caa9d52d2975552ea2f86752a121862aa0c919204e24d2a2fc4ff0ce2185a70ecc8f057a0b9caa04c8f8ec23044a2f87c6927f50ec9d983ff14c629645298c8f14a9050e17d81431036208c61e8b672aae24fcaad87fd106e185c28e800f1e1e05841dd84530e12552caa98e1f1c3a294452a8b5514bd55764f08a54aa97132c267847b0e76552aaadc6190c3a1a1c698554b8776458c787816103464f4497f81f72a95555e0a1881b106e555aaacc3a5073e06e40b555578286208c40d86190c2e068c28e807d05ce555641a8760aaa729d45588a9719ba2b22aa8c355096e0ddc05b8491091a2bb2aa7c8c321e955365a98a6caa97055c70e93aaa9bf537c52c554985b61f529c9ca7f151e290c5b58a10a1eb0e941d082fd05590a060b9807c8287050c34482fb052624fc3a6809b013a1b9436a84530e1243d430c851d02e607140be94e300fa02543c8875d059a1ff441a82192682094414182810e760bbc23f857907760fbc35e836701fa4e4caa3cacb15662a6466e8a76a72754eca07939314a229542498704a727410c7ff88190a3201ac4928f9f0f1524fe344809d101f34c430b42938d12027487a86190a3a34c43d994e282870bec3728425052611f423d81430ce6186430b93d1213a24fc4078af52a8e4c9600a8177139b540c03e480f8ce6185c49f93d102c2203c1b483bb264a27343b58a5d0686387a4e6ca5f10e70d0c1fc8872927f19cc4299535058f1ecc423414385f60a4c23d86e5084a0b1c9c987fd195e050c3a54145804225cc4c48cdd126d050e57a88652a8e00543df950329b21d8442389cd0b5624fc30a85fb028a050c0685547aa3a551600b922d1906008446f89071f3d530e59f8950a7270a4c1638af5278a0bec37287b30ec24e4c30c883725d54e4e3d9876129ae550caa28b9e858f0bec149847b0dca4bb40b093d10b560b1c3fe874b0bf626541f78369101f3c3c9c9934b07f24b6a163c2fb052611ec39a805725da4f442d586e5084a0b1c34186870bf64f1441b883f25fe1fac4078b9f065a5292407c1a3033e0da4165c38b02a90b1e23d873525da058437284530e12185c69895350ffa027c13482c7173e060c00d82cb25120eec40794c314c554f6365941c901f206440787f10fea4de470e8a51144250762499222a6f329541fc9160901f4de4a0e953d0d32203c5f18a50aa7b203c52c541d901e3f8c528537994aa26b45494293852619cc17d86e508a61ff430b86190a3a50949e884cb099e131c39d87330d72067c0fa807d03063adc096815b059a02d4a0e938107160d341b483bb2a72206431e863f26f2167c01380e7114221d40548e2313a54cf600b906f19064cf44c3552fa7c22892a24cb0515590a4e17d84530ffa0a4c57a94492a5e1ceca9e541d95ea54bc23c8619283a20d4a6b87612a8601f4aa2d5032949550e03b81772a83025c161553f9c9e279aa9ece192a7254ec31a9460aa772abc52c89e712d23e7aa9cc9db12ba2a14a9bcf9f14a554ce547863514f5507657a87fd084a211c3df8015002e50746414caf995e185aa97d4252656547c00b54498e661ecca6b932aa80b1a1ca24897e8527109417d940505250b1e698809f00ee05dc1638219276d0a4e43295350ffa1b94a9782930996133c39d9533270154d669894e90d0e211aa99c6170c3a5354323816125fe0da41c5815b17610a4ea12847f0be64d2c3a586170c3a535403c8647213e058475b836905262ec2a97c70907764e9423f873b270250bca0f54058ffa0bec37287330e6a509423f85f300ae185c30e94d500f2191c0b08eb7274a07dc1b481571762386274aca61133228ca5d8cf0f280a3a541fc8bb0aa574eac51c55178dc61dfca78d2b10459534e2cf81990b35203e1a1880ea8730c9c516480f8fee0e943ab8e1e85f753c440794391f0a3fd426584c71036534c431867505f61862a69d4f128723e141f88ff5099616ac40d809d1a6213e4344883529a553e608b89f0a87353c4407952b2a2e53e4a978823103651141dd86ad0c8e16ac06994d509f2003ca1c5531976a2b42a1cd5312872506c2079422aa6320aca0d552faa2e53e4a78848509060fc403c84cb099e185c30e94d51d6e191c337881b0d62055c5da8a9b1516315c50e5517aa5653c440787450996545c41184770b56206ca22800f0352) (ReplayFast.packedGroup 6 0x53642f085ab22224fec39e9532a7f7033ca6c85e10b5644449fd95339fea53529fdd5252222033c3a1953327f6549488880cf2762536423b85e1179a541aa99c0cf29b217842d580ff1716131c4019070a9b35364067911109061d0c39e83f12a4a563c9fdc70927624feca1954d9819e444424187430e7a12141f8807b274a5364a995111a222565e06795959006206aac9d49915e15056a0a8a8aa8af24e452f542b9902287a888d457285611f406787370e721cc437295250e1244449fd9575a8662b4a9fdd3fb2b1555ae8139540aa9753549768d3128e302749e851118ff644442f485e128e155064cc8a1ea22300c42d5956b0c3215e402b8803101655048b18695039607540ae9111204e562aaa0c0312a961b040d281f501e255c4aa08946a8af50ac06787312a4a515cac79574ab23266451755759f0a55d2ac7d51f00623292a2bc0cf2a4a1b943988737285611f4a2b8d31013a55d2ac5ca652aff266451b5575a5da4f4440485aaa8af13fc2bc88090ff6200c40585ab17160d8c07f956b07e641c430c82e71bea1d82a15c0cf0e6e1cc437295251e7e515ca1555738afa4a52a15c737284a1b9439b87390e621c249d295330ff650acaaf5533a9aa0da2a92c7f9019d54264cc8a2ca44f489c55754d9849208543b280aca99354cc54c545d959618d4557543586d20d8c1c28102a803266451253f194c22da456752ef9b92298a8d0ca6d151e326c5564dc99032354e1e183d3147130a617d934a984f286c252c343184d0bee40c8d490ed62da452f42d7812a55120a1c1610841033e0a184a529b2050c25282fb019e206c41187091aa60b5c23e800f10c61cd48d042d785ae1b94a12847f10c61cd46a78c29146e535484392ef16252e8e5458a9b1e2e31442498ba29aa7050c25282fb019e206c41182d707761b9422987090bfe1a5c42c8d5308fa5324007861709c234c42a095251b925264821882d1056562ca5a4d53a84a55e4a849434976f1e445784b09aac22c245db8a209613409c6a98a1e894b0bec0a180cf1036208c16b8b090e6a515c40d882310c600c425295250ffd37265328acd14f22a6c5278493067a0d5406985ab097612dc2f18a1d026a04c421b87d11ac52c2640d882305ae0eec37284530e121d2c3eb8859190e1d8428e84ff284a0b9c0078b9f034606a430c85ab208630c45288a2114b2299458485d1140e10146934b0994ca2554323869514aa06b45f190071fa6124c3f885890f5a24fe4f6870285af0eec40a84530bfe132c26084c708f61cec23c8733001e218c85094210d2e517416b95610f3255845788a2114aa4ddc51c8c5116d6534c193914520fa10dc87581ed1612190a16bd45d13fe26045328acd146e2a6c78b8a4f1f62167c695832707fa0fec06e821d086e27c40ed8dc90b75033e0a182fb0e12033c49f957f0e661cd416b9400a34330c48d042d788a655cc9f88e9b13fe26044e18a6515a628dc53c8ab518624b9c12d8343143a2c4c0248cf3081a102c919827b097e2ba47ff82d70ab221b2ab9d55f1d37468474d9574a8030becabf87350e66050c37294012ae65094614cc29176955d652e8f77145d55ce22994252af255cc9fc54018e12033c17d957f0e6a050c39994252aea557c8d08bcd081e186c0b09400aaeb1c240a180cf05f655fc39987352abe24fc23f94250dca4e94aba558d9d362962ab9cad315162ad431a85a32ae62062a6cd4d915a1562e29189e9186a1e8c3658957007a09443ad81c106020a8410388890432245c04c8669016a124c4ac89f0ab13178c5c55587832a10daac2c82b0f46560e5628a93155a01cc54154a3a9462b12ac0c82f0f4652d2abfc0cf028655fa9f8d3f1213955feab4957da9322ef2abdd42f0ed62abaabcc66f0c2d55de5788a5eaaeb2ed432394cf0c3555ce1dd80d306d155a64ff898114ca2b347cf8ad2aacb485c35d5563a93220aaaabd40f2aad558652f90271491557e51b825b158e1b2c9cc555d94c6296431a8a52927f033c49f5509a9322bc452e8a512aba297a99cd33915a153765da9428a9b3298420793fea65750d45684f179e2e2a2a49fc09d1a623e12446c88d1125033ea6e82fb127e00c40a180cf0dca53649e2932aa9bb0bec49f803108fa050c06786e51ba64f1439a809b04d2374c7c287330e12217c70e87910eba537430c86470d0a558aa6ec17d04320252995d32b10be3872a6cc03126561d84a6b94dd2a121864aa985ab29b248b41ff944aaaa71ab43558e1caa13550c5cf82b32949537601894d70ec24adc4a394d9060e0acc2d592b9173e508e0bb8618a6571e443db922d15e24ada70ed2eb0ec1374e33a861929c607143eb8b778fb21af249fc2fb019e1ccca12932b0ebe1d943da8f850579033e0a18b7705f61b942298709019e1d2ca2b847d006224fc6e994230d2a38742e280150b56547c07a94d900fa1d7418682eea84724fc30c8e1d002a05dcab44e1daae255826e9d45f0af254b442e95650bc61ada49fc09d2a96557ca848e1c806313fc01840cf85f611ec0a184532aa624fc06784ff1ba5033e0a182fb08f2114c23d873b2aa624fcaaf8b770dca033c323957327f230c4a1194dcaae70d8c1b4838f01f203bc03e95450566323a067c4792abe130426586e50c32172406780412ae30af464755538286)) (q (ReplayFast.packedGroup 6 0x52165609225155950c613f831aa77f52cc51a53a99a364fa299ed3bf263f20a43595295a48220b27c9d45d150935fe9e595832a8e4a546bf8a8516aa299a6bfc59b00e651745aa8a6c99f74cf401049b985820ee2499d19d1afe42aa19ac93310120cd42d580f7263e033c49989b91742109467d94b90ff21fec6f9893308a6033c19a8ba113722e2c21285ab19f63fd43fc8d1b015a1cfc384935d273e3e4c3b89430a73f10149d44cfb81ee03fc4dc8cfaa63f0cd449985e10b5603dc07f84252b12033c4dc8ba119f63fd4240851f263e4fa442d9070a63f2e8468d907110b602b267dc4770e7a4c7a4dcc6e508fa202c8cf4933819e2e8419a84531266132c2d289b91fea1204a5c861d2376147c67d86470e121d249cf9345297a086c11a9484a97b1d243238367132a0a442fd868327ea437c9ae539f9a3624b436186e304360da44ca83ad0bf61d8c3fe93178f224c46415894699f70cd40678933099616944dc85cb1fea53643ff49b98dca11f48554933a62e0cd42d580f701fe034c5c580cf174210944dc8cfb0a3a11dc7c286170c8e4e7c04b8099126652f46f992b7262220aaa5ec099012e24dc3fe95af25554e7e0678335084a2e845c585ab01fe03dc98b80d3137233ec28e86170c8e11dc02a87491f0a4e7cad58d1b15e64f9e5da935c99f7467403e83b1056a0ae49f349b9a73e1c24372847b08fa1cd45cf919d059a0ec415a82b9126e00d446f890712fe25cca1b8933123e24ec32386cb009233ec7fe923325ee26e409e539fa73e11f48ce807d07620ae415a9406a62f0cd40678ba1084a16ac98b80f7171652f4ace8ff50e920154a5c8f852af2191c33895ab126e24cc4c495af82263562ad5c235002e0aec132832f07620d7414a559d8b5652f407b80ff098e11dc9b0919d00fa0ec415c82b5127650dc4a386471aed52f698b80f701fe4e7e3a28477263f467403e83b1056a4fa298bc0f701fe11f48ce807d07620ae415a893b286e191c3398cf99aee251a19ac0cf084a4e7c67c84cb10220cd440485f29023171430b433599f2132c24186e5019e10949cf91bb066a20442f78d4a866b1094067939f2af246ec67c84cb090611fc03c86e500f64c5c2298709066a4c7ca6c94bd26d724dc4c4893b26d6251aa5ed59d297a185aacfc369029e0d8aacdcad315322b149b58a76a97b19c435695aca92f027c134531fab3a55e48dd8d1b2b321d944c380991312566c2be86470b3e186c06983ad06d10cd6abc85f9094e46ec3a58381132a053419a931f12ce24dc0108989267b2d5449d531fab3a53643e09497002e372e13293bc866b346ca8f8043066a0a5267cc0cf084a4e7c8dd8ba11b96120c67c873d263d492e31a8a8299f3372c2428507019e2e842438483084a4e7c8dd84530e12492cacf8741267a346ca5e8cf90c2e3e143238681002e0aec1d883bb26ba35dca5155a9a6ce20aa67ccba108a646ec2428507267a346c03d95a91742346cad5885f2b5a027c9ac854b19f156b600b93bd1c1a0c243f555ab813a026cad3c7c926b152f66e58425019e4e7c3848453174246ec24285072496120cacf8741267a346c9a2848715e60a4c3fe86172b42086ca5e55a18dc6529aa5ec0170f764ef4184949ea94f529c55e533d930e247c04b892d006a241c4bf8099012a25cc3618635267a1b8c2c0858313fa168c0cb8818a497372c2428507019e2e842438483084a4e7c8dd84530e1255e4ace959f0e824d8492594bd26ba569cad055a9a68a46ec10d86e32979569ead1857d268a5684ad186e329a62de4a1980290ee2405c4f787871aae56968fe8b06ab47289c7ca8a92ab4328947ca8a82a97b4d144b689eb150228b455f892d15222adca5e936703fa20ac665866701764bdc4f889e8a49717fc3a68d1b2496261c496803511be241c4bf89890d8631442be86e30c7e089c443806b0fee23e48978a00ab3f033c212939f1b962e848dd931fa63e4fa2acec17f0cea186aa5ed4bd1501372e0678425273e372c39891bb17421fe4a83957d28514ef69de8016ab371d7ca8f95978f2220ac95b4dcb8dca033c212939f23762e842298dcb0e661cd423f807900f6147cace959f2b2e568430b86812b361f247068096ab37217c97593590fd6566c04b55a1a8762ffcac15597a3764c0c68d87912b2e251aacfc0cf084a4e7c5d08dcb2b3a55e43ff53ff880a4ffaacec2930e6611fc28f86e5019e46ec2298617107e1a1c41b94050fd64bac00b959b86120862accc7b32605372e0678ba1084a4e7c8dd8dcb2a0e50a4a4c959797da185aabdc76b2b05541e68d809926ff1d7ca8f87c69b97033c212939f23762e849bf874b0dca11fc03c93330776147c22987090ffa129ca838dcb2b0655ecaa34dcb9b96547c68d8987131202542be933caa0f10949cf94d98ce6185a9bfc6e50e7611e48ce90ab07620ecc3e182b9056a259c48f893b26fe00829cfc51d07e2467437283b1076642ac0c087c305720ad49db511194b6344451040cfab2e033ca6c9111273e1cf4a834693813e1a4aa92d3672a314e7e06794d922224e7ca83cff510124feea6a85aaa73f033c3a1952527f64444a83939eaa672af45658a350f3231d2a83c4cb29b216acaa594d908ee033c26585ab01fe01f407b93fb22225494a8387fb1be637d477853fb819e) (q (ReplayFast.packedGroup 6 0x1c246b98c8f291e1d0428e91bb1f0a259c46f8907012e24dc4968099176a251c3418673255625cc2498d591fa6353425b8553164142ceacc95972605323e0a283370526033c19a842508a64c1c408cc77099d051619b8293019e109422987090dca00c440887350e76323c688851d1a2218544dc8145212f344430a89b90c8e0ee415c82bf00fa06a48599097287942ce0108ca1128d323e98b8df3028b1a0c3398c770289204637283370526033c2128c8f10221ccc85993178582361410c50b3806242cc983c64719f24c5a859c6470f661a243418c7729ae262448f89370926488c3f88be290230a4c647882300621b9419b80cf084a114c3a5847b102237ce9bf8cf98c2a0eca647c3370526033c2128c8f0e6633e4688851d0c2a50944dc8d110c2a0ee46f982b903aa025403e9057835203426f9cd110c2a00c41dc82b9057e1d7403e943d260e06a46f995530b55344630e83ad0ec933e601887b30ce64f1441b8e1c991f1b9419b8293019e1094229874b0996131c23d847924c600c4408937f0c2a26e401883b905720afc03e9307034e06a442e86c11be6425c34a48118d1231dc408940498ef1a240c090f728790cde14980cf084a185c30c92872b6a147427f82b9066e31dca4783b1057205fc58c82ed191e05fc8cc945298ef0cdc19a8293019e4a1c15c861902fe185c27f842508a60ec458c82ed099e20467048e0d002d133e49a892d1a22247a19bc3350526033c94382b9084a1c2437283370e6a1cec1d8826d0c2e13fc30c817f250e0ae43b08c110f220b3458c83bb29ea543c6478f43006a24dc3fe8989092632646dd86ff022e219a19bc0cf05264a1c15c87610dca133c17787db061a0cda267c293019e185c27f861902fe4a1c15c876118221b94ada8b19077653644bf84cf08f61ccc4c38c8f00da20d4a5d8972899f025c3b0874b0f66251c20294828527133c3e5829319f220449a280cf084a114c38490570c8e3b4430e8f85216620549968741291e141c411881b075a2db43eb87df292e005c291868126f64d14417904326e21b8c16f882b060a1e8c4d9878d081231daa4bc26506354dee53c898113fe191c34a8a9b2732148c6ac8fd316414cb682b829310220cd4384864708a64fb49a2882b2b524804371822921971e8c51750b3819e415c7688f850c8e133c1498cf903fa204421284530e1242cc3a0932d07620aec00b86810ce24d74865959aa65b133c859948f00f60cd406790571da24e4c30e50cba0864dc43b88787136625c45498a71155a35647e98be31ffa030c58150b38526204419a90570e124d7432384532165415e2678293019e33e44088335084a114ca5c933d0e820ad41d883bb07ca415c9ae50b3a68a56a499393bf0dc5415e9cf93510ee256aa267c811015a208c0678425066a204467c829320ae3b4430e81790e8a3e1405683e500fa11dc1d683bb099e132c3e0874708a6357c00d81050ce219bc00b826525fe0c6c148938b03ea42ca149ccf91022033c212955b02fe432c14987411fea2bcc00b87bb05760994197831a8527432c0678cf910220cd42128749098e0a4c61e955b02f252c43dd82bb07620fd4995c32d293d0a4e0678425267a0ad48288292a197033caad817902fe33e400d8811066a109422987450996133c3fe90570d0e19cc00b82bb07620eec05683e500fa07dc23b810521674bfc98e815726f635b45d4932ca0af567499e4cf9819e50dc3238ed1237624ec67c80cf102250dc76891bb20ae025c61e94b0a0af50dc76891bb2165204606783350dca432c00d90570e6a1ccc02b829326562db441183bb07ca0f9c5cf933d213e5094082861d1f0a0eb410c94970c8e1a541c5881102be2ed49af532b8dca432c82b87350526033c9958ed11f0a1ffcabc8681278a217cad6543b8c8e1a04338958528754e4e0bc83f4a6bf293c5458a1d06762f72149c0cf05264cac3438673106e4f14ad6532b8c2e4cf469882b526bd415e06790cb066a4e4c82b8d5f10460f94a96933ca0af1b9422995b90e76415c99e86471da218747c2817900fa11f4ade93bd0d0219c4ac2932aab7b09943ff8681011d4cf630b86190a3a05e403e50578e125364128933d2692328482b533daafa27fc4c089c3149e2b1c569933d271156e6372874b08f256e4addc64729b956e630b86191a6205e404f807d04d253629c9c0cf21961b9419a842508a6556c3fe817f02f256e430b86870ce620dc9de80171036361413283bb0e96132c267847b1b164e040fb838b02be50bc9c955b9aab605e43fe81fd0dca1b5422987090a3a34c403e809f0a460b3415a94d926820ec4128826d0e760eec9c892030676326401c8377045e06f445e90430802223a865c6e5019e0cd42298709286e191c76891bb0c3a3e1449a893b02f256e439a8733123e24dc67c86cb120e237c01a8647187a1a0c339833b12fe26244b98493280a1fdc5cf8d0d0b12161c16687031d0a432c44355b9819e50dc76891bb1276191cadc80211892251aadcc0cf286e114caad86890d0606040bc898912ce008449d8b55126e11ec23c94052b6f2bdc03e55b5819e2bdc94355b38c8e559a98bd1bb262e1d7a824cae90b124122ad8d3310ee24efaad5cab7148e369c517559d856a0ec41f280aca9b30ad410c54bd94f22a6ca59ccc71439) (ReplayFast.packedGroup 6 0x36f48528be3092640740da8779160d522e416920112ae27bc4d989710d662b129afcb190e661cd406787092af218640bc817f29161bbc10d8245047a01f427884f5012e4d7c49b891f0bae096c6799170a91718640bc8735019e1bbc4d095812915561651a8f5d1499560617683f4876b0bb41da548b87620fdca43948b105a521aabdc01902fe187aab8d4831589556e3dd8846aaa70f4c52554f58ca22c82a6ed4cf074253462079086a99f29745ff8a648597015c1654943944e250c54954bba8762a4aa4fcf17297951b600b946d2555527649c8acaa92b096c512548397be291aa1dcc5115055016175831aa7cf1b0c5a953dba4da2aaa9ecc7b315c94f163658702a6f7096c2498113247d4dbe132950ea6bf011402085c8a6ab194c6bb5349946e4f84563532d8ed22a0292dd25b15294cae528899914454c5e5b48a589f2b2aec7ca8a32866f2114abd8336976329945b48ad2820b50744c440cf819e113408295951762185a94fca63153245e4544526d8ee22ab2925c5e106d52ec608287f9019e11345d881452b75380e94f8a6e99af492c5564c8f85d60ec25d8c105182a033c22681050ff205143988c8e89071dc453b4105819e11340828616884b4524a67436ba4da1ae213fc2ef25121f8435e4105819e113400e810504fe18747c293d8850b3c5c5f1427f819e1134384814509061a0c339827f015a114c237847519ad09fe24186730d0e033c2268f8500321a0c00f8145020a007430e8e0300ee0b240cf8187229253543238439084a114c3848bb104fe11b43a093452b42529c014828514c626fc4fd8a89146a2acc54c8845044e087c3198bf116060d2c66542858ee20a0e6a494a284ff1eec0b08749065e0c6c128827f05060a141b592ff02aa5272988c8170ee2387a6bfc3f914b52ec6372846f08ea1cd402b85f302c20da497f8e19071605745d84483819e0414226814526de120c323846b2851120e23a846f089a191c3848735090655e45da8a6515a634165458f0d15692ca65308acf150e3c3455844838c8e2ed4aaf446bab0220aa082c0cf089a18740bc810516523e142128d050d0e006461e87450e8e11ac03e83e50656209441d84829a0b0414067844d1a0a18740bc8b2908d635fc3a25307947a08a45125261904611c49304d7f819e113430e8179020a2ca45d081450872114c3848d050a0e11c46bf83bb16da4d143238bb513fe26044e18ac715162afc5278ab526b645a43ba8223067643ee443903306a935fe41181049a0b033c226861d02f256dc0824b2988e656da082c0cf089a051430e81791f0a041434386830ce600649e28b29015a033c226861d02f2051408286830ce63e143438019278a341263cc3d318f13416594864708a634146bf846b21f6493e54c8a890afa533287dd4a71b7f1dc44084d7f8f764cac03e4d0596521eec23684710e9201f4195949e9653114c237847508e601f4594870919af560c6bf95470ed64e12594c7bb26550416067844d028a0414add4337950a3e4c6288a94820b033c22681451f0a18740828179084a0cdc1d68b29191f191c9f34b298fbe1f5c00f845308ea1cd4a1d801904ce0c6a19bc425066e4d741d88647191e11ac238885f0cde2ca2647c07d05620064338885e965335dc408ca71150631b454945c7948a3c745264483856250c4177433788a61b9423a8473287601f400c82b125110cd63b89334852714f42a587ea820b033c226861d1f0a05140828647019e11340a293e6820b05e4323801d08a61b9423784750e6a11cc02b807d28760064158832d05de0eec8ce81052a5a4f1434a909f0fd617142e381570f2220ac9af41459f0a00c4a8f8018819f05140678293066e0cd430b8619286e4cf428e8d31075a0f941769495013e4d540564335828a56540a287f9019e051419b82931da2187424183ad066a02b432387090dca08641289349194250a219ac293019e0cd40a283371da218740bc8dd72929120e76891bb09050cde1498145019e0cd42128823066e50dc927933c866f3b448dd8f85066e1a1c2418d05002d120e49d897f21f61cc49ed43378c8e537432384530e621cf439f848326a220242d580d3066e133e78e8a44866f4d7419b8d77145d0cde415936704522ca2149c145019e0cdc1498b190c2e1864943817f075a0bb43fc851d292a13fcab8851d292a13fc04b8cd685270514aca8425019e20441498337084a033c4088c8f260e323c21280cf066a18541f88ff50996133a67cc1a92109323e21280cf028a0cd439b8d11284a185440484cfa10a06a42d54293866e051406787310e7a3fd430e83ad0ec61ecc1494337819e109419b8dbf250d0cde0a287f9066e10940678cf92b1d0cde21280cf1ae605143fc8293828a1cc4067873d1fea46ec04c809729723e14ad941458526033c2128337028a133c6478d110a3a498c408909718ee4fa2983d1bb27d1323e0a284cf084a033c1498337102200c464791bb26fe1d7c41d882527d1323e21280cf19f20cda267c425019e0a4c19b88110c8e323c267948f0a3a46ec30e83ad0ec61e443d99310899f323c21280cf05260cdc4088145066a1d2426384ce9023346c30a89b8899f114c688851d24c62044688861507720ae415f875d00fa06a426794d12879323e0a283370c8e0a4c067842508a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa145999456995b55f4599c285019e1cd474d841514ca28dc65686ef048a08f491784f90a0201f44a3817701e603440848b32995b2b4c53280cf149e0cf41e486ef1ae2293a599c3431665105606784151d361bbc1228285047a1ccc39a8709043648bc28084f900fa56e4adf891f1cce05dc0798cacab7f48bc27c807d0a02086c7bb95b8ab7b03fc2d755b994a2288448c817701e6096c06887ff023e09e40248a06a8fb21dc480947c95c72b8c5954415850a3a6c39a80cf0e121052a72c1bf29c956b61e4833d073d541e44994ed8d9e3f32736c5192aad32de12c8e6c882b105465b8af0882b3c3ca61899713a6288451c825b16260dec20a94ed196f1e4465b54ed90561c047fc870513b21b3443580b715c60d5aa72c1b5027551f625d84bd0a1e159274dc2850e6a562c14287350e123a6a76fc3cb079a0e5476f8e5ca87b141c03e461ba87a186aa25d499105950f642e86b70bda53b29bac40515a141562b38a7695e7124c5f187030afa52522b3ca670c6a29b2082c7330e6a0a1406786ef0ace08f45798419083604146a8d43d1631041627d810495e7033c3778567047a0914399828515e646746a887dd0a42415441b8618a0ab4674278823d030205fc1d690549aa30a149ba83b91aa2146c30e5375830205fc1d684fb20ab1ccc39a8267020a1eec04b831b09ea1f8482a410580323d8449d89370d961ff40824af3a6c60ec40c08179058a13ec03e809709ea11443fe84a88acf033c3778735050a2684a2582470ace2bccac0817910720ee2579c247003626843e0841907562bcc19993750f7214e43f547c1a2a20ee22b3c7c10acd512e39a89a1050a0bb411d91cb09f60ec4579c3f70832106ca3e44fb89f62bcaa1fca7709262a623e0c8390761159e1db83b102f210649dd807d06661ee42b387ea850b033c14287c10dde2e8440d8edd2b6a512c41183e700fa13e48dd95069dbb1cd43eb8edc8f831f0414280cf0dde086c5d08c6e8f830a1406786ef1742086ca1f87c1046e090440d8d5f10460eec1f3807d2b5a5394a968b18ab5b56a427a86af20a91f0614280cf0dde2e84a1f94990f821d2c4d095ad0476084c6af882307ce0ce403e856f0a4213c44e895baa87f0a1406786ef04362e84a1f8c6f98de293aad6c6ef174256b2a1fc735019e0a143778ba1134256e411d82131036208c3ee87d70fbe0f9c03e852109e256ec1fb83ab287e1862a46c82f12ae5232addc3b9063605fc00b55b9850a2e8406782850dde1cd4ad6c24728970bb44115097a912291a6f9ccb503ae5672142d5ad050a56e4017937f0a0237cc1fb8cb503ae005ca254df3805e4dfc28084f9212e37caadcc0cf050a56b43778b192b7208ec94355b9819e56d404c80970f8e4142adac50108a21d7c2a4937eab67346c160821909fe1d8418b87c6ab5b56b41429428ab5b0a14abe55a98c32185c0bc84f500f9539664c8934a8830904377515182f25602577c5af22a2169a446caef0131134635e84d10d750a1606787090e6a1ccc142893f1d1e223495b8a7902fe42cc32381d70cea1a144dc8a9b092640145f187911e2e1d8415c86ef2b36091a859c93f1d1e30cc95b43b593420ed4123488d911a0a1439a80cf2b521bbc122823d29ca191c747893f00320054a2083f7216605e41f083b2ab532e6c3b095a18f222fb2acec0151ebd223614280cf111a1bbc1229286a6af15f4664488d911a0a128d0c7911de141463b082b9250d3a3e3db90ce9b2f32d46cb488d8e6a033c4464ce3a0a2091a49fc4ff0f6a1d7a446c6ef134234243b04285927e1ccc53c8735158e46840678709050a557c2c886cb15a628dc4e1898113fe191c36a85ff0b6219bc3408685156a4adc1788e8504b6488c9c48533091a1e444469137143a0124747827b0a9e0c749ab42858c8e338c1428a9a99c71c2451b86cb15164bdc56989c3130227fc323866f156a18d440c86a30ef2078c8c1493f99c6468439987350e12191c415882f174a1e8c4f7897114e22a4c5178fd30926356449f8be299c746840678ce30b8b17142d34ce38e664684323866f19c5519e1ec8818a6bf1de457e4ce390561e8c417882b060a54fc4d98971158a29c45418aad0c6a338a8d0c7330e6a033c384935f2342557c51b8ac70d964bdc53c85910bfe16c412d92230922123444691372b422872446ca3704b6270c4ff8a4f290e0cec9018b37037a030c44651a1ab3a4d7c3998735019e519c8d0959b8b4e16bc07e85faa3431c24acd91a113de25c45388a93145e2ab45bd865309263cb46ac8be31fa624fe0de87f10b1224fa8d0c77923414dae3d7888ea3431e8c4f48c3512ae1ddc8d0936b10560c044ef8961147e36e483555a7848a42aaad0cae319e5519ead08b19019e567439a86ef0c32185c0bc9466ab434d7c06786191d163faaaced35f019e169c2e587fe89f713ec04c559789f60062a45c65312e535466a892eaa6d730e48d0535fa6be1cd40678b190c2e18640bc936b0dde519e122823d00fa13c427a851b012e569a9b5d36b15162ad456990c7149d4d8e1d983b706220b129afc7330e6a033c384935f26c54dae202948aa6c72c6437786170c3205e49b18245047a01f427a936aa6c7086c4d0958107620fdca33948b13fe26044e18ac7146e29e45698a9b149e3c5c9b186cb167a) (ReplayFast.packedGroup 6 0x18ec78ac3d710313a9614287490aea0dfc20b8709019e3c54afa95e31d4a57dcaf995f0abef09643d78c9eabe70fdca5b919d076235cc1d982b904921f0c1b455f18d864c7c5a4864723a657c454c866515122a648e0866721d22c1a8e0ca8908c614644224ea58e123a948e055e381520294384827b84b609ea752c70923fa1e1c34b85ff24262e043c387090d864c7c5a485ff1d49571615c807ca60f0ae47788b01131147063c291fd0f0e2d2436191c11702276c98f930714f6199c574886d15ab0f5c56a8818a60f191caf851c18d86578a78ac7090d864c7c5a4874d0f963c548e08a4d00462a228e0c7090d864c7c98391c0a63f00f401d8702a60f17fc34b878724262e0436191fd16923a92909c6c30f0a47f45a488290382327c37f803b0a62484a78acf15139d484eaf08898a3831c248fe8b490d8612b451e899f260e276c3c286e3263e57121bfc647050a105c3a48a2d06fe3cbc8dec99914b53cbe94382b907ca2c048e5892d1a3f35cc49f8e8f076e073c00b437f957a2a044d789eb12da1c2479787f1215e0dfc55593350cae196440c859b0b3a2ba4170851724250dfe85786cf0d9a1fc42ff837f237a14d468f437f8fe607040df882d0df20dfa8dec697150226bc4f5896d095a22644498889191a239443788bb00ca01a4233859f01ae4702797ca81135e27ac4b6874d095a1f2c38491bd15564cd432986570cb220641708c810f5e02344498ae9124623b43c595dd0a2e3cba8dec5ff0e1212b44b689eb135e2a0434b91bd105a1ebc5c095f323d23232afac4f90a4147a619191e8abe7191c54895f18ba6579a646ca81135e27ac4b695e10c7a145c64651bd905207047fc87010dfe096429889d91132238c79189f1092e1fdc05d8c41237a167a8afc3db22bd347e2988d1eabdf23b4aee4417882e2ed2af6c06b10da24045748563005a1a9aaf5c5df0b4d400e43688db200557a61728908a6271e1c3c28f31a3da04ca20bcbff145e0a1455b8971136627bc20b93450e9212b4384931316da2ab43298a932bd23cc454155e9819e3e92798c6590cae194ca1d882d0f5e224c47695dd23a63cc2af2c25b12de3a92a1dc6590cae20a42038ff92bbe224c11382db05c221f413e8c0d00994c4e5628a2f0e1250ec3239313155a194c5498a2f2bca57a2989c5df262557a651787090b9a579e12d870306fa122408485c8abcb1c24af1c829190157863338ae921ce21b2aefc6591e613a96589825b068a3a92873c63f21ce2062a1dca8323fa1e1c4b889b313de17fc8f6943b29132e04a4455dd8016095424d8702a913096c8d88ea58e060df42dc81bf1d4950ee5418971136627bc41486ff291241ac231863d2875576e0f486a8abb314c42d984450935575e0678adea6274c4c2d351bd8c7a119a20bc285268a1f2c3848417102a2ffc4f789b312e22adc5238a2f0452033c8de8a83004708a4371845b0a2e429401187ad2bb21024aeb55d9911e24743c6806521aa0d0487955d7a3a61e3448e8923111e222c01683d10861008e11486e308b642947fc86ff0e0220ac4168531038227644f68f23004546f62d7882301a646f2aeac0e507a20d62ae9c1c5033e07d2ae8c9e90a6230d43ba877312ae0704180906b15d203947698f2318f5573e2d785e71d8d57363ba82aaa4730aac3ad4417850a105c55e8a3527be538220bc2850e1248e420b55c590561bfc41689d90876238c232548990561bfc7fc882d0a620704752cf311131105e5178a47156e4d143c38971136627bcad5948907b6320420b87ad1d4948e69a287a30ee22cce6408a2c828f18642ba85df06d607140cf80cf03ea135c0a385a8961313d404b44158f462972142c4151666033c58482850dde299410d8f8117e6293a584c0cf2472341c584552d81ee16ba584c41524721cec53c8ac70d962c2456689c3130227fc3848a4f193a2c142468491050a29945f98e4b067a0ef40ff8355002202f44358ae9081a571a91cc415158e48e420a8b09159a1e4c51b828514ca1d2c25686cb15a2270c4ff8b330e12208c1dd800f0a0e206c431869720fa4bdc64e8e690a4e15841fe8af8a47310545848acd146e2b443a584ad158e1b2c3c989c3130227fc5998709149e41f464e8b050a26149c3b78285104629949fc83bb1c960cf47d88697201211141aa83fd0ac248e45454b09882a0a1439a958a882b033c59995c50dde10541428b09046e090491788231036218c27c807d034654b430c4b09819e2cccae286ef082a0a1441183bb16120bb411e800f09f248baae5caf114a557265788a38ab8f0d0c6388c25036e02fc57655c5882a0a14ae1d4992b7f2bc4a6755698cea18627c0c245047a48bc59cc82309f2003a599c28516722cccab44cad8cde174c2e44b3996722ccc5648799050a2bc45304adf8bce2b7a648d42300f92ce665682851666033c3848c91095a1cec59c95bf15e22ed44148791068656d437787610ebe091411e82a1085613e41d3809700fa05840798f8101a1570636686fe9673297c510879913ea1fcc59c55bfa932564c76aca5f1442261452e4c91995a2ccc0678c909d371e044364b39932e274c510879913ea096c8df910b10561b341bd87050b7214c459c4cad966632b41428e9b1e1e103c4168f351daa56e61e48ea899a3124c6688dba9d37)) (q (ReplayFast.packedGroup 6 0x58e4aae961d176f2edc778563998d6587c9875611ac2e191cb088a6323ca58d457891a112fd5846b088022ac6f02540c18618ac3f08cc15b82eeac23191c8f286970f961c242ff96352c220adcb0f56358c32517c0be8015249a5402b08c26d130e00d448388df1d4924864be89bf14ee2a2452686c308c231142cd82230b0616044378eb3124221e42d1878d01c65842b19c04b097d58c648c8cb1126958be4be89bf13f629dc5448a630d8611846228c510b361fd486281ff0402327c41485350f5e0e9c0dd8898ac572da452856178c8e0a14b1196171632186430b962b125958b699a8bdeac4f13e468d5619a84e4a1ab0bc0230e125864b139616ac5705fc27f9612ac2f191c94382b92c2e191c9439427059a588c58c8973126a00d446f890712fe195c32c87852c5336e4ad256278b22191cb1187410e1217fc34b861928be2c64943817f059a509cb09803511be24d449b890712fe58963618bdf0f0a3d3c56a88290382101c37f8b530a622262b0ec9870c6a25cab0cc7090046191cb0c961d250d588e280893f1d1e55ea9fac57727e9588690884f90ec94846908807cac3b509c8f28b1905725874b0fcef12a1e1e448c5561d92e624d44bf90c7130d586e6848ef0ac33191c0118709250e1a5c323826d0f9617fc15c8b011632581cb0bc2331de208643c8961584a24bf2b09ce8f002d58460258513097d582e17791cb043608cc62289368517033c14594518ae657d2145d45105160a448cf542787be0cc4a135607806a237c483897f1d4a261aa28c37f233a509c03e8179076e0c448ff8422a84f0ae411f82ee9f2b45a47aec6a110da149c0a3c8fd1be5008e1428023028e3e5456141478046051c1428749019e57bcaf68a4b14664dd47ae414780460a1455d8acf028e382a68cce091a32259a0a3c147050a008c5198abb149608a4567955319314c1e3598f01880e3cc20a3c023050a033c3a481471e022ed27efc7ad09321bfa780d5eb1f4a4ce20a3c023050a2aec0a38748882f24fc00c4147882e051c6fc8a60828f051c7ef837f00f613e42b890df10be3c027efc3f7105d37ce574856303c61a920a3c5752be60dfc0a386711be5105e06795ef082d3d7e68d818112cd105e5678417150d31f61bf89d113ee26ec4bc87910f5e2ba4436818700fa3bc458c8966882f191c0a38a6128a218fc31e83c307fe1d344fb89bb12f22e0441687af0f0e222c43688cb15d206ec1d18fdf0741051e8ce8b1923ca185c4b384ff05823a3c1db817f1ebd008e0a382850e92105c011948b18fa2db4af692652c0d31f61428147145a26bc4f580230b22105c3a687cb157a582c5559427148a36e4983882b174a20bc3d7840915d20f4c5ef889d120a18e43c58225064639f41ac8c0d18f94c1e1428147284e2914011960b1862296c5558abd135e27ac4b6930717be101c34d863923be57c2a13c285028e105c011960b019e1d2456f8a1315562af4a458f7f14b60dfc1fb9307105d051e1428749082e008ca4581471036033c41195ed1f4a16bc42c81a900fa0f94a135397ab7a03fc9cb4147828e2ed2b07d5bd00f958366dc8b06abbf3174415863b0c721eb43d795deac17033c14295eb0e91051e1428749082e008c0a3948b89f215c423b8520a7370d2c4f84147819e0a143a484170046191c0a3870929161014361931f169220b43c896092c1630c49cd86b31471582e323939cac13029c0548434a73b18648f2952d0b5e538c9ce548b880a4c1e06782850e92105c0118647028e20b43c8864723ca2c649438fa51de2522c98341478bbe18648c2836b28be47943eb819f038a033c0a381f529ae16a40788044ac0f30c452d5605802a3d82b01d0d51d4558061a98e7d1ec60f4428b8ea2abff149c37f55ef89f215c42905319844e4a1498c55ed801e208aaefc7872bd939767ff8e5ca6b303341b44f01a6b21fac4c7c3070ec5008e0118bb486ff4674113c3b3076205e4ae24023850a105c3a4837f044e191c5b687cb004625344c789cb144a28acaf78a210c06101457887af23a6196432b8ae9113a579caef8067000e57f40738f00abdf4a1c15c83e5239624fc6cb83b702fe3d82af3c82d0f5e2ba4447886d119a0ca487740238e122db40118a7f13b620543a687cb080a474caf78a7f0ca629ec36186472bfa282c2ed95e6abfb07ac8ed55ef8cb257dc361931f0cae2ba4af2c9050f19008e011943b814e02a48aa40238e122db425687cb2bca1b0c98f8b49102a1d3401191d3287657f452155e596da1f2c38484ad2bde1b0c98f8b49102a1d340118a430e1212b4af795fd17025792afec3ff2bf72e8452c55e58e1257dc361931f169217fcaf255f3819e57d2113c37f0e12089c4a6898f139628d4af98a2b2bf31e148fe87872be157ce51286971396263c4a687cb0e1217fc752d1fd0f0a47b43c39213111621b45c088d515d20ca40da8434844f3a941bf8285044e1d22a44c5630d51089e38484ad0f9652244fd8a89156657bc11382db21755226af987870f0a1c24afb86c3263e2d24256948914fe195c32c8ae9111e21b447d863b0ac620640c986a8a9131e1c38495f70d864c7c5a484ad0bfe5224af7d5f70d864c7c5a486530cae1964aef95ef112557ce05580a713b6279c31a86a8a913484ca4455f18cae1964574886d2bc7) (ReplayFast.packedGroup 6 0x29646388a42a9df279c44c54518d864c7c5a48461188a166c2d1878d0b063c8c033855923b6088c25f813501cd508e32386c325a64c7c4eb8a6d14a2195c32c861709f257b451d833d0fee508c41484110dfe21dc47795d8a84718649b5c16118e14b4eb11928707ca0cc415c961f2c16472c4c352af832a456a90dc5fb0b4d484e5908702a343169c2d780ff00fa4e7419892b8a13302ac05289df092612f27ddc48d08913d7e299852b1a513976046819525a531f68af822317e23acc3fb8bb786a2167a106c20d17690a2e2b995f2841b0a141068abb159e382c106828b14962b3c4fb89bb12f24dd4359428b8516191c0118741050a2edc30b94b909f2583a5dbc20d0046191c145961914c22b3c1428abb059a374c558878513ee26ec4bc8e5c89d3098c64f428b841a2b3c1428abb00461d0453a8709150e0a2c5db8a4b0f0e29841e484610d86206431e86e313ee25e43a689bb0bfe13a25dbc20d050a25e44dd89f715762b3c1458a611ebe2ac43238bb7249a31f27afc7850f0e397263ec0cf18f92ede106828b150e2b3c32380230e8201dc11f8bb715624ce431a86190c2e3adc3d485c90bfa31acacf4bb78c8e29848f29635176e259a145c20d150e2b3c323828b1ebe4a1a57fc46115fd3d7e5258f5f17bd30662d1859b01ca30627afd6230c6a2c6455889671de24fd43eb87d902fe1af40e490808517008c106828515762b3c3c287870515397632b86591ffe39745f8936b105931f6a28807d2436508c4b344e988c21b0c8af822317e23acc47887f706822c0c24684490a5a13b2145c6472c460a2c55886570cb231f427c8f5f0c3d083614280230e821c242ff820d268a13a44f5936714de2adc55e8c3513d2255c180853113b2123446288f31802103c3bc82aa89d30834142934500461d0438485ff09d227ec5628a7727be35f661a89e912ae0c0429889d9091a23144798c01081e5732274c4e9041a35f40114f4183e24f4276fc3df29dd35f606787410e121f2c2ff877113de26cc4b88a710f0a47f46be8a470f0e3d044b889b313de164476f4d7d84da16bc06980fd0f0e35f27a0d26d0cae1964b064edf8d2e58926bec9ef136625c42028a150f0a2e04af381bf213113a61068285268a008c3a087090bfe35f44b689eb135e4d9c5378ab7157a2a0461a89e91936255c1808531091a07044ec8899118a23cc31a88190ef21ddc76f84e9247135f61068285268a008c3a0826d0f961c246be897d137e27ec5628a77151230d44f48957188a11843b987751f7535f66be8f4124da1dc456e89ef136657e27a0c6971e813eee18081ff20d6276479194d29f1f1dc43c2881713de25c45388a8308c218fc5d4886d10f623f4025845e9e8317fc3b889ef136625c47528a82841b585c32382852342493410686190c2e13e403e817302ee4fd44964921a66a513a106d1a1019e585c3a6864700461d0413687cb0e120ab4106897d137e29dc5448a630d86311416f8f41069a0cf411189210fee3acc28c891d0f193d065448a770d86311416f846114c627ec4df897d0e9a1f2c2ff8f8f1566195c32c8f411c7a534c7514f418fea160c86281ff0402327c41487af074e0e7c444818d1e813e3e5448a770d86311416f89fb12fa1d343e585ff0d2e5144b17807d0a32061c75142ad8c32185c27c87c30b5d0836b0b91a1249a191c011874104da1c2410682ad2af255747c7961d27ea06b490986571ffe18d431c899f13b625748fe888f1f75484e2ff8a7f13ce4abc19e8787242656e2abcc81905c25692156d24d019e191ca28807d2846191c2ff82ad2437486c9fa42ad8d2e1f2c3849606841b4684b0b8647004608341568f8f8c32185c0bb8f8e855b1c243a0834d055a493413692af16d218d44cf89db12ba57e29fac93f27ea005a957ca6d12d229fc4f389ab12e61b0c3c2846103fa2c9c3c3822d218a2304a69888aa49b007c95742ad94b225544cb89d32bf108361a680cf0c8e1d04136870928a201f48f2924d2846191c8f280cf28a201f43a08709041a0ab4abc87d70fb21adc35e81f30bf155e649f82350e82535c0f7836b0bf203e44ca42ad930e00d449b890711be262423086c30f0a47f433286e305be5782106c18723ca1d34abc945f0c3248740b083ff07861e1c578878507460e843c882ff041a0ab4a6b88cb120e237c44553f58f6e535a926c1870c8e2944529895513a6118436187850dc60b7c44588c1045a07f4a118918a343033cb0b874d0c8e0a143e582cd27ea25b44f58abd14b6468455586571ffe4934b088a45196218e48bb561194b626bc4f5896d00f60b34a278639273a3974677524d850a493455e51a194b64794b1a8af1234224b2625c501189611429fac2850c8e585c9fa8dd3019e008c3a087090c325844b1b80cd0b5d58de8f2833100ee58dc1f7961eac23185c198807b273a08fcacd87910eba16bc89b82ef06ba01548c58294ab4b20643c296290cae1964b088cb1079a273c4a889932b4958464aa9610ac5329646588a42ac2328e44cb89d32c51374e03d861923ca374c9e89230a7eb01dcb0b864700461d04b08924d137e27ec5448ab3269e298c36186530cae196430c86171d6e1ea42e485fd296e04b41a18af1130638fa926d1e500460cc403d82850e8258e430c861702fa13fc92693f4ac73))) (q (q (ReplayFast.packedGroup 6 0x251a644c2850e9212b40118a3715a617f43238abf0d8626044ff87cb0e12033c3c38c89156a35f46ba8a1d15be179c52783d304520d6406985a89aeb31740f586390c7635d43534d7d8c8e1b0c4c089ff15161e1431a91690d4235d643688fd0ac614acaff4c8995a657ac3388675256e19bc54d8abf0d861c245458dff051632248ce8d7499132afc3c28a37138626044ff8a4f19122f7c2cc8f689aeb0a2c15f83b7242218546be4d55957e28dc11486c30676306a610c5e71715164e36187f706920d2c3c2863f17e223c42c98b030ee244ba5d1ceb318422c0a3edc249042a58822fec023050a2afc36187db1eaa35d453283bb0bfa293c19e89b106aa28dc06980cf21aa16bc5328a4f0e122fcc3a08a79138626044ff8a8b16da2ad47bc863315fd17f601187db1eaa35d41dd8b6d156a033c2fe85af01fa28740f59087086117f67aa87db001e008c1428abf0d8635d4067881b0fba1484270850721c22b1c5b68ab5069a29941dd8ad10e122a2c68f874914f21ea42308c451746086c9eb86190bfa05844ca80d30b3e1fd4a6e4d1f956a1c245458abf0d86270c4c089ff0e8228dc3ba92f71a3e18dc75e8bf1110e227c2c9935b043e3acc2cf87f7069627f4073844903d612546aa84308b27116c2c987f706960d245814d759eaa1f6c01182851aea1f6c7aa83e707ca48d40118b19128e498c06783e3050a1864577861710360eb41d5817f0e9213c43eb87df292e4ada6bad26307ce0f9491a8b19128e589c1f18df316da2ad268fc709138626044ff87cb095a1d0451b92f71a3e3e340f483c10d5235d42184f8d97e221b444788fd03c652227bccab50e122a2c53289c3130227fc52793f9077a0cf45868e2d17e63bac3a08bdd13f2088c53c8f7929de30626bac3fd1ae93d5641187da9be7293c3848abf158e2b443ba86c3138626044ff8a8b0ee637cc31b8bf1110e3d543a08a7908c231141118eb30b3e037430b8b0309c23eea7aaca4f157e270c4c08a3727da08a422d85991f1a0d5c1a0886e9be72b1c3848abf0ee6293c3ba86c3138626044ff87cb161a4bc453c8741146e4fb411492f708b6347caea8dd38d862fc443690f311d22c0c47e8df30caa577268fc7a50dfe14c47ca4c7d8fae20723edc023050a2afc5688ad30fb61dc45638d1f274a31f41f791e50c2e033c9ce85af2a5a1e443ae8361128e585410c4d1f95a61dc48598ac68fb7008c5698285157e26044ff8d1f14ca0f0c3b88dff0f0a1e1c63e85910c3205846e98ab51ffe2fc4443886d1186227c46787db149e26c419e835525a23d5487a47db8c2e13e430c91e5019e4e743ed875d0b5e54b43e193c7128d374e0678dd3055931f61428023157e2b4c53287870f0a0f0c3618ad1138626044ff85ff151647b45f88887115a22fca11874914f209b42308c452a4a31f41165525800e0d241009558aa030e941fe816aa8471d04abf4d1f850a008c5698dff163247944a382c11a3d4ffe15c83b6a5a70c441d952b9a572169a7f7c2b107613cbe2ba84d10d6e07142f681f49d7700648374d7d8f6e389a60dcebb0fed0b5606785c480473cbc01193fe8557230c1554023979a008a106c5730fd5008e79780230e820a1410695250e120e4455b8a6f26ce27ac9a285ff186a27a46bb8957060214c424689d9118a23cc60082d505552bfe19e822315fe306c3fb420d9e5e35f410687a32b7d08367978d7d041a297430c81611fde208a6bec20d00463cbc58c8d7d0c32185c40d817f0fae1f7c41183e524c60eb41d595a909e235dc49d9497002d35f61068709050a008c3a08f2f16324d142ff92d30c32185c5b681791fea169c2d78ba102021744a11948d105242649f38d7d15254b4e3a0826d0f961c242ff92d316da54043d18d7d13b611848215501969220544f78aad1506311416f95010c6e18cc75152d392b2266c5388b6d0eea4b4aacfc2ab180154065a4931f25a6540454189db2b3d540698f8b4908c2311482185a30b36086c06987f5226a5404acfc7a31af9540623085a3155a291c57f80e31ef253be2ac887b2c654b4e4eb8a7114da299c4ab89e9186a194c32b86590ee60c0443b888f17e223bc24d95d908b6534a870c0cf2bda13e429087dd1035209693188249e5f2ed4797820d0c8e479430c861709f213fc40d87d729c64fd4ace896702ee540403e4f798fee43843714f2f850a083432394ef00464b4c5408f2f16da4cda797cb6d0c8e3cbc52d85b12a322aac32c865710523de2834c3bd085d3de64d789eb12da0d0c632924520d23de2969c64725a653be06786190c2e208c8f2881b0b5e13e43eb87c329c60f949e852d38e121d0406794ef16da1c243a092d2aaf3295419e8a3ea8a3296419e8a42a84729a43298a6ca5a72d2436186470e9a20543e592d30c2e5144a1184f9105a1bfc64f909927ce57b4ae58301147e2a3c62289d904562274482959ea9df191ca7786190c2e169c2d784f90ba257b476354ef8c8e1b0c969931f169216c42ff8b6d2846514441686ff193e070418095cb0a6253bc2308c45208607fc16f8ae91e463af42cd54518c8e185c27c95ed0c320584a1186c325a64c7c5a4874d102a1f2c41485350f5e55e432c95a508c2311482182df111221dc5748ebd11422494a2855a58c3205845298c711479567e75e9450aaf3) (ReplayFast.packedGroup 6 0x35545f84fc997f62fc26aaced306ae3acc370859e82671e743e68fd915d1008e099802321652cc606e89f8850b1df460c4133850a2cc455f8023159a3f245988285004604cc3a280cf2bd6355454595ed149e4ae450e912101c629941de941aa5732b340678d552bda293caf58a8b0d2e2afc4c089ff025a4484532833d1dd643543be886d116e2fd4612925b836207b28c6d4d50b5d2cc6142802302662cc43a28d5f15721e644d789eb0e1217fc34b918d156e496c522882b13d22c144ab853103820c0444c85b324cd496e4ab8ba12955463655c879915e2296c890c0cf1aaa4992870c7f51dd143262be8e4a9f7716ac5a485a69afb22044734b95880633325a4cec725d92cc65988d7d02660a1401187450e12033c7dd93451abe57ac8c6882307764384a4c8b49204a4c7c4c88b952142004c82e90c91752116c650912128954386a4c8a8513e625d44db8ac12ba220aa864cbff150542865ff8a149f770a140118745026635f459880cf1f7635546af4fbb9abe57ac41183bb24c63eec3cc95c915e20cec9d54fbb9f762922187c2b92395085e187821704d53e5624b8b209663008c59890b29897179c2d34b31850a008c3a285ed1f2a1d1c8508c4b29320144099876916622bc42b7926314b9428601190a12167218c40d8132a1430a1401187450bda42cc7ca8d7d02661c240678d5524c61e643618b49204a2e544c8848921422bc451c8a551fbe125c2028b21180542ce7ca8d7d02660a1401187451492033c6af8fbb9aaa498c7aa8a5e96631c243618799019e2cc27cac82302653d561ff83bd067a3aa26bec133004635f46af4f31aada56326bec133004635f4a4c8c4b10460f8c4168769296935f614280230e8a35f40994ea589e213d42554d7d819e208c0078d558ade57d2656c57b09ad312e5ff8ac082670a14011813327612bfe2df849715da0dea30dc3510dc5131e35c84c72bd5164e035890f0c85130e16082188267008c14287450986164c30d949d0e121dec4f98975136e2abc57f8a492bf21e143598ba50f0e36e48fe813295ff1dec4db897513e612b438495f92bbe033c56f8a168b27130c01182850b26186e4b689eb135e2ae455e8aab0f321e0c416882b0f02101caf845938e1235aca4e877b13e625d44db8aaf2bf22e942c944c380460a143a284c3019e57aa261cbcd0985164e5a4882b105e1e643d789f326262b2a261c593050a130c4b689eb135e2af45228597880a1aca261c5930046217414287450e1235ac26881db0986496c3618fdf263e2d242be87f70b2e2b2c4fd8a4d0f3226448368341105a20ac24b886b080e27622cbc6c3263e2d243bd878523fa1e1c4f98a491e624b0a261c709050a008c3a2869710ba1d1c13685ff0ba61adc2618cad02122ed430d8cf11499164e011885d050a1d142c98aff15722af43cc859718962a4268fd511159532360d281a706c9312e2e984d10d6e130c65690c90c312bfe2ff870900460a143a386970b2635ac1368bb50c362b2c3cc950c8c371b0c98f8b490ef627cc75245fd940e2da450d4597950215f45bc8783105620b42038c8c8b270a1401187470e8a164c8ce83e10ade186c27c80ac8b2702b458c91e527d208d41609333262a0da216acb2704562bfa011c0231a3e1d0453c85930bfa191c2cb88230776033c6258a4f1f961fd45f182d51535312e2c985971046206c06785af10b21f7c68f87410bfa008c62583612a5a57b4acd80fd06ba5354340868500aa0a5427a92b704ca010a2cbc0231a3e1d0453c826d0b2617f43238285157e1b0c56889c3130227fc3848a8b08c22db455a8c4522d23ac416f8bf1110e21f46aa8a4f04463acc2cf80dd01c6165a6aac28500462afc3618d1f0e8229e45688a8b0bfa164c5b68ab50c8e3ac462282df130227fc8b48887117e2fc4456826d0bfe0d34625822d14ca310ca924d1f80460a142fe85930e922db455a84ad146e191c55f86c3138627fc38480cf1a3e16442d788231f4a169c06983bb1536179c50e81eb1a4e303477186a7027a04dc0de82f704ea09c437187011f8214ac74684649a3f0a140118abf146e164c3a48b6d019e355453293f91c5a43844118ac70776003c3b98d1f0ae213842904d5580460a143848a8b189635545274c4b9742164a2e2c2611605164e01185930e8229e41428abf0e122b4c3618d7d156a1e14067826d0bfa191c4c089ff1eaa16442e28a651a1a0f0c6ff8787110e21b444f88cf1896293c19e92d10fee0d547bcc0bd01d1312eacd952d0d0a312a2e2c70900460a1455f85fd0c8e164c3a08a791afa2ad456986c310be033c4e1898113fe171452783d30f0e3de454d939917c63f4c0098589297d3de63b88ac70d021a1495b832f0f6e0afc7b9c7eb1ee61d8a2e2cabf0c8e1d0453c8ad30f0a3d54acd8abf0c8e29e456987850b8a3d5655a8ad3130227fc545863522d211845ef8c5d0f0e221c9b285a3113e37ce2c180e69afb008c2c9874114f217f4323866f153631b454586710cea4adc197874114f219bc54d84930c8e1c2480280cf0f224ae2644c7a51641164e0118c8914ca2b4c1428749095a28dc2fe8647157e1b0c4c089ff0f961c241e189b11032293c3c380cf0b262ad46be8d7515be28722c9c66f2bd62a6c53289c3130227fc2ff8a8b1e2e164a625cc4b27ea)) (q (ReplayFast.packedGroup 6 0x25f4526833d077a2fcc3ba87f706aa088c2c385891fa221a29b2c02305aa1a0c323824b1096033c42993450f961c24950959b095a2b7ca9f93271aeb25b45558ab714261de46ba5327aa7e1dc4987c971155a28543c38d74a543526c9a2870925421d04987896d13d626bc5168a5b15562a445228e7f077a2fcc6dc8639067a0d5410e8bf10fee3d5c615530fa64e4e841e187710dc234ac52352a1a9361464a9f92a1261e25b44d78a5b15562a445228ab71dde36e4803877910da1e943d38ae8a61f1dc43c38a47136625c452e8aad15262f8c5f98ffd1fa64c3a16ac24b0046212c429934505aa4a245318a89216645e49f65313951215f459e8abd0ee627ec4df897d14ee53342498b5308c21dd432a87030606534c5835289a9364cd43b88cd685ab0b54011884b019e214c12585af0b4e034c07e87fd0bf61d0470c9379274648ac3b89508a4572ab450a912183d6394a859c7fd0045429e3a08e18a0730d0c81c8ccca0535394024832885ab008c42580cf10a6092c9a287091ee640a44be89bf13f62af45318a4d15662b145448e2d0ee60b5451a874114ed40a6a4d955d266a1dc45238aad1e762a0a7b9c7df1d27298c5268909877a20f619e8fca8fbf18640b0949b0b5e034c78788172622548a3eece09012d0a2e85986188497242401187b304961ff440d828b1d261d040a290510c8e1a243398c7727ea24dc483893512e600d449688df131225fc1e9833b06a60d5486a87851fa6088c7e88f5715f90a2e01189090516092c3ee81450d124fd433986870c8e32bc3d987fd019e1f7c3a094db27ea0fbc0a2809720524a24acc47df8e9215dc3f5832f190654fc98947dd8046429c125c28b019e242401187b31096214c3ee8f7307de092c3a491210c8e1a1c3448683107a4fd4a9f81452bea1f7c9898c828fbf025c3ef807d01ea16ba3efc7df24560acca185313a0de00549168f43255624dc01a892d11be2cac7e98be30f0e3ff4987c2230b122c0a890cf730fba0a2c06780230f66479430c95f52241468600a8019261d092e011884b12123dcc1f788530516033c3a091a10d0e1a249fa824b028a536ca458097245601f4944c17701ea16a40d585e703f148ae1599288a3430a2ca458f73019e008c3d991e50c324486a7190b3a7a216ba7b9c02310a6212c48487091d261d047a886470d121a0c9fa953f18ee051449b893512e600d449688df131225fc2498be307a60cec3c386c31fa61c0c2c4835303fe52fa7a8c7b320a13a4e484802326ca4a1c63b81450d124fd449a892d123e25fc6d3c3d31b4d209641286870aed32be03c9422904b1ecc423922b127e3d42145c023187a008c3d98e93195e20943a0828b214e1a1c34493f5028a4f5c00a832f0fd63dcc2bb82b300f25662853c7b3108e48ac3b08cb509f2429a145c0230f663a4c339828b2241429e28090b29d2732bc011884b10a620dc7494fad98da2a220a2c50102893a4e3d9893f0ebe13e4280861929c64c949fa93d6995f008c61e890900461ecc7498fad1c12211c34386890ce63a3c00c8cae9f5b51ec42192869d271ecc429947b1c121d8415f92870d0e1a2463b8019190658748534caf9e860054641961d17bd20960118c3d12123eb44128749019e008caf7807d195e19cc429857526261af2657c7fd26f23c3c70c8caf266a1b0c6658afb144932be6e48e18904b1d240678023195e212caf78824995f24247d680232b3205e43d98caf127e1d8474786190a020b0419986470d1219cc63b88370fd6320c837961d1d253eb60118fad0f661d841738c3e9f5b008c9b28fad20531ecc778807b195e24fc3b095031c321404859902929413eb6011936507de1ecc778824b00f64a2415987b3106e24fc70c91e50c32538ca5049099212033c7d695bd0e82033c01191a1284701ecacc51a18f6601f4a1391a12b361a0c9ce4fad92121d24a458fad272f4e5c03e4fad804624243d98fad28454c3e987897ea8471d841729256a73329dc82a962aa6b303e49f252b9802a4aac4c38c6d126d40a6344884692134ae40118c3d0f664e649ac807900ee49343b089090e8253bc9eb80f32a864f5c30c80d10c8e1a0c08493ed18b640a42e053eda8462a62484c0230f661d849cc935900ee493495c8c3d121253749f6801b071e352a9f6d3ed27ad53769ac807700461ecc3b09399249a01e495c8c3d29ba53be9fa868929c61862a6ec0f900ee0b0caa180970c32191c34180d102123864a118c5b28db50045295423a992506e5b48a54a7db03cc4de5359a7324ae401193ed2b3230f43d98ef1047e24fc3b0875f2a060b9c9ac53ed80461ecc06787492bde01f47789399257230f449f87610ebe540c17382e526b314049eb9359002a1a2430c50b3908642ca9ebc97f123258745b45399a572008c61e87b30e124e6403c818700ee05e41bf921121ee0fdc20d875f0582354427f850112fe261c01a88df120e24b4b0e86c30ffa2624a36857d08c6116c3c38b3d278f221c9d5ca0119994e660119599284e033c3a495ef00fa4d96a3d8022a6b7106c9dd8019002a261a999d62b14ed010608f8040a62b0eec40c8c82931b393c4c68787167a48da95cc02305164ae2989c19f0c314ae642987b30ce64486423922b196a1d8428090b38c32538c1d7841c9fb303ec9024d558efa) (q (ReplayFast.packedGroup 6 0x25bc40d81470ffa092c9a2870909063cbc32388690e8254fc6df896d145a2a4412d92f70e0616dc59b85bd068a0d1c6ec4f2f8906008c4b7881b028e1ff412593450e12374c3a08dbf12da27ac5168a9125ee096c64087030f2216dc4238b3707ee0d141a3837d1bb304644f84dbf819e2b7c2d787711b7d374ea5c959a9b7f034c9b24483804625bc40d81470ffa092c9a287cb0e122adc4f789b312e22ab45498ac5019e566c256874115be28bc9878a150f0e195432881eb090618e431d85af10da034c574813704b216e4381448383d61e1cafe86a90ac623ec47e888f10da0c7c83d414780461ff412593450f961c246ec84830c8e19cc6df84ad0e82051a696c017003224b20a3c147187a374a2ccc77510d9051ea9f9345156e291c4d98971155a2a0c5178a931e5e08a48b4857d102a58047b190a5167a38f41a0845b1ed234b42cc81469b7f1c240118dd9090619cc32387fd049630f46df4483804625bc24184d109061d047c784ad1bb2008c3fe824b268a1f2c3848f731ba751ec6e98abc9f1f30f40114dd3a8f656c44be89bf13f62a245598a4d153228d48e0845b0afa1dd497b8f69167a03742cc80e51ba53dce61e8f2e8907376401187fd04964d143e587090bfe1d241368f730d2e3e3c61e94db090621143b8897d13f62a24978ca99238211842be877529a6164a7c7d345156e291c4f78971150629c45498c4508c215f4249822b2976534c80e8f8f0b253dce0118c3d1ee54a8655b8aad150629c4549881109261184694869929753dce3848dd9004625bc3fe824b268a3dcc97894c9262651ec6ecc70925421d04011896f1036092c6ec52a1804625bc3fe881b04964d1438493270ce6185c7fa92a1158a291c9ebc3d329894c9e011896f0ffa206c12593450e125434323953f264e4f5c323953f263e1dc44b68a6f15562a445228fd309262f8c1e987030b121de400994beaa1b1c24011896f10361ff412593451ee64a86a8692a1157954363b88a4507a6033ca62c33b1f953dce55b8ac5155a29c454993e70f221e1c42383f7264e19447b9547b8ee24cd481c4f2f958a291ca118bde9b7f4bc482a94c91e5e36fc7d6521396a6124c7e98d590f4a484a9ebc97d14ee293454c94cd200e124c7ac8fd30b121e946555327aa7e4d1455b8ac5136625c45568a711526124c3c38fd317c61c0c2c494c492df008c425885304964d143e58709264e12b43a093d728f61ff44c6896f12da27ac4d78a2d157a2a045558a91266a2ccc97b825b0afa206465480af23da53be3bb8f8c92df008c429874110961c243b8897d137e27ec5448ab31532470451a92f704b61c0c4b784971996260c1a28a0113e2221c32a9168931b4d1455b8ac513de25c45568a83145e2a4ca1187850afa31043c3825b131a1c0c2dc837d23da1004835547b819e214c4258adf0ffa4e8c2d753d7a64e1d04011884b04961c246ecd3d7268a1ff4a3d8a2d1522291419d8dd8a8f71dc45268a99146a0cec57d53d7958a291c1e995aaa64f008c42580cf10a6092c9a28709264e51ec3fe93d729b6537642294c90ee24c4e9898ab2a9b729bc5408a91092615f49ab94a18e0652461b887f6a8f7008ca18c7fd2b35508e66b8ac4a64f008c425870910a6092c9a287fd264e4a844b689eb135e29bc55e8aab152229145a98f5917be36e43d387a5111e18e43bc8bf0a64f1d24136885310964d143e588270e122adc5628a4713de25c45568a7107a61e143c39327152618ec9f3849317e221b43818927119e0c0c8ad87b1226648ca422c771151229dc2308844a7e709841bb53d7956e2a0c53884610ffa560a978d345207255c43b8897d137e27ec5448a77149a1dd497853a381a648ac9b2877127432aac548912114254d965598a992242286a915d22b15254c9e42593450e1255c481c92a18ee225f44fd8a77149a2a649f3849306763d643d28703214f1fdc824c5870b122bb281cd49115793dce55b8ac5148e27bc4d98971155a4b0c3c2916d04c6302a716ca3d1c5a2892797ca8118da2a426baca6714d2432451d42d5804630f416a4b77813a027c3dc841d108d1f7eacb850485ab0b5401187df16ee134633984d10c32067c7974b7780460b543ef87fd16ee19cc12593450e1235d455e8a63151229dc54c857d167a4f9c3c88f729aeb008c3ef86730c32092c0b0887327452dde01187df0ce60b5430c91850c2e3fd42d793d1039e07145bb88468fbf092c9a280230e121f7c9448ab3158a1ff49f690a726251f7e3ef90a704964d143ef87091566008c3fe8a99019e2b1453189fb137e25f453b849316a61c0c3d287a71aea566c5264f7393f626fc4be884707ee40e26bac33d077a3bbc3fb801320911f7e7b984ad0fbe191c01187fd04964d143e5870925423084a9f8d750e124c9a7b9c7df0c8e008c3fe824b254221a6067959a8fbf008c16a87fd049621a43a087df18423dcc8ded1bd14593dce3fe86190e12033c2d780d327a2073c423879112861dc491547df8fbe132c9f948698c2e3fd4acd8f7285ab092c9a280231096214c16a86470d0621a494493ed2a7e25f44df8abd14c62acc5628a890afa47048b487f70b760d241a5849710de1dd4443486980460b5434186470496212c0678853268a4d945628869214e566a434cab31532298c55e89fb137e) (ReplayFast.packedGroup 6 0x2a2401981190226045caa384bd1f5a1154025865115da21e4720870287270414263870925e252ec39d94451daa42cca0f94bf285e3ffc19b91f5079600ac28b83931f2a1dac4f789b3145e2a4c2e294ed110d52fea0f8f93284618d4a9751f5a2c247d476aced514be1e4c52e54bba5e20414a2290b320ab30a47c9905529922784a1154a79f261daca115445898e033c01181052889529604d82d4a8f7535c9928096a8c3005c00a961d2c6151164328869108d4bc60118105019e219468ccd19108d3e5654a8ac125e228c2263c0231f2a2af426386c30ffa4a7a263cf9514c6008c2638791157a1b0c4fd89bf12fa1c2437f87fd1532470624c84972451131e7ca8a63098e04143a280230ffa211c54c83f70686033c58b8a1b0bce2b7c2d68a4d01a6462e1de83549f2b04140568023020a3e548e087bf15e6008c3df8791020a1d1c384930523ca186430b817d02e613e43ae82d700fa462ca8751c1804604147ca84c7108e02b48ff8cb515e53e5657a80ac9c3b12647ca44c7a88a2af436180231c3a131c5448a6313f626fc4be810515961a5c3a3826d0e1217fc3fe8a99238215f459e834307f25184914c34324515186874800b08b63144a8b90d50b25511601184c7020a4c9e3fe932687e71d8417383f2a73307240e9815ca64f4ae4982c96d13d62ae47cf8a5aa5731b0c76e8ee69ee720641e18ee69dbb1dec412d3851825131e08287451c3a18642ef8825038a131a412c0cf1049387608288649c17185c27c861923ca538c6924d8989f2538a692d44505152bce00c80152609209630c85df27a216a20a3ca8915322fa45264105828e008c4128c3d15e6191c34386890d06349408287331d1e584c00c92b89a4b008c61e87330e6a033c6c4810495e7051c5798824995f2c6404a4af3804630f40118f51020920960118c3d0046349433981470e661a0c3238735019e1c2476e8e0b15e61ecc65788251c39382e3418d891c163dca6c4c6730d061ecc6c4876095e720449cc93ed0d962bca7b9cac5146a29dca9e8a989c1719cc341959b1b923c3c40b8fcb22c53626acd8b9a9a4b008c61e81470e661cd406780230e1236243fe8edd108e1e443ec87b31ee6382c42387b90f661eec3c887fd1a4a4c4e30c86bd261f07140cf94a49a4b250c4c68d2526553dce9878f730ddd4c3e30c85af0d7a49660e293d09ee74cac4a1821b2b363c3c2d780d306ae326c5234edd80461ff40a387330e6a1c244298edd1ee638649cc93ed131a349692c930f28c24c5c40c802b0926145c1708d490d96326c98f870315e61e9ca4a8d251ec949669f692592aba47d61a191f4a61f0fe4aae4f738046051c06787330ffa214cacd8147019e1bbc10d87351e1e16bc069835722c53b760a380cf00461bbc3eb88530ffa1ccc39a87610ebe3b7421582e5042a1404acc80972a8656f407980d102124e649f6935728d936260a38735019e008c38487fd1e5e3624705ca63158a28d49788a989b13008c0a38d891ee6382a978c6cb09a13dce34b80cf1e5e1ff41fb87330e6a209c38485ff265645844c68619039e10741788f730d963e3c64d931f15e64d5c3d292a1837e464292cd161265620646a486cb09262da4381825b144147d67b993cd1f1d382e6c480231c16051a801c4f100f93e3e52994951c513dce2e28a2f0fe62c4a705c0cf1e5e1c243fe8733131a0fdc39a939927da382c40c9461262e0b846a4802b0a2e326c36587a70f4a4c7c5798ad50caa2c1a7b4cf43079248b2797c7b310d1382eaae834306ee4df431a94949b7f28f431a8a429b13033c68cc6190b5e073c9e84869996a0b563b0842b0ddd051e0118c3d028e008c16a88691a6a3a3c9b64869828e008c16a8acf1576362458c88690fae34647054d898046051c16a8419083656745678abb127e382a66ac6c318252cce54b8a870afa304c530496f8b1219545764869908e1ecc705484587863e2a2e2ca83152645e452e44d184b60d0c6c4448386861fdc2c3858916422bb432a8d5884ff3354423424b8b0e16242e2414784964d14011870912de1ff413f8483028e1344a6d41478046120c4b7814709a21d220a3c8690046120c34b82d5028e2e8413f87fd0e1217fc3a08845131a1dc44be8a8925e229da4c6d09913ad21a601182d5090625bc0a38ba104fe1ff412593450f96209c3848ab713de25c45418a93158a15f43c28b3d10d2134453848698afa124c9f384610e060c0c3d894d30f0e47d2241c02305aa051c5d0827f0ffa092c9a2870909061d04434898d0c8e54fc6df896d135e28b45408a911666529c97b857d18b61e947e08b37023228044494dbf8c8e1dc4a9f925912fa26fc5448ab3146a47042be8c5b22d24bdc3ba8b3d02322c1a4c6c86909061d04256827f0e12008c4b78147069a0b5412593450f9630f44c6896d13d626bc5168a8115562ccc55e92f70c6a1e9440c91ed05c253ba4c6c0230e121ff41c8877124b225f44df89fb15122acc51a91c10afa4bdc3ba8c81167a1e4442383f721d2400a434c4830e8212b413f870900461ff412587cb187a2632241c27f0e12008c3fe824b268a536c384824b00461ff413f92a1268a30f4a6e427f828e25bc16a8023090619cc30c91852b12185c0bf81790e9207d435e87d90a36211c8ce807d075e08fc13f44838046))))) (q (q (q (ReplayFast.packedGroup 6 0x13e416a807d0136025c64680f302ee2f9409480d085ab1f1c16a54dd88c229e2893d4dd224d53fe17482eb06d1449e13f912715321fe455e8567159609fc3848ad30f324f9c53b87430ace4ae6a998ad2a24f09fc89387f9257153be24994db980e284a95cc56724b32ae455f87992a31492e27c8616a24f159c95c4d2d802a34b26d0d34d1769159e13f87f90ace299439f957e8acf159c13f873f1c31159e13f87f90ace492c3fd873f0e621cf46d08a551eff2ee452c4da180ae30c461b8da1151e3dfc5064da1881e26645018d7586862c5a61bc0fd070a17a4893456784fe1cc42b38a5b0e621cfca84456784fe1cf42b387fb186e35d44aa89d314aa294c9bb899714a228e423087870b363cb431e93069aeb1b0c39e8d750e7e38b41e1885b0e12118492c8f0f1b423f8c2f7854f0d6d496651389b1147d30de13f86c30e7a1fec39f870924b229545108a5104b630da92cc27f0e7e49642b3873d0ff61c2499594db1332289aa6dc6c310b6124ca868b530f22536c4cc8c071405536e1c285ef29b60fcc0f986ba9b431b0c39f8ccb292a368450554db89261b0c4909223144924861b1821b164d010e10980428acf09fc39e892129ba536c361873f0ace53fca77550d8afa50022b3c56716d153fe1e183ff16f601b453d54db94aa294c52894db14b153be515941d151d53763fd827e924309fc3988920a9b7194c63654c58bc2033c2d354bb88c24dca92ccf9b04fe1cfc398873d0e121feca5d9252a49718642f0924b24b216aaa5fc40f14a552ee2d893452abe52ec5a98a231a1629c2a5dd4450f4652be2499223145d529e54d87a3152552969a28b52a8c34804527544594e21e8c53c526da6ce2afa859ca830f462a2a7cdc7f904fd2ce69368ab2898f1dc455542958f262ce213fc27f020a0a5456484c71f361cec53a8ac30f261c248598b3999362a5a14ac4c7019e09fc0118b390f7a1efcace91e50c32185c0be817309f2259c14a807c89a7479457a86190c2e13e42694f9b84fe3a52263c4c71f362cb401152f1a3ca4bc27cdc27f157604145648b391f353ede0728b309673008c30b84f90c322bd48f2827f09a7538ca3d959c852b08ec377427f84fe008c596829485932fcc523429584fe008c0828b3916ce0a54067881b0c32185c2698fb71072208c0d183e9001e1bbc19c923509e208f413382c9063653fa5bac5af16ea208aa20c99914613ede30c80cf27aa341e41186ef05da0fb2269c02304fe18640b0810516722d9c14a90b3019e1cec68384d29ec32a4c58b8a148b8b297c5288a5d216e2952269c33707f20cdc6389390852b04143a38b390e8a09fc0118f610ffa0a549f193450b8a209492a917926590a56a578d250b4e16bc610809b09a6034c7ca882306c20d748a58fb70529507e6938a16a72f1e4c54a4f9594b229548908a069ec3041459c874504fe008ca57861902c23e543fe8c4327c63c3c7b052db933e276c6668a7a8b8b4d142e251f5948a1da4524515790461864837c2ed034601f259cc27f020a2ce43a380cf0dde086c7c0870920aa2fccaa0505594be288419391f49f9b3d0c5f9922c967309fc59c80cf28821bbc121882307da068c30c4b3980462ce4596827e9ec33d841d04f95ab9e169a596c83510350bce217843105e606bc5964f1ba60257b2705c6c314892ce613f8b39004609fc7058f0f0ffa390478d8f6187f2390652d8a5322ae295259ccb390c2d09fe082827f1c824e040828e4104fe008c96d87090ffa3e543b595909c83131c39d827f019e041401187fd066e39049e04ed58a92151422880989c83341c5719390866f297c5288a5516aa297213fc0231c821efc3c8827f098e0cdc57a80cf0e121ff476a83930dde0b9411d8b0125e13b5600c922d002a005c9558f61120e237c1a1825b09a22c4c367840b081a1c14a7c837a9c83131c72080cf2949390601184c715ea033c3af82d509f214046dfd47b0c310e4e90e8616866f008c13f84c7019e51048f28105066e185c30c84f9243a01f40bb9545012e08dc15e9526866f033c04f87bd05a909fe13f83930f22131c08287091c821d2c2568dbf21664e0436a94a7066e2064015851705c23b547ca83cd204a1dac44388e50b8a1b342334dbf8726041413f8dbf0726151430b4e4184fe131c08280230e7639043fe90549c830e4c082827f1c8236fe3e2809b1b7d3906263873b04fe041401187fd20aa02746dfc0cf051509fe2638e410e760e4c01187bf0f7a1e443848dbf12fa26fc4fd8a63190628d40d68ff90ffa20d44208a9904fe0d0c12d8b131f9a1c142058499112536fe9cb84c71c821cec1c980230f7e1ef43c880cf020a1c243fe906f0dde10ac5808dbf047a4bc26dfcdc92aba2b8c6df506fa45a006400b92ab002a41bc46f8f61120e00d40108fff0f063fe43c0834313ea3f3444353978046131c06783930f7e3904377842b0eca13e4a0f8245272d507e7a695cf0c3147d685d8a209c83131c06781050e960ab4384826d072642cc72080cf00461ef43df81050e960ab485984a9134a47d4377823725e302540be8618a3eb341ca3042ada8820ab21c9c4c7020a0e4ca2291f50e764e028fac10507262b2c53b9445158a42cc5aa8a989f5b1b34367886b13e23d942dd4e4194ee2a642498acb1566157c4fd89bf12fa) (ReplayFast.packedGroup 6 0x2a649e68ac497af2a244ae89db14fe29ec51e8a8307860cf43bb8779166e3ffc1aa85891eb52ec688c8bb117ae2a2288cca532aba4ddc5038be114712ec65d88ab31486514488c8a1097632ec4adc8e639cc629325d8ca1b1e762812405cbb117aa1fec40587f9249636866d0956114b2489452a4cdb8dce114c66d8eb914a629545038b6b14715586a6893b299b74e1c52f480b8ff2202c9258bb104fe336cae695c704fe2ec44058cdb2b9a492cab095b0ab9b3e0437455b18ff2578266dc7f91762202c925827f27f25744ac995b10ff2492c566827f17625744ac98a790e2a336aac9d5610dce1ba4a16c47922ad202e3fd880aa56b2a6c5638acd13c229e2405c27f1762492c3fc95cd10ae50b440592b4aac317c430b8cfd2ac14ad656692b516b24d269a48717146d50b6787942d0ff2492cac993fc928b12244a24d799af2003aaf0ca9b2bbf29942528a1cabbb208c0d183ecabab091437455d19516573c53255c79516571c566538787fe4e1aae7ca1d2b72293aae6c81b1761571e55f8a9b156a56367988a78a81b1fbc6e88576a49730545d8506f915a05aa6c0cd8114f52ec63fd8bb09f4f3e9c38e871514613e9e539871714453d4e4cc8a2a985716246154dcf9a621b9a5d8c27f20de2ec45318a89153215f46e787f915a63d4ca978af09ea72a6442d95091d0629dc6638a1a9b9f2ec46e787f92a25373e837885b17622934544827f1b9d3aa6ad88fa69b9f298c1de8f53143638646c3c5ef2b992ec68378d870ff2373c5d8945714c9333e12d8ccf19012ec613f8bb120de361c3fc8dcf2ba22d64ac58343081e3aa26e7c7f904fe216ca848e83281a527c1ff83c3085e373c4164e838bde0e144094d8b95163a0c50e4d87ab9e1fe48378bb12baa5774ac68d87224e29226c3cd8707fe3ae44ba89b713e61aca6c3c27f2b8e3a0c92585c32b16287437386e9046e090403e922f0c3207cca128d8b25fe361aaeac7f92baa57764aa89d3132e29942cb8a38abab573c3fc95d1aba254445789428aba32b3492089571581573e83795cf17613e9e37386e9284a3e9aae7c27f2a125722ac6c96113be268c51f958d153557361c38812ab931b9ca128616ab8f25744ed899f1516563451e506fa0de1fe4adfcad3269e2ed2adcc3bd1ea556d637386e9284a091411e922eab631b9c3749425048208dc91755aba84a1b9a741ce8316d553be1218994a4b31ba43739425237b547c2158764a0df1fe4abb87f920de18640b08f0d156a0f0c210506f94a63b7653f8a7b177e2a2a731c6351b9138b6aae8dc89a3f06ac0e481f897af0fe453f8f7114152ec63fd8bd715122ec413f87f915a6347c54c8abd10b654247318a7697af1fec5d88e2d1dba2a442be906f17ae2ec48de885124b146f613f881314b646f41a18d7f070e53ba76ecbd71dba3b9aad2c6170c320fc497f85eb00a2360c35a84de9dbb1b0c5eb8edcaac30fc426a844f0a8212aa716cbd71ab531e6244854f09a92f5e3fd8bb117ae38b452d93772ac20e141c38a391e1e31e4510556194aa281c6638a512a1317aca054e2d97ae38b41fc83432ac20e1ca845561952253be58b8a12a0df17ac2f794ef14dd38b65eb8e2d07f2268c4ef89610ff241bc54d4e2daac238b2a05c85b0aea1ada837d06f0d660e0c51f4e2d8ff6294c6ba8a8114a60e141c38e2c97af2ec442d827f102617545eb937710b6204c2f58a510baa29542f7940aa0df3ddc5134bd7976209fc42d88130bde17542f586971aea41bc5eb8a13091629ba837cbb104fe216c40985d50bde35d442d88130bde56948378618ab4b1b0c42d88130bde175478787f92b4a45e451f55a587862cfc5ee8a1d1316271cac6c40f0d6535d650583f91aea29ea5d8c7f91762296455a8ab30786050c30c4bb18ff62ec2837c10306ca0d9c9d2906eaae30bb403e4bb1aae22ec4ac694c897632ec45b4959997722952ac6c6352aff2ee45454e6388c21c3c9f38e631fc5040e06681a102052c763fa8b1d06c955de52a8f7f9efe2992ab8cabd0d864a7aab6cbb914c9558636191789d530f0c754555f8e3a28b2798c4931c8d0b56a208a5e84ff0b54aca827e901752644058bb515e23cc266dcf0f19b62a1455c86c319962a52a0cca791e2e2c52692cd251036215c66dccdb157e4cdc6504cdba8322a6c53c8a8b156a124c66d54198f323ae452a93e714a1349660a8a5f15721b0c60a88249a433ae451b4567957e4cdc6fc42d584fe1fe413f87fb05aa09fc69287390e6e159c384958b2a7a50643cc955f204e28846908a50aabf28e4893ceb9149d349613f87fb04fe34943a18e1904fe34943a191bd0ace0b5413f8d250e861dec52f8a31138a29227cdc3f92b8d34967cd85671a4a2b2c55e8a7715a62a644c8c493132134962b3912704fe349492c877b2a853496a878d251fea3e12aa1cda11599550600a892caa7b5584566552f95961e64569551995721e6455f5505813a54120a3c14714350b5616a80cf182e09fa656c045013232b2a8bd519157d5446a4c8793158d543e2f085a6aa1b08f437742d59f360b529f5c01727d50b5613f91270e721c2416a957505aa09fc89387390ace50a4a4c9577290b1dacac88a5c9017521454942d584fe449c2b387fb04fe1ce439b8057019e202c40495b525261bbc11e922f09fe)) (q (ReplayFast.packedGroup 6 0x159e6fc8d210d961b0c405864700e234943fc8b4117ae159caca95cd08d62b1a5ebc80b0c8e2f5cb098f0d2a252d064058a4f147a2d046188e0b148e565492c95cf19b5349640586470ff230545eb8d251e1a583a690cd211bf3202c32387f9176a2992690c7f91016191c690962a9a4b37e455a4d219a4a01c44058e2d21921fe4b068e730c8e3484aca95cd28822ed49a44d219a4a01c44058e2d21921fe4b068e731bea191c2b396111a423c6ca888c749a4b01c44058e2d21921fe4b068e731a4a0e0c40586932b2a090c5e0826b052e452c1b14d25901638b486487f91ce6191cb0895df1a4a1c5475c8a78abbf573c75c95deac232ed4566560d8c8e3aa2739c7f91ce6202aa98cc47142552a65908b04963b1fdc6358b1ca193202c3fc8c151ce53aa65da8a4e9ce7191c73991792c212d065a08a429c5b58644054bd795162f3440540719b1601c45eb86730c8e54c25ebcd8b17ae1b2c5618a61150e2a5c2be89f712f201c432394a90d0e1a2469a87bf05e2535ca81924d12ce02d41fc8f5922da16ec13089f097af2f5c6c5c0710c8e38b433a86710ce643246c5922d0d861b2c532834d2c6a2f2c7544d8b8c8e19cc338834d0d861b2c6c58ea9282a409cb1d87390dce50949bf8ca115813aa6b06963b0e623aa4a5a882eac7752ac417560d957e2b1c3988ea89b171b0c32386730cea2ed42f58a9b157e1cdc6c5958b0b86363402886b117c943260388e2d0ce619c433a8647219229549168a6514a658545e5963487130e2440950918bd64242864c0711c5a19cc323960d219258aab1cc5c310252f2e42d873d0aea2f2ab05c32f2c1558de3cc8a16ac6b328452f56318dd210ac3b0562f8f063882b12c4932c41585e6238a1ca70f005400c96169c5b01c43238e2d270e297c3fc8ca114c94e1e0388e2d2c32191c1a687f918624e1cae796252c572ed454d5625976a588e6368a78ab9f17c402887430a8e1a540ea81cb1b054e1e1a695cf1d724e1ab10c0150032005c49b56198c8e1fe4b065617802e261a72ccc9906aa088c72c561598da2942716c0711c5a191c3fc8c152c1f2ed45694e2d902a0d3471686470ff2583c79d9613976a2ad2b08c81529922da2b07c6472c1b2ed4545560b8e7e1f9ab03d2030df616fa038c80b04fe0d3403896070d862aec37488231a9e455a038c80b2c0e2b3c40586cb15861b0c5308a87137627dc4bc8071159247b436786cd0f060ef419e8bdf0c7a43ea038c80b15762984038827f10d23d545684dcd8bda15d46e6486990a61ecc42387e50ebe21a42ba9424ac0f202c5ebca8717ae2982b01c3fd18e1580616f8c98abff15d42f69360abf3039431b859cabef38f43bf886d1d7a57d6072859c80e3202c530834d00e13eb63f88faca46f009c91b48858f5622128cac7832329334638c8cd0aa170144a8553b3904e4eca992c17d264944ce0539132abe71cbc67955ef8d2e180a9f3c70f27cd4f8638b93e0a51715fc94540c986820322a88c7cb2a214c2e1bc8119022e4c2a879c71121e535563bf8d5496fb14d45be52379c9e48da8c1ce4f23054b6e4ae92da89a31c6c268517d815245f2257c03d095d32b601f8caca64b2bd499253738daa4dca7b7c2431edd431601490c4abd70064a295133804a44ca91fc25b247d579e38691fc86db1c741b6425f8d9e097aae8c7112bed24ce03d8932a5ef1b2c97b4c4d8c423132064c58301911f763df87dc98ef31dc58c54e7867a539aa68c39129a14bce33c92f2a43f027c90f518f838a463a8a6c44d2299571e4368bf115d2097c5814f218a2e119a776c3fd1dd92ec65f9821b1dde0cf438983bd06aa039406e89a313be2584ad88bb10dd22a425d8c71321aa088c3be8eff17e21e6c7908b029663029c054843680e301c4405827f150e2ac454b8a4b067a0ef45d88fa316621b0c6b88abaab73195486bc1e30d45097e3ce825f0e012cc63a683bd067a17fc5988d719ae21ba2598cac9077a0cf45438a9713ee26ec4bc8abb21ae2cc2ad8c79d00221c02598c3bd067a15f41aa8d2b0456088c598877d17e223c45819561892e398a88cc79b15d1398e22485bb0ca213b25d8c80b1cc62a1a5a0cf0d149901c613f87cb1762446461e8b4112aa274c5298a5914aa4ddc51c8a650ca616ec8b48edd00e20cfc1a08b7b081227c2038c9d312aa1d3440a95b114b601c43744edd880e1ebc4184b419762446461e87cb04fe3b745a08a431eaa2ad25a0cb41147e4af65dc8a4e96831d3440a85ff067a2fcc5a08eeb04364af437495611dd60ef419e83ff176a2bc46658b812c12268c5be556193fe3c5cad88abea57b3d5436192bca9532b4499c8bb4a2332ec488c8a5914aa29749aa8c3d14c94ff6365870d1c7a435459e8bf1111e4b763d38263271144665d8911907fe255ca545119987a4ff2731cac30d96292c5ebd0c9152d2ec688c8bd70e9a2ec409685ff2ac2398c55989691356279c5478a4328a20f0c66586cd17be47b45f983550c7a0b7c06e8f4b10cd398e731874d0f9609fc19e8f3b12fa27ec54c857d17e63ba410d92dd2b6338f4b015561951225744ed8a7f147a0f0c19e8bdf1ffe0d4c1aa863905be21d45f888b31142230ca9280e9249702e487a4bd797622f5c88cce2d14c52f5e0968bd722322a3c556945127994466731833d1e76) (ReplayFast.packedGroup 6 0x251c04b8099012a3c6a017c7f9005d472e3ee80172776544a3edc181233a0d7427c80d11c0e187a124d5e904920bb48e5402f92e620042b3802f2b6620042b3853b12e600bc11a82390fb500be40085670a762e84a2d802f06c60da41c28103076e0ecc15c82bf0846489404e80950f8e03cc981402fa33a13e491293e90302187c017937ea8b720042b3945b049257a417694770761516e4008567047e4a1c017869526fe370c27c919ca44b1404ac749738ff225ca657c689195d445682b8aaea14708f426149739002159c29d90a3222a1cc45e095d512e6466e8ce807d02f24d8a4b9c6e712e6147423991bb128d25ce373851d08e646ec5dc8972a28715c426c5115a14620042b3853b174250a45dc840522294506365871516a5428e40085670a76428c39890471d1e1ba411e914106fe4674a2c84231b8632ba8a0c4f908e646ec4b98bb9128d428e29d88010ace38b46fc837f07ee3b0c88a90a328b62a1288ad3b31569428e2be90a30ca630e46239636a1472b3450e927f146d3b0e1c28baa9bf313e4ac74baba33a467c1b2824501f201f25b5c6ef019e1ba229dc7f90a7628fc5b594c917be2a625b5c53b153620042b3840516d6255c5494b6b904605146fc926296171c548a0453b975620042b3853b16163b0c5b55057a2862aca819c57d06763d643fb835511261b3436790329d871e443cc8ec30f462abc556893f0dd23a3c3af87611d760b940bf8e73260630cc6e181d520ad2c2e3fc8b0a97d3466c3d84b0ba14620042b38bab0a762c2c5f4911517722b3439880b0a22b20042b38bab0a762c2c3c890a30afa54bc569934f0e624f7c6e29047127e3a3c3748ae50ec2320c23f89a11866573c840cc4714352fa63e5879d0f361e64a978a4f0c6a27fc4e189812b722ba43c187811f4621b2585c791182a56d45f48acd161652625f4d5b50f225444585d1150ebe1d84a1282b905822c2a29dc53b177a2dae3fc8ab490634204162453b8ff22dac29d90a317d220c461c94f4906312b460a88311f4e157c61c87d5064e28da5f4d0a3244a2fa2a7ad0c715a548965d588010ace30e453c91158e6e4326373905b88f2499229dc7f90a752f662008321086914ee29d8b6b9872293a29dd0a316d614ec3fc871517d220c660a8acd269a4904418453b8ff2428c29d911517b114ee5d5853b21452dae8518b6b0ff2416a6bec55f1af9416e61c905a97d3431c5f4505b93fe260424993370e0a31b4a7a8d6296d72eac8518b6b0ff214ee61c87390afa29e42f890c915a6305429d4d7d97de1f525f4cad3269e32125b5c7f917b22fa45b5863303d6038c13686d5266e35f409e4bd99872287229dc53b08a6167c06992248a77014482d84df0a762f642bd5337892e5702912c38700a2573c2f8861925fe056a6bec04f1afa119a8a2cb0311c23c828a1c76b155a1f7457a94411d75444e20089f0a19301cc22987390dcd428e53f87f92afd2eae86495df1756273c4c98951147e28f45218a451492293c79a86532af52eae86495df17562afc99b95191055079e0f386a2975743245d595df214648926fcc4f92c4e37e2851ca8f22262a548a181e92145450e5478a9b0cae196454a870b0f321df44d189df12c22fbc3ea869d0efe38842038434a2272a546508a9a9bf346ec4c44baba192577c5d58ab517cf10149d94baba28648942be95df1bf2405c5d58b7117ce194c3cc91692a7e45125f3c57d202e26044ff8a3717ce194432a91130f3a2ba43be877f0f9a3af4ac6d5db10d9444e193870b0faa1a748aa4be7a2d21b0c2be90170efa16ec3bf849717e21fdc8368be6975748942be9143202e577c5d5958d0ca61e648b48c6d2a7e25648a24baba44a15f48a190172192577c6fc88012b26583c329879922d254fc8a28bab22262522851c63707a2428ab07d1151439450e91295df1bf24324557934d22d227cc4ba8acd102a4d5492091d31d46144c28c9142ab271d0cae79592a44b4324aef8a7b14fe2a2c9128a84ac1b0cec202930aabbf37e4adac849103556566f08a4caaf745a48a255419906510620d9512a1ef5104a898d2d0fbb1f740c090f6aa2705fc4dc935aa88310649dd841b003255029adc09b0d1232bc95ec5012af51f763df82bf0fba14043b351d988324d6a8b5c49708c945162be85bb093245ac76e914523b1432660a8df98ff237e451f92bd148537e66fc8abd0d8643226fccdf90ff2510486394cf92d226ac4f38596a94b20aca36c7911c1137e63fc8df89f6f3edc1a954419516431c55a53ef94f62a048598a670e1e5292864ca9915123e0619d8cca9e373aec5dc92aa9ce7140416080949bf329ecabf8a7e96670464a7c480b901619cc5998a3914ca37e432396349bf3202c3398e730ce21cc46fc95b5299d39ce4058a530ce2191c5ea8a5514c63b9cb0a8df98e7a3ae2599cb331bf2202c3238bb51ce53ae642d85eb0aea204c03191a69ce7202c339958b1c5b1ce45ac4df9901619cc323962b101619cc3238df90d864fba6fcd17917aa202c33a8671270e4b2c6ae885b0f6e582ca364b33901619ccb064b2984862f0418445678ace01c45258b330d861b2c55d8ac3165234967c095cd019e1bba690c4a514310c2614f829b061209aa599c5671665336e08c81170efe571a5ebc1eb03d2039a5a0c527246d))) (q (q (ReplayFast.packedGroup 6 0x24840c080d1020e4b4a490c09b013e35bc04b8265046e4ef20f7c127244a0c6439b81ef256a19c43e0cb19178e2234237809883df2f5433a817f03dd1ac633a92bc8633489409383190e6e2f54245c48b13921ba2245c6e9090f26843e043198e6e48942f580511b0e0e1c18c809b17ca1ac458c812b27150c66952826b046e36148a5829e824f4894400812710150c465e7955f14dd0a76150831a83932a44537941d1459049e4a3922516da216c2458127090e07243db831306320ec48ce85731a96191c49941c9a44a251c42d848b053a121c0938b6d03920c2c18887e70e123a3c6478573233a4844a49821b12424d149cf9513164e4fba647c947244a2db4093848709160a7442d8d39039124865458a79157e527c1c28920839348943f0919d0ae6072432390cf1267493c5da8dfe8fc30ecc1d88179030257a4a1a4487853a251c9128b6d0916121c3c894f5177a369a243c4870c8e0a744a3922516da122ca7a8bb51b4d121e093829d128e48945b6848b090e0fdc18894f51b4e1d849f7939f0f0e1dc43c29609170225c44d99307148d121e6478127013e12a414e8947244a122c58c81c90fc215cc2438933013e576c18d8267003e141430b4c8f824e251c91281c90ae6216c30c8179179301f419687e6926738244d280968393216c6a54127928e489442d8c8f1792049c3ec8d4a824f48944a3829d024e323c5e481c90ae615b4ae08423002a006400b92b706fe10144ab893a8393216c0e484231265072642d8933039242e2499cc110fd5049e91281270f9357042114127a44a251c5b6848b053a323c5e48709024e1e443e494f51b4e24cc3da951327de52ec9cf4127a44a251c245829d191e2f2438481271822362a6d3cabf149e369c51b4d8ba44a362c2a7856d1a5a4aacb10938708c23f8a6c5d22510b61faa6a5d60f0bde1ada093c947244a2db46478b19179205fc09392250bde07c41b54c8f8c8e19c433a8d8a97930a744a392250916216c5e48c3308452f265e48c11991e0cca5e4c7e70f221f246e88933ac0a31d469647c9813a4af43e4429d928e489442d873f1b0e015449986470ce219d4ab3832f17920e0c409829d0d560c5c3f64bc9928e489442d873f1b0e24cc32386710cea559c02a961116da216c5e44933a44a251c42d873f1b0e0154499832f18220e0c14e829f04ca08fc58c95c89823251c499809b244a216cb0889471266489442d873f1b0e01545b68bc9865e1cfcb05809b013e0c4c60883b90762454414c4933a44a251c42d873f1b0e122c499838318662c646a5823f046a56a44968987126e44e44904933a44a251c42d873f1b0e24cc95a856d2c1d24ceae092248b87170c52741ef9632049e09381d903de4212245d225128e216c39895b30ce219d4a0a9615091656acb09961902f2040c499807d0ae62f245ed561987660ee48ce830717b556ae33a873110b60e2435595ab221e0c2c3f65615a82a4894ad986750ce2191c4a3873110b63a0c6c595ab2c27443c69d55ab96da56ac0bc86e92b022722ad5d5ab0c3950564a392252b6619d4338885b0e62361c02a8b29256a5054b08d10f2c1550564a392252b66216c3988d8700aa2ca433a8671256a0cbc5ed941502f2216cb0583130771323e1718c8eac1f1af4ae98618ab6756cc4a355db96320aec15895c9ab52025a89cd19d07c215cc89c448ba55658849c3848b22e156ce39895c8a82b0cbc398807d2c1609046088298a56b4aac95b91e722e1362e9c392ab18da58824a3d2251002251c405cd8b10153efe1838760928f251c3238bb528293cfe7df8a16928f48945ea8c33128e02b458c945f250e577c00b8d9705da56ca4a3d22517aa30cc4a3957d2569251eaed8df91632089c1bf91e5128e26e40bc95811e7d251e49a897f11be00d44838597128d577e8f293e8abb732d421155cf805a10c2ae0c17f2ad14af695e817f163226e404a52bd8136027495e55b59f7a29caac9c971136627bc583557f92da26bc4f58b069ea73d4c52c52d3a5a60edaabdc7ef0fca0c34199551394de511463a8a22a9eb2a2455e8a7708c24d4219ac819066a508aa3bc9010ac5516e50a87711425516626e84db0a3e15ea9d9c7692b214d4e0d4882296531ce41c18b28a44b1fec0174dc39046148493141078352041a653c6e7104611cc931424f85da093a490c6c30e1e24824b9cabf2a3230e229dd1cb26b64aaa017c7f9005e2a6c29d8bff152514ee0178a9b0a7620042b38ba1153225cc5488a8f1346277c4b087850f0e10144168bb50f5e57c24b9c02f153620042b3853b080a4ecc398893f208e105c74795d50dd24aac4b98dc3131125ce239945906fd1f6e6538376805f1fe43ed8c15005e25cc9128b3996722aaa912d225177237fa912cbb915a53c6e58c95a9127534461a3886e8fb700bc4b980ad1002159c5d0853a823b4e7c55f402f9002159c29d802f082e1fe408e441785823a3c3b087b5002e05fc1db96272339092608c8c5a823b14ec01789731002159c7478d11082e060478d8249023a48943ed8b1aa44b467c27c91ba9a2320042b3853b005e3a3c1c19427082e3c6c6e19353233e13e46884f1b927e00526e1c181023a3c6c1b08dc3250d3c6e0c080d11c0e2c6208ec0ef023a034220bc8010ace00bc7478f1b0a0200bc7c284169e37) (ReplayFast.packedGroup 6 0x414373954b0b5617ec30b8177033e4edc97f8bc70595429e0e487f913c24f2c0828c890c2e093c373936c93c307243fc881b10961ff453a8ac91586278454b5049866208fc14f4d93a68a25f44fd8a9914ee2b145268abd0f4a3d64249833b214e353267dca9314e24f9c55b43ab953229dc5629097193507263fe87f919f604146c98c890c2e0eac7fa94e91a6214e40e48eadabaa2d645e741c98ff207241d58c890c2e3fd4698852319f630f4082861902c23ab2822d42914993ab678783af1d5a28ec51c8a3f148e1c64a65875319353ab678794c31f8a274c528871914aa294452e8f5909261b2c59b90490e050ebe5268a6307f250a21d5c7f919f630f4acd810503921b9c2d780d31d263c3ca4d88171d5907263fc8cfb020a322430b81c9049f3fd4a1b9509267907263fc8cfb020a1b9c3fc8cfb187a566c64486171b2618640bf959702f22c64822824f07ee0eac1d78da709e213ec03e81c906624f0a84bc70d0e3229ba0e4d345039256143b89096a08b1ee46d3424f8ff230f464486170c3205fcacb8179163204146d384f10a7213ec03e82b5282a0ec4127934099f71ff46c98c890c2e1fe467d8865208a4d2ca9a940308394d2e644904504fe33ec37380aca08b33ec3fc8d931912185c30c8b1902f205fcacb9407002e13c403e93d71fea033ca844cfb8ff2322430c861719f609fc82286e70a3a4f54994c07d10460bb437450459fea4ee267dcc891b26186430b8b1902fe411499495970762498c27892ab2c42005c67d4d938ffa364c3fc8105187a322430b809f1a62026c30c959b05161eec04f841902f2576c1d883f5103e4fba6c9c7fd0ff2364c6448617013e34c49eb4d93813e322430b8d31013618642d785a70516034c0d080cd0832576c8d181010ba210646c994ac9e3b078c5f74eada8260d5478e4c89a69630f43fc8c8926da1fe49a581051d5932269a587f9020a3224756c83f106e4d2c33986871d5932269a587f9020a20dc41f87e7187a1a0c3238c89065e52c2644c311131a4d140e494af268a25f454c8a77158a2af424987191ab22d4c7e98c89172d52be3b88a93295e29c2a42c01705764eec1d8534ba9761fe434186732a2654a4a7a8453019e4bb40b093cb26962d647d382d5290a551a9a5c33726964e441fc9394aa2752eca9494f5019e3b4423a847d25da46ec0bc807d280e542611d86e8a9eb1fe4a9486830ce64f5eacd934b27ae4e42a5dd52901594ee6acd93b9066e24249c854ad98aa4e42a4fc72914dd1c863908abaa9272b2c38f8abca90f185c04f809b1a620a2aa1acb670159397e72f8abca85331c45314ffd98563ff295acd0d256947168e285a6a82b0cc43f45413957a4f24a91540b8e461c9451153ef865a15dc3f453e987f2281a9eec1eb14253ae675c8acaa75332bc5f2539383d6281a9add09328b14ae6343868900314ad66158bf0a49f2bb49014b6596ca1f7457a8f42a423005400c803e995f07dc0d285aa96cb02749ad49358fba32bc49a8f4303022d928a8c0150032008289ccbf1044630aa629c6c328390cae1fc922c81274e3c20e809318a50c6e159832b063542e607885ac9e7f298c1fc94129d73285c557895b14bd37fe34386892bd537e67fa87629baf0e0c76f4da7802e4f726c5ca1314b612945484b658d0e2d926a5ce2914bd20c60bf841b1061323664681f6991f1da46964bcf86661fa2418c09b10612d6e54a93850b75272640c877b279120c641883b8928f2914499ca9123e6284a490c15100a51ad635a8a84903f01e46eb480b856a0eda3f0cd6100f91f2604f809d2b2e185a3cac33b14891ad63ca8a828d632c6430b9437008a00fc67e84d886331fe418c448b90b61cfc6c343198ff602ca147d5bb07620ee417593928167489440080b31015049e79f8a1a8167489409385eb01661cf41478eb90ce2502a147d225024e17ac059873d10b6204c2ba95090ce2469c18c873d051e1fba18cc38902a24242059d2250166122c35883190f921f8435a9429023a52643bd8c7514611f8642b8b5a8f9302cc3588319024e1cdc3e4431986324892358c48b01661ac43f083e3233a4ae46f684f92376589c0a293e88d6302cc09387370d621f2637486e7047a091423c919a8d6b55f456946b19bf20dfa245c0b3244a049c2f587430706204c716885709160c64056448b8166489409385eb1c5a1d0c1c1881310ae02b4912837f09f2517c9bf41ef8b2e2922059c0b307ee48940f7948728960c6665a87c883df489409380b307ee07bc18c944b090f2a6c52791f314390c660598cb5244a1f2405941ef8bd601441c393990846027c35a41078032005c00a92ac8167041c18c9225024e07bc9d892c50d623cfc20291f301650c6618c809b013e041c093922509161ad495c93ad176a191c05682bf07622c648f28097090e383470446b58bd61d0c0288d87070e469c35a8be489172f549124319a44a049c18c81ef020e122c05646b1880a5202245d225024e0c640f781070d6257ac33884ff16324ea4912867123c90c660838127244a2f5418c8269015a1ac4af586711632122c6b982c1090e0862245c6712bbd0c66912874300a2361c1c392a52b4a52b413541ef8bd6215c40f83e724c615bc8384107820e48945ea81270e6e122a083c319024e1cdc0f7809b0252)) (q (ReplayFast.packedGroup 6 0x21944da82cb108e47fc20e4937859609fc0e4881b0c32479430b893709f22d9641a94e293c307244da824b13c21e443de91cb28822d9400c8015067600d43fe96211d7626349558b5f200e4cdc6688651199927860e482cb20a126d63fc82cb03921f7413f87bf013624dc4328cb5108d2696125898d137e2acc54c95471c32194422982ad199a115c55e4937851652e423e91570dd120fe15095588a231fd41d042cb8ff20724343867305961ecc2888d350d061a2408289a514ea2a5c24984a9126e20fa4d2ca750e3a1c3c5198abb065e3a043f4493788a629d408284b70a9e3efc3f4483f934a26d2288c7f90d060b2c343810513c2114c28886890c8e33ec6448937002a588400b92ab131a20fa644d097131f1c6438d8b59144524de49b8719131d24de0e486830d121fe433982cb187a2784229851119f632249fa893701ee16ac2fd8cc52655263e33987f90d06072434482cb187a2784229851119f61ecc0828c8927ea025c07b85ab0bf633149bc86470926356425b81090a9e03443f48615131d33ee0a281c899131a2434386830c8e1f748e58d51257258849558907107f237c127451193c2114c0e486870ce60b2c3fc8105187a1f2c34186890c8e164441f81451912144475d922d002a588400b92ab1e863da448388df006a1c642498d59067a0d5405b8d0d23422fcc25b8fd31d0a0b7c34f8f4b1a7d14463a685ff05e214444ac89d714d229b451d8a51077a0cf47768d0d26662fcc1aa863905be3d5c4458875119622cc168816b29cd14463d985ff0e32263417885111d0a33ec4b089a314aa28fc7ff8bf305be3bbc4368ae90aa6124425b4cfb8e32124c25b854f1b921fa440b869f19570c7421b4511931a25a45478a59148658a4a318bf30a223b2c16f8f4e991325f44fd8a77049e2a6241fc6730d121a1c34186470fba4ae441f49e183921a1c33982cb0ff230f434184a90d12191c4d2959b107e12a44d289e12c4226d69fa89b493c304143739097131a12a44d28e9327ea26d475d922d002a4aac7a18d2d1f9a3ffc74288df006a2f8c3c39138936b025c8e285ae907f1f748e58ebb002a58849558f4319060cec48388df006a1c6424983d306a62f8c3f8870305be07fc7fe42cb8ff21a0c3398687095207241658a751a6a2ac454b8ac90fba1efc24987150abe12dc22985af0b4e2694a6a85fb09f203c407d94f3012d0b2e33986830ff20b2cacd8453039254a464489e10e32191c4c6883f15ca32ac66285fb27f626d40678b58998b03f49f28995274a090c2404cab9ea60b549bc8b51049d32263fc86830ce61a2434381c90fba472c95c8ebb002a588495580210e320cde249855f05af3694acd42cb85ae54a4341867303920cdc4f0864708a60b2a16bc7f90d0619cc16b921a93c325645398a7713ae21ce7cf8a5085af07243418687095226943449529066e463427c88730b5e03c407d807d1de2540c16b48738f7e0eae91689091e850cde33986890d0e1a0c32387dd23964ae475d80152c424aac7a18c83120e237c01a80210e32124c6ac833b1a06157c63f80b7033218e480285bb1fa61e6c35387f103c6364a165c719131a3c3ca61824f151e2a5452a8a3f211a157c77783f9077a5542127c719092635647e98be3096e401406181190fe214ac65541c98ffa0722125c7130e3229ca0e4cc89039218640b08b670ff2092c5618acf0ed62b244f0887314c1092e64481c90c2e2d9c125827f049e562419b8853059615cc2b68d312b7a346403e87912baa4d141d58cc50ee233ea662ca6f198a2a4219bd3c1066e429c4b889ef1f3e2b02853d3c1066e1dac7f5ca951853129450b424f849632240e486170c32093c42982cb0ada34c468c87bb261e1aec2f18fea849f07245b3824b0d2e16442ff93c1049e178c61490a7253530a619b93c113de2b04523878318521e04aab50a7866e4f0438c8c29235e1ddc3bc898d2aad093e2d5954b0b4d092e64481c916ce27849e0929d191207244f0824f2b12092c4b889ef15262b0450a87191b77124c0898c0720be36ec3f887f50b121e6c3818b171d5b100c5764d938f06571a125cc8903922d9c4f0824f2b124f0434b85910bfe364c166940f0e322634125876b10322a5450b877723dd092e1eb86cb263e1dac3bb8a95142e2fc42498c0704961c0a6c9cc8903922d9c4f0824f2b124f0430c817902fe060430b86970b2217fcad4933d00fa16bc28384f101a6503c38c898d1b261dac40c8a95142e1de48d58f4e9b270eeca4292ac93c318640bf861710a60b2c2b9856d0a0a565c20c955a8597214c30c93610d7a178cae9424f8392093c165897113de2a4c5388ac1148e0f4c19d835501a63d642d585e31ec22854668811320ba1e6c82f924e8597093c94d8c890392186430b817f049e2d9c0bc81810d2e16442ff82cb059a4e445ef83d30ed60cec3bb8b312a4225d48fc42cbab520fd403e84f1290a3c6c0108b551311093e3fc8c8903922d9c30b8a77158a2a649e086cb0e3204141278b530dce364a0e4c7fd0ff207244f093cb020a429c1658c890ff2185cacd94871fea34c4a7485391d590b2e3fc81c9214e27849e581051912185c30c936d0dce552c28e8d3129d216ac04e85390bf64d2c0fb8eb700fa1fa419882caa6971fe40e489e1214e322430c936d2796) (q (ReplayFast.packedGroup 6 0x13e441e8c212b7a54b47d285af00fa034c48489370516025411c82b70dde0864128939d0f22362c97e86b0926f05fc4b3490981361f740c1483d883a22323a3caab14b6284c54885b7866e400220ec5b72a521a0c1ca8173107a3084ade952d0b5e535428084f919fa1d1c03e92930d121a1c1ca81730ff21074a29809705664dba41ec5b72a521a243438909190648b47a18f6910791bae39d86ea92130e543df85b70b5e535427c85010d121a1ca8d80f51399072678781c91f2a419c9b245b78d121a1c3418647072a1f748e592b9002a4aac75d890711be0e543ee81730b4e16bc2f380d322e2311c70b8e530b1211142db849903c22bb2358ca611a422a5a2adcf95121207221cac39502e64024a1a439582e60e5423d893708ee57b405643958d620e544d480ad02e624dc56f86b11f4a16bc0698b750ab524de6258173126e11ec0564c4b82e624dc23d86b12a960e543fc86190b56185ca4392050b9a13342658d312bba027403b818300360e3498e826b27c6120c95293b305a926a613f86e6926f0e54446c1730fbf312c7f646b18ff224dc5d093cb072a26a449b817308f62c6430b86190b5e05fc358807b07be31dc44687de8d6305fc3e184f12a1a56a478d809700421ac436587930e7627d4b024c7788323fba4d4c9a9015930a6aed913e93532e8449bc39502e624dc23d89a8911b027c0b9847b111a1b9c11d82b5267526d612091029353186458c817915dd24de1ca80ad02e62c6416bc2d724c924ce6668793266d0e56a5d83950d0624cc0b98f4d0bce11ec2d780d3126d259e75d92ab224245c249bd22b26ca1dac5578a952242285a499c17308f62dd21cad4bb02e611ec2d780d31e9a179c3418ec70c3a1384a948933072a291c5628a5d067a0f247e5439592ce24dc3658394926f2b2c52483c914bd0e5678787930eb61dac54c8a1b14c60e5458b4933a97605cc23d85af1e9a179c763861d126e54a4499496798aa4c8a49bc6890d0e05cc95c801505ae1412499c17308f616bc7a685e71d8e1064439ccf9076520368ce94848ab74e849158f950ab649523a3c44f1c09156e3b48c2889a7145428786a089532b143628abc890735fc499441d8e8e014c26c42d780f211dc57742cb81e2093e2f385a88393290c51f9121140905ce0e481730f66093c16587f909a505f637487e9060e10aa0b9c7f9049e1074165827f03920b5c24191e50c2e186427c817302fa01f4a84896689071fe41278abb05ae29d43fe8a9709061e449f3448383920b2c4d242d783922bd40e482d70ffa12a44d482cb083a09fc0e487f9049e56743df8dc51b7d107612781c90ff21f74187caf5055b5104ace424f859607243fc861915ea479430b84f9049e1ecc08289a520a21074a3d9630849f0724165824f23ca186418782ad090609fc2ad848303920b2c30b84f923ca2bd430c880d0f7e51ea406c1c915ea0b2c8f28b67002a5512241c1c90596185c27c944d06fd0ab618781c90596093c8f28619055a09fc241855b872605f4a84809489070b2c156827f03920c3c1278af516ce120c3df8c83245a3f147a14483849e0b2c30b82ad0c324f442d585e3213a2d9c0e48af509f2479434b85910bfe120c125898d28f6005400b922d1e8600843c18e6d1961120ea3d8c82855b0b2c0e4830f23ca2bd430c92870fba31dc0bf91cb0572588448388df0ec21ff412587912556124c8028d630e0a4cdc6688b2128fe14a46d282ac861f07241278af50596185c27c857923ca186416b809b28820e4c0be9313012a0adcaaa42d7859610740e48af50fba2bcc16b424f859607243fc824f0f66041418789a5090624fc3738dc50dd21d849ec861928f610aa241c24f061e0b2c20ed4b905150c3e0e482cb1ea10b5e16581c9250e1f7457a8af72a81093e3fe841d0ff2093c7d38f6f15ad093e20e87f903920b2c16b827f136a24dc1878cfb035a209c4c6824f12b221cc539433782264184904424f8e9a17fc19b8cc50daa26342418a9512ea2abc52f9347049e3ffc25b86990ab220641e5917689072634241855b1ca22d442af9001096e124c248888f08162d648b0455b86861e0c4c6896913562a3ca31824f0a52156c3358913123624444368877232a0f340c7840b0741120e52c8cdd14a90cde4c68337152a26dc4ba8aaf14be4d1c55c8b970d860d0c241825b04c21fdc919908f1856203219bcef3066e49d267dc27f2556588400a80171d76006424980210abe092c25b84530dce2bca187c7f903920b2c20e82d704fe0c3c1258cc52a8d0c3eae68dd285af10744da82cb03924a1c03d83df044e0c3c20d824b15ea472c00c80210ffa0724165928707be01ec113841b15ea588475d855f0ff24aac24982d6998b114cacd4ba78abe552458586c325fa1df437f82f517e212444474b8f974e1b9a4f0cc2b0fed26963af91e51b12186249bcaf5039110763fe82cb13c224dc0e4824b0e9a17fc4c6841d12b229cc53b8a6d147629448008783077a2fcc7ff833d115a230c30c952502c243d220ec2cb13c2072420e8cc50f2209fc4d291e50c2e186427c817302fa01f404a9509260a4f9c5c749a58596278449b81c9083a092c3c88a4d12fa2a64531833d200e0fe44d24cc5859626d44f08937039210743de827f245a320c7a18fc515e510764f089370ff2) (ReplayFast.packedGroup 6 0xd448386c30dc61e143c38223256a1fda0d5c68902e601dc08081c508da08fc0fc8c3d03921a0c0d5817300ee0404a4589cc847f49240fb41c982e60714236847b08a61a2434386830c8e01dc080874d187a17fc3ee91cb135243dc49a8ebb19064aac46f8035120e1b0c19d83d306aa32643c287871fa23d5c1118bf111e22c0c6159560838b07143448687075601dc0b98101291608fc4e641ab87de072406981ab0c2a547a11fc101038a1a2403b85af29aa03d428081f7a7ea025a0e2c6890d0e191c3fc817300ee041408087dd239626a495c8ebb2422011426c84db0a9e179c5fb917083071c3414c82510e0104060fb81c50ff205cc03b81050c2e18646108101056a552c2d584cd2a9634c404e817308ee11ec03b87f903060e3c1b289c12291060e698809f013a060c0bb93b7046a10920c1c07d030608fc198801b23710ad63fc81f702e6071430b81011a6201dc2b594e908ee0414a1b933d233a08e4a0a9256820307dc0b98c21038a18643fc8077020a30f42d78fa501a60ad43dd87b9126e040215ac1f70b5e034c0b98fa518421fe403b8105187a0ad4080c6e702010ad60e281f702e656f4a968c210c2e1fe403b8105057615ac3e484f10a82026426c807d233a08e415a805306620bba15dc61902fe16bc06981731f4a308415d841912cd0aee30c817f0b5e034c0b98fa52a5a308430b807712ce30a415d919d00a615c475284d88577576c614832f292e2c248ce426580a2453a0fbc2bb02e6071413287fd0c3205840fb847b072a01da15dc17304ca07dcaa5920483ef05cc132846d08f6071403b8c3d03ee53a43dd87b90c3e2c640bf8da683ef07140b9826508f6114c3fc8077187a041430b86191a6215040bf81790ad61ff497f81f71d8e0aec1fb83af14962a5c8f98a18875f4d144a394810e1a1dc43718a4724560d447b042bba67a50dc15a807702e60ec417582ba83ef179c0fb84dd01a601449a8936d248e4dcc1404395987a0eba0fbc1f70bce0e521fac5e720b1099644681c582e601dc0e286870d12005413287bb1da211dc97691bb27f605dc1c5c07d065a386a165c051053109960e2952d038a0b2c3438689002a01dc0b987330f76007400d82650b5e535428286f100f615c4947824685970714a968687038a1a2400a82650d0605cc0e282cb00ee30f42d780d30201099600e8077187a06048dd84190766207c28241c58d121a1c03b8c3d02e6099423d8ddf04ca0714343868902e611dc2368097101a552c3fc92ed184245242128365046a0e3a132c07702e633640e285af02e62b7c3418077187a4e8a080c1011b150716344868700ee30f40b981c508f6377c0e292ed02c205cc236809700ee11ec61e868304ca0e2c1d7cf0f075e526c988848287174bb476380770f7605cc3448687187a52140bc83f5065a0aee70d85aa84cb0714976817308da025c76885e727f605cc2f380770f761a243438683187a1fe420c948502f20aec1fa909f051e033c19682650fd20e2c2648be4838b1a243438077187a05cc0e292b91906005c49d804524221dc4696873309b215c4282861d15de06842d74395aa160e2c0ac42818f2a504a0e2c68302e6169c57785af0bce034c8b381a125a6156a080d3650ee248aa03bc0770ce605cc30c85df020203342d54101872a01dc339861709f205cc8048b670c32479457a85df29f607145b286ba80ef05cc20e847700ee0e5408085b680ef1fe40b9841d08f6040403b847708da0e5457a95ed0e8e20f43c889092882025414082b7047208649a08251133a53da484c41d00ee1d1c0b9847b072a11dcaf68af52bd520f620e807702021d1c1ca817308da11dcaf68af508f657ac04a8ef105011d1e1ca817308da2bd404d951c820301dc0b9841d08ee0e5434186870d12312c07b80150f7e492470380d10c2a05dc713807c80ef10740b98101072a01dc23b85b7a64a186214dc051234d040620e817308f60e5434380770d1200543ee81010d060a6c75c84830ef63cfa14dc173249201da080c3950d0e01dc34480150fba1a0c323801b083a05cc3fc92491e1e11ec2298823019e0eec080829b099a0cde1aa80d30b550a6e5248a4323ae2812080c38d10460eec126830922c633148884077872a2bd43fc8173083a312c23b846d072a2bdc67c9441012a0a0403b833702021ff414d4337872a05cc20e846d19f2025457b944118961fe43fe883c853711dc14082cd04fe06b423d8ad71de21e443a3825100760cdc2db829b099a16aa2dbc03b1e1e4df477394c304b6289c4e58a030b6e28c214dc23305351d1e7878c9f12122ae44b689eb135e1d1a14dc38d05350a061408618907b09fc23d8ad708ee114c2f38fd926b601f40288ef10f2220f40699204907b3c3c67d883d148933ee78786c328561b8c1aa8f0507924efa67ccaf702e6107423d846d29f60e5257bc173083a312c23b846d072a206c30c8b6515ed3316695848326f208a42528a0295ef312c30c841d02e611dc9ea8af68907120c5224af780fa2bdc0c14c4b872a10740b9847b08da54a434486872a3a37fa5bacb99157926a657a944100290cde7878acb12fa27ec5598abd14c62a6450d8a4d066e1df47e449099532286c6d18a4c907b296c55e83c92a451ac61c68296883b10741ca81730ff22bd48f286170c32))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x32641aa8eef227602dc77f88670f361bfa2ccd37712aa29542dd85bd022e04644f886cf068a332a1c5ca7b150a2b645298349933e276c4ae83f9068638a41bc8261022e04644f890050b761e6c2c39228838b2dc42be86cb071504063fc81c50d0601dc0808349187a4fb21a4c68300ee040432385ff0e8e16641ca8c5b2a7e0d245568a5d1e1a2b121a4c49709322dc401e857d05e21b2c3fb80c106924a7c31a80731032134c31a91692b72223c1ea8bf0869329645599317069247b431e935e8b3325744ed899f14fe2a0c9c18a53151207e61e18d0d0ef21ddc5f881f90fee16ec1a58349102107e645687f50b1230ac1549558820301dc0e28c3d0202041434181f91526532454c8bdf147e1f2493c41f980ee071461e8101095a04143e5864703f21f24965857d05e22dc47dc8c5b202e54fc2cc8499101a2ab455b942322d21e143c38f5c901b1dc4555933523da01cc40c95b909a60f54abf459985e22b145598abd22d21dcc24c81190b322ba23e4c6890d0e3584aea880d233507e603b8647038a1f2c61e87c90afa040425682f116e23ee462d90172a7e207c0fc863500e61a8435184d30a4e158c0d88af883f3071461e80770c8e1f2c3e48b711f7215f480b953f103e316c08084ad05e22b1452686cb22d2126424b8837022e046459081f8906f125c24c8341067e27c458195b903c623ec31991b2903f15f45568a431566125c59b915f0ef21ddc1a0833f15f91f264ae89db133e29fc5419383147a2a241e987790eee343443a888b17e2228446a87c90fee16ec1a0833f1023125c58147c98fea1624615835306aa087407481eb22b5132638c8a6c820301dc0e28c3d0d060bc4323810112c2268c5478a6929922a6440c86a307aa078c8c14101899201dc0e28c3d0d061f2c323857d102204047dc94cd0c6a01cc3508c4109a6350c3bc8b40899301dc341864709911d1e61e81c489932a1c4ae89db14f62a0c9c18a670e32484a1cacfb927d90a7694484a9253d07163fc829d0d06071403b8647072a13244b089df134629ec5478a93152a4e5c3898c9d05764b1c2dbca690e26250c121873b1af2208a15dd1690abe3ac458584910575156e2c185811d663c8c43788eb0ab6126c2ab86a12a9218cc443455b8abe3ac4aa48bf089930e540e2807705e2191c264870915b21c4c125871b1462090c4ba89f30afa16f47dc8c470232045c50b89f1070201440fe8308899307141ca86d5069a01dc178864709922a0c4d989ef155a15f42de8fb917c645a424c855a89930e5436a8683038a0d3403b82f10c8e132454289f3136e2abc9c286cb167a16f47dc8be322d2156e24b84cd988e046408b8ae9113a238c073859f09a6119a264c6cb0992191ca9f84cc8a0b125c2be901716e21fdc1a58349160627c444d88e10222039c790859e899b3ee42be85bd16e20e2a264c0770c8e1e4c80284838932125c4ed895d160a08fc4ed895d084b16243fa8ead26150e56341902b00ee191c56b953f268a4cbc2be8b711f72316c80b839515822ab455b9169167a107671e83af892e336a1cac0770d0607149a2839515721dc45658ba10757209452f439595ae01dc323932f18b63ee45b8857d2a7e4d141c5cb3d092e52a2197cb3d29510aee78e86a6856b351c52c42a38d8a304a0e2c1c5053b2b0c564876b2a522b3a110c497093215f483c82611eb223844f88f211ded07160e28ac114920cec14e41f9844227c457482a303f10a7634186cb00ee4e143fb4221893245a47ac811713e22ba4108822103f33af443690eb0d41071638980770d06191ca9f81c5147a291c4a88d23147e4cdc8029389093247320e2c0770c8e1a0ca9f82f1038a2a0c4b889b3155a2a4c7dc8c5b03f21fcc37d83771eb2045c7d6428b8d4256e4b1741f98d062a4c03b8f811505071634181c50ed654a454c41c583f2191c62d8fb916e254fc0e241f980ee191ca9f868312ba267c53f8a7b0ed61e4c5828c9d09322a2499b81f9047f2c842de41f98fea07e41e88fd106a907e63b6876f10462fc41dd8013185507de18e829c83932b5c08ad53f268a0bc408a8a85136e25d45579385152a2b045248ab91f4638f459e877517e23d644474115a3c254fc0e48a8312e226cc5568a93156e3e8c2be8fb918b61dfc24c8e3d092e2fc4ac9811520da2c0a0e4d53f265a1da44b68a911f72316c0e2ce1d160905ce53d8a85216e299a080ca7f14da31b4547407782e601dc08086730357214c8c24101820206ac03b87b3134a071457a817303f230848b88dd5002e47943fc80450ffa4aac61e8c83120e00d446f8ebb020a07240f581f7245a46847ff8f710c72477c43683fb1ec907e60808af5038a06ac03b87b3134a3d0c61e8c830c3205840fb922d06564e520fbc10103563d4403b41c582e6071403b81ab0c3204048f287b30fba026c9e8948b0b560e2c0bb81f6838b04043ee809b051606ae34486870d06191c3fc817300ee041408087b3187a06ac0e292b91bba3aec6418017242238140e4917101fa179c65781568393005c9088c5d03d61a9c2a784d9234e205c6558e1a838b04040d587f902e601dc082948b0f6620dc5e480ff2b7a16ac26287e4835706ac0b981c508da11ec22987f900ee30f434486870d06191c69a8f43002a3aec6418017255634b419d870d11be) (ReplayFast.packedGroup 6 0x409434c81c50b791f2606481010fba01dc1788a7f15124e0c9658d69020a0cbc38c871b14ce28946b0861902f21bc6374824100f90cbe4ed895d212a28f419787f7068a0d1c24185c593e216ce2df850586e21c0a241c65521f10cbea608b592929032608081c901910a5632a86c30afa16e408b87030b662bb20e4c7bb020a24da064c5b10202032413f81c905920a5452f8ac10d9601dc41242c98136027c3df8dc52a0649346df429580ee16c424180c90ace072414a86d5020209fc178832f0a0a171410d82c9048656422e2c09f0202203c37845058afa405c5b887130d961e4c5aa926f193a2cf499b90250d3216f48b48504865f01dc2d884830afa159c80b8b710e261b5417889d30b8a297425686cb0f262cf499b8699065e16f214ac10104fe296414a95cd0dd23a2452142958b6201dc2b38aaf0e2629644f38969155a1f2464e41c9890603242be82f1104e17fc56b8b71202e0ce40e489f314be0d0c6a28689047e16ea0e4c0c915ae072481289d307f247420e4c5ff05e201dc24180c915ae072441383390e9a15f480b8b71052a19543288877112623e4344893482a701dc3af8cfd07e2140427c84ab001e269426a85f7029a054c1b246898ca20fe491480090d1124d65b8857d0b62296c3618e3d1c82260c495c345140227c42d9c45b1cc50a5617880770b62120c2be901716e20a522cccb7112562ba219cc57d202e2dc44f38a5915561f2436185bb00662cf495042958b7647042cc41c980ee16c4064934507564d1403b85b1090615f4064856715ae405c1788b3d052a27bc5568a5d156e38f479881c9067219541d7cae916e20fe449a4339869a27bc2be901716e20bc48b483ae839315f42d88ad7268a2cf480b8b7105e2259c0e44295890615f40648ad7268a17fc59e901716e20bc43c99025163e0a5432a887711f216cc9e942958f26409464e8b0516e208fa064c7dd01922b245618ed9052a1c5438b8a75128e28ca14ac7dd158616c419c8ac3128e0a5453a4339a7c228ca08ac3e31851032608a80c902db092c389871b128e28c2064c1150832040419c831323461e4424187dd072215f417885ff16e2405c4d49337139a27cc5578ac11492195432886cb2712326c7d188890dfe29cc45985b9128e05b406489ed146127362be901716e210648d187dd05e240945778aad148e19543288fa3148e27346bd83cf1dfd2bbe81293370afa405c5b886d505e21b2c64d8b3d15de1a6632a887715d2239c7908c510d32552475e4aef99361b2c99b8a432a9a1fdc4a3833f068228ac006907d12021db42b04adf8eda35f24d4c4830afa2dc408a841902020ce418991a30f221f7417885bd0b7654fc4d48a471eb235eca7c49a9847e4e2219cc419013e2c6461483e707ca576c99e92350dde025c10995bb046e0ce208ac48315ae04524b3c57d13de2ab45608ab7148e1954afb8ae8822b15f480b8b710fba4d14178810100ee2c6461483bb07c60f9c1f28619246a0584598809703fa045459e89670caa27344d48ab914920cec7d193fc939b40cc52349a985e232742dc89f1019247d24b3d033148504562d88114890704044b3827f09061eec49bc84b1a7624da241c07712ce040413f8a7f090619444d489cd00ee294cae686e91d1228f24e6c077150a2a1c56c8a53133e276c4ae8a830f26270699b92288b671e4c64e93370b6630043fb82a9273526a603b8a8715b2259c529810104fe29fc241865113b60bc44cf8655112621f44ae85b1013e2a0499787bf1aea0fe44cc84a524523e3c0258439185a12ac53380510ebe269667e92e092cf01dc54381010fba10649c1893715b24cbc03b87dd1506106449b8a850f262d54533870100ee52544a3c73b2191120e2418077150e16c41788c3d0715120e03b8a870202106449b8ad9150a1f745418793200a106449b8483150908fe24b8499084a08fa49bc7bb1096211a49ac57d1c7a24ae874888c8d13194432a857d16e2405c874960911122ba444788b302d61a241a18e29073a12944848bf0873b0efc21782cf0739242644488a100d218cc2ce8ee501ce07fc5f9488dac122fbc43683bf085d1a2652f8a5b1c7a3fc2343c3bf10d91a0e227861682031fe434486870202005c95c80151d761a0c95580770c8e34d44468c832c3a107603b9387002e0054022890711be00d42be803f0b3a01cc62d8c6d1f723d5c8b486a12b72114c7e084d32c4212642a784d90e120414010841d1c86119c12f8e8c911b040469a86870d12005c95c8015111a30f4010488da5721a243438015002e1c4c03b9387120e237c34192ab0c8e316c08b8fb90932125c08c8aed160a24ec01a9229245a206c411926310764c0220ec4990e2615f4361841c899b15f462e8bdf0b3a343403988191eae1a84073850f07aa39521d7cfb9092e15f43898b3d18b60ebc266483d8afa1fdc3678fb91666316a080c0770d0654a432381010fba159c14585ff103d20de437892a903f1d3440893ed0f960bc440f8395007a126424b8b712a7e48a240fca59132e274c531955d072a126424980732b721a8443b84d328ed204653d8a8914a60f0c1fc834315aa3e1c1cf83a11c52081c7a382f285170bc41c58395007a4fb424c849716e254fc9148b7114b2297c531955d22d20a2a3e4c03d23811d1e1a183f9077a)) (q (ReplayFast.packedGroup 6 0xd0c1fc89c1094a38a49148db521d2166400489088577126439041f980ee2a0c3898aad0bfe07e46bd93370576098c20087da857715f424189ef136625c4574889311e621ac50082bb130620f436a874683f32ab403b8a830afa120c4f789b312e21f2c3ce8ae903f22e8469142bb8afa27bc4d98971268a2adc3fb89831c7a24aa0fcc57d067657dc6658747107905ce3e58077020205cc13f808b12c2268c53d8a8f14aa4e5c1ca83430e2628fc4a18b370b0235ec64e8b050ed23c8c1288a9111d6090c0fc831d16161f542ab849a8117022c38985b7057608863c990250afa1b2c59e9337160a2d545b8822085771b2c341408b8f9625744ed899f14fe294c56c87931382022c328834882e71f2c03b80c9020205cc4b089df134629ec54793970e261b2c4fa8a27193a2c1412882630ede1d3c29182bb147e0f8c9668243226a0d8c0698381141a07ac09b810f15d2491475e859c85771f2c9cb8713151e01dc53d876f1af61b2c4fa8a271346277c4b080c902020cec77487691dfe0aec548474f98664aaa15dc07714f6268c4ef8961035a100c5fe92ab18060c7408781bf141a0aec534873b05962c6411b84fa82e72e840b94221993a098c11f87690d3105ce3898101126605cc57c85b716e21b5406482210a461d3c8128b55193a4cdc5828263101d1d3e49981730f96348c19d874f199508865b8857d1866005c00a80191e86241c19d8b550f261b2c64e9337160a2cf4131822095f3290c57bc6cb1f0105ce3e5807715b24f840b98947144924ce03b87cb15ae35b403b85b7172203240808af70a4624cc3c990250ed21e545228b55193a4cdc582840104432c841104933ac121da43ca893295ef30cc6474adf843609da49bc88f1606045c88047218ca23ee22ccc34307f215f46da8ca90b311a0e547917914b116de01e80390066268a1d7c16b11621da4895431b88364eec8a842c988c2167a08ac11515922ae43918a72822b0ebc3908a7481931fe408a80c91a650a5e1a181c987863c4a0c1c95d13b62a245298a8307860d0c56a87770ef23db41d0411580ee04540c180c90ffa4fb20c1c7fd020204540e4829701921efc03b827f05922b5c53d8a8f152a295454883f906860ddc34189370b6e09445898a270d860c6c18590b1134a29a42af8e4708c212fc62286fd008e086c0c149a587e233f44d291a509a90c6e3df875f063613e46484937a3ca025a341c09b013e535a2dbc09f0d0612aa2adc3f914b10a5e3fe8296875f1c7ca4f4297822a03240808a8f14aa09fc14b43958d962ec214bca93152a1c4c03b8a7b160a094464e86cb272e250c1a18d7b0fee49545d88a3f048607e418e8b0b0b6d07e64b089a31e4623ac4ef829705320e040238055141a12b479995d90ab5045606481010fba04540fc81050ffa2a4c54c8771126e2a420fcc11501921f743fe9298822b1ff4080811503f203240e4828b0fba0bc44b089df13462a4c51f8a950d964e5c389833b0dfe250c77487691522251c534855f05761db4248954920d63c9c56f428b8ffa2a3a0fcc077019207163fe8a7a819301dc2d880c9038a2ac42b38a87159e1f749e5810501624db20e2c077019204042ff81c504fe0ebc0fc828b0f760e5405888458afa29641a183f9166e211455643958afa16c417889fb12fa26fc5598a6306860fe42528d4506f2120c8748261022e27c41ca8651111e222448488b317e226a67b5839c851717fc03b8101019207140fc83af04fe0a2c4d480b1155d26a60588b7113ce207e7cf8a588e8f194438986cd0d9e21ac08b935700661bdc34c428b8b622b2c53183430e262acc4df897d13f60bc44cc83f9051638648bd837921d209845ac85b90e8e2932263cac50d964a7a0fcc5b112ba276c4cf8a7f1512294c1fc83c32302204436581f8875f07142d8807701920bc441385ff098e0ebc3e5829d0e9a207c4d4896792ce1c3452d8aab139b0f0c1fc918092cf15f44b38635139a513a577c3430dad2736039845b08c6118431a8c410afa405c32a865116e22da43c389d31f1a21dc44980db11f20a56500829515fd26a64fd897d137e2acc5318abd0ca219543868be913810ebe26381c500ee032417883af260a16c4361877b0755259e52c87c999aa2aaa1d7c57d15ae405c56589fb1566298c55e86c309062cf41d744c7838a16c403b80c90bfe29fc5448a531502131c94483f90786460440f44c780ee03246b541c5819204043ee87c9038a04142638937813e373c30b44c78f961f741788077268a131c38c870d157a27ac555896d135e4cd4406c4cd1996194432a8347068a2ba4435881923da11641ea8f8c898f1f749a287cb0afa16c41788077263e2cf426389ef155a560ca118ac5156e118423195b90f0e21dcac9890103d25222263c57d0fba4d1459e82f100ee24dc40691ed098e18d43b8865510320f543bb957e926f15f459e931f16e21f2c17889fb15662af4241887715d2223c48088830eea3af2441cabd0ee627ec5b8857d0b3611842b186a903d2220a0e2c0c90fba1f2405681c50e261c6c5188acb28ba1c245ef8b59149120963898aae838b032403b87dd0f92040420c80ad0daa0bc443288470f220c4c1d883bb222a0714a51480f8d3208fa0e2d3370afa1b2c64d8b3d0dfe0714565945d103107162be901716e2) (ReplayFast.packedGroup 6 0x15f486a8fa31c7a0aec2418b0681b71ccc2bb40738ff21ff403940c986764352039c0db00ee01cc2b3408b9f6e166a039c08b15ea022c039807702a6036c9f68077020209fc2ff874d044203240588683108a1ecc55740c995660a54531407380ee054c06d808b0e9a032441385ff00e509ae3ce84e880e74fb4110826b044201cc14ac57d16e216dc15d848306860fe46a2960921d20de4131826115d2045c45789a91e3d09ae555870d052901ce52c8955132e274c531955d245a296c0d68c5108c61e1c15d90c700e61004574886d22d21dec4b3422194fe2a2440889cd14a501ce2be8a5912aa265c4e98a632aba296c2ce881f00e5054e0458af502a6036c52a808b0202088413f8d250dd23a2451f422182a62a44080808b01b62a3c06492ab00ee30f454a827f14aa0d0c0d68a7b1346277c4b083f91a8a45848f284ab044229a44d28b2d0ebd088638f8e4708c2124437e924529a62e9a0a9c08b0202036c03b827f02a61ba492c942d0dcd054e0458c3d02a62b5c03b80db044216dc3c8874d104e17fc5b8829504d615f424182a484d715f424189d314b60aec99b8c9f053a2bb41a38ccc844301dc3c8895d13b6267c5298a810d861bfc24c89c082a717fc413807701b6022c0808c3d0ebe09fc28084ab019208840d692f103fa09acb188ad70b6e0a543a68153054b0a941fc9608854b0aec5b8829d1c52270413186fd0d123ee20a9cc3d15ae1d7c28084ab04fe01dc52f8a5b1e6229440a989a51e0a415214ec3f908022ba444988f312690a5652c855b06720d0c697428386860de408b887103f222cc0b5839c84d713844ae89db14fe294c1fc83431c523e3c1bc8263022e0e2c4f886510b6a4b6c366844908a61b9c54089a508ae299a110c32b245a4e1c00a80171d760d0c2be802111be00d4483871321d212946a283790576120c1318117138224242cc40db81160324187808b0192036c57a853a81b7022c08080db1082088427f94750ecd088606d841b07ee01dc11080c90116476464180150032005c75d857d2c3a107446f8035120e09ac32a8651063616743898c5121d246dc3e2879d17be2ba440687210e8d09ae20d8c8300ee4764039845307ee43a42be859d002a005c00c8907006a237c08290c70e421b9c87b40db81162bd411081011632022c95e807701924e1c6418019002e3aec46f80352c3a241c20e90510f221ecc01095eb0daa1c4c6bd9337188231443c1826b21d2036c668914484d71c4c99b85170ca219546be87c508021a62110c1010116206c94388392509084e109826a83f3221c5f8886f126e045c830416d960621bc5f888b1054a0f140b583a48117022c0b68ab1152e2b3c5618077150e18d4628876b08a64db456481050dcd022e03b816d0bfe022c266810504424fb414a828327da060c14e8295016207e20c1ca5307f2060a14aca8914c64f3c562422180ee05b404584cd020a032441385ff044225844ef89a314f62a3ca648a9915261b2c4c1881923da0eec1ea8777110e01ac5f888a912360a5495585230f720cbc447866d0802098c62e811b06f90cbe0f18bfd12a61aa214ac17f08360eca110c07702da022c266810504420a5419780b102022ab457c874f16320d223a7c0c91d762f04418432f82022b14197874f0e361c6451a87c114ed2036874857d09060aec574889d10191d3e2be8ab309060aec4fd85b716e2040496e874f15d120365b8857d1996260c1a2833b13e24c323a7c6e708a6166c75e82cd26790cbe0648c83106205fc20d83b9042a1ba214ad34500ee17fc5b885b7065e0a5438c870d156e2aac4f59335103220348f683d50e9d0a565b8857d167a2ce431a848300e6167440789ef156e2f7c71e878708c248dc14a881fa1d21c8214ac07308b618d43c3857d1c7a27bc2ce848308023d94ac9889311e6036c14a480f8c6a2cdc96e87711032260c8f6834513d60f54772432f8b6e2dc42be810113f62acc5628abd0576120c38692dd15d2223c19788fb158a27ec4418ebd0c32185c16687db82f2400a197c0c9020230cc6414221820a01dc0808221065e1c6c38c8a2514ce1f04064810100ee30cc9c3432f80ee4e0c03b8a8315124b741978a7e899b2a144f989b712ea2abc54a8ac11596517436584cd1996194432a8347068a50bc8f683d51e3e1d3e3bb888704c610043d385c48e4315f471e878708b621d444388a114020de458b811701cd088603b92ca811701dc0b687cb0e26088496c93ed1b36022c2638b7113de3e7a110c16d24d201dc0b687cb10ca1c846cd85b716e208844f78aad28462b14ac182bb2b72114c3a783f721d246dc3e2879d1126564c22c93aa8f8b4cdc28b93c68e9f2b1403b94230192040458c88470f8a3b54377823d2905088611090568e431f2c05647079f3e2972341c96913ce207c5594349978213ea0b9c2e5058905b60b68ac300ee159c0b98348872b090c1c0836286932e84525417380ee2a5c57b8a8682db05cc0b68c3d158105b60b9816d187a2a520b6c17302da1b2c03b8c3d075507e69e78a5882db05cc0fc834902da0e522e2c70706ee125c500416d987a05b456b4395a5ba30f42be848316e21b2c4f993cd068e0d142e24349987a2aba0fcc077187a2a120b9c07702e62a0c4b889b313de2ab4549857d0e26120c15d81f914ba))) (q (q (ReplayFast.packedGroup 6 0x1a0e8448a4e8ce733c452145c5a482300c52445b78bd242e22d9c77d16211666246849115d5079e31381e68acf343c5538ab30c422a2229dd0c11fc91416836833f0f1613ee36987f689d3075426244cd95163c5c2cf44c78ef62a8a262c69100861a5220ec04300450d261e283490b390f162bf857d15190e4e00f823517822f1400b812b094231a21c5c6210673192419c43499a1e188455340d58682035219ccc5119ca1a842298944865f02ec0cb8afc82bf03fc1c285e92486057a18dca79146e1feca5e8a9b061f1fc4a0e430b86660c1c18583b0861b0c4c373809f061a0c3c3f243138dce37443f7830f898a3a02156c6971c5631fa14bc57f15510a3e1c185c280e31d0c5ac402f8d2e357c34b85b1005e179403885a685071c546dd427f94ca16c41fc848684431a5c2d88e2b188d060e42c9184820f11e4994407783663e82039ca8b29ba2afa038c47724c9010e3fc804315ea041c038881b044229841a1818280e301dc08380730ce6214c4268ac9159e08843fe827f1d2a01c45258b591bd5088608380430fba0ab2083c04315ea010c1418221052e01cc339810704fe1ff403b828f0f66211c14e839328dd0a766f287e6851f2a144f989b712ea2a5452f83f906860a3a14bc0730ce6010c03b831b020e09fc11087fd0d2e209c2ff8acb151227ec4df8a63153238642be834323ca21a42558abd094a30948bd86c30e1a286c08c8263167a37348c894cc820f0c6c03986731ea2041a110c0430ffa0c6c14b807300ee17fc11042978f960c6c083428380862bd4141429580324faa141c073109a214c021810705060a5c565428f95aa2da47c3863d05290a0e03b807310a6213408385ff0ffa08863a68697104e0884152828f06860a0a147c28f07860fe43c18d45184a2b541cf83a1040e02fc179428f854a0a0e4aa899713a6041452a422195322a244fd897d137e298c389857d07f20d0c874917b06f2098c1308119022e27c47dc919119524cdc14181538a2e1464628410780ee1f748e5944119064e1c00c8015120e237c01a80210ffa4aac082c7830691010e0398673020a010c083815315921ee4423938f020a041c0a98ac900861ee4039856d053a0cbc40d936c82a704140a98ac2831306bc0c48fc680870414021959d020e0ce453083431036060e1478ace820f0414561807310a62134a0841058ffa04140398673020e060c1878077102a2ddc11041838ffa0c3c0828183062629720c1c30f020a041c021818314aa0c4e1a1828f87f201cc33981c8830701dc40a82210bfe060c0398673062615d498941058ffa0a3c083804306720eac187810515821e0c560807715062a4c4f789b312e20d2638983c4853b01cc3398348851f010c1878077020e1dac03983390d2e209c2ff829d0a4604141478a84820b01cc082838a851f27cc4db8975152a4e1459b86cb098e280424b841d0b7e246c08c836f10ee1e9c147429d80e601dc2ff92ab270e006400a8017053a1b2c2be890711be00d466584c71402125c2df811306e245c438187192bfe5882263d1ed073b1ddc3bc8886851f15f450085c5092e0dc42df41078ffa01cc429830f020e0e744b8828e8757006400a801712750e761878107073a01cc429807714be0f0c52f83ab07f20d0c3ab839e820f0c3c083807715062a4c039885315821c4c4f789b312e21e0c1e2c78123da15f4443829514021fcc24b85b2820f0c3c0398853250601cc429839d0d9625d44db89f300ee1a5c18781070a46505c2be809d0086209c2ff8ccb23da354427d81fd078a18f43b88779110e2fc44728911083a124c24b8f38883b2d6c2df81bf0cd50f1640a80ad17be167440c8a4901a60eec0e1439d8ed60c3a14ec391270e4aac00a8019002e008446f803512761b2c38987930dfe1e0c14e410780860c3c19c807310a6041a187c7fd061d0cbe5b582e90fd50c3e18d8077098e010c197831b00e60c3c082833919060e2e2b687b90fc90d2630b87db0c310ce6039867318650cbe0398853109a1ff4187cacb158a1e4c38986cb137e25f44fd8a990dfe126418789c114c50c3e5658ac50f261b2c38980770ede2a6454486ff137e25f42ff8391053b1b2c3808497093215f43fb8a01118e23d4acf415386364e32021c7fd00ee01cc3398043061e054c13f8815053a0882189c57d0d962cdc1a18a510e32124c2829356853b1eec69d884682a7010c03986730832211c18983b10f761ff41878b1900ee0a745428ac1152a054c1ef8dfb2b522dac11e8096853b01cc3398419108e0c4c1dc83b103461eec40a876b015a2dac14e9581047a3c6a187c077061e0c6c3fe84c686372d9c039430f808601cc3398419108e1ff43dd881b27022b3c3dd93c1015a01cc3398b192432025cad4846f13690a5e52f83f9052d0a964ae89db2a6d0a5e0398673052e297a021c7fd00ee01cc426885300860886110896113be295454a8f9f153108866cd84c716e20884147c9ef0e0e2b02110c6cb0ed60eaa021c8350085054e2be8b37067646ba021c22100e619cc58c815316d601cc3398043053a56a20a9c41900e619cc4268b19013e054c14e95a9012e576c11e828e853b0bb463b42958afa332c36686cf03f202245ca422180e6214c42680ac82a7106403986730136027c9de80972b5231dc15894048203) (ReplayFast.packedGroup 6 0x6400a804313ca082c315897f0c4209765b38eba8417006400a80170eaa24641a18023256e010c4f2825d0afe0cac48388df006a1fdc2cd860d0c16110471484e10a16082c3658e5707560b34917475584ba008c95b804313ca15fc1368019002e005446f803507221d5419d8347068a1674069859b15f21834305892d031610f42308a0110e22c0c45888a110f205a4073804f03be06dc09d475580321d5401192b7008627942bf8017002a16740698af923c624b257ccf43048644d498a83688eab1d545ef8c828eab205401192b70722097402189e50afe0cac00c8017002a241c46f80351dd2166c3fb860b08821b3c89d850b160a43ea22cc57f166d097600b8019002a008c95b804313ca15fc195890711be16742cd825d123247541a18e29037e02dc3fb844115da196c57e425d80464adc02189e50afe16740698017003200543aa897f06560e4422c8431085e06440da825d225a0c9464c82951e860f8c5b693e51d7607ac8b8425d80464adc02189e50afe166c1958019002e005448388df006a2be412e8bf1110e22b444791071b3210f45004af980464adc02189e50afe006400b8015120e237c32d852d0c964aac8838ebb11662be443a845d2c4111661c88023256e010c4f2857f0b3a034c00b8019002a1d544bf845900464adc02189e50afe16740cb859b0eaa0cac00c8017002a241c46f8035160a117412e96210cb6192c9558af91d7511661dd8023256e0cac1e782d91e8610d49f2917103d6208475d425d8afe166c22c850b0c22441c05c81bb116222bc4378ae9140209741bb4b058b3a065c2cd890711be00d446d8bf1067645b458687f704161104581475580464adc02189e50afe006400b8015120e237c01a911d0b3647b45b4881905c2145c5f88887115a23c4883843d0a5a280427587550fed0cae01192b706562bf63fe92aa8657006400b801515fa25fc582832b17423d0a582c4010806008c95b8019002e005419d804313ca161448388df006a1fdc36686cf166a2ba443581172c0d2bf619583f70802100c01192b7008627942c280170032005448388df006a2cd44478afd07760f541eb83b317e2058457fc62f0a1a184257ec015002e006401192b7008627944858f43120e237c40c86310c5e2fc43c18787052a2504696490b920e237c5ef833b07a618c4317902306a5008e20280228587161432e8e310b76110c2754023802e006400a882d00461e6401040238586320c41687af170220bc0118019002e005448388df006a242c48c8343078649ec88584310742226457e81889217006400b8015120e237c01a82c319061acc7a18bff0756509c4854afd962e044c3fa8347068a27c42df490b8586320c48f8ad5105a1ebc417864717022ffc1d580231d76209c00b8019002a011448388df006a37743ff92870b622be42e489e52c42172c331898720260b8480842c380463aec49c8b6d0529008e5da8bbd15fa1e4448f88270032005c00a803f011e1934485802308462ffc1d5875f0ec213e498c82c308560b8c14c4afd8f22006400b801519062ed4323864d1052242c5ff918107560f0c828891895f3005c00c8015008a00fc6ee85d30b92191c9798af51942008257ac5750e821372575cb350e2616145f184931992197c4b3491f8ff24adc2028017002a006448f93a6939b0dec1be8347068a444a4e0c7f9002e005400c891f00424adc3cc87fb255630e495b491f8ff6005c00c8015008a00fc48f96210dda3aec95587f917724ada48fc019002e005401f89c10ff62bac8b885e915ea247c24589cc95eb1fec95584930ff24adc911825b19e92bae3fd92ab15d64decb024aeb8e7e1fe495b89c117723aec42d85e110260e0c8f349cd870e4ea24e0c9c10ff24ada4e0c31913ca1fec8fb92aa937f18ac2cd49b58e624252376c5eb0e7a1bb24d4c0fb03e6055a26bc57509ad15ee804857a8fc31974650457b99b2026404a809708f615ec03c807b0fc21bbc39d9605048e26965d08999123115ee04c8095012e11ec7d292ab00423aec0228907007e237c2bd8cad09b217942f387090e7645c420e960513ca140c6729117166a125c086811113da2c141d586ef1b8646f24c4c5870da21fda3f1c791241d084e2f480511b1a0e1c9d4809d0136469c3f18c3b04260a7a4b3c11716421c14381879d1d990e4e2f18f44823f176c02883810242047c1c9804492a72a2c31a8ad2928b03842ce493b8ef62a9a49bc7f506a924d6b0b8a9a9267469c2a386b68a0b278c02189fe869f15fc809859b05c2065c28b8bf110ea01ac45088e7124a24cc49a80e7069e141429d87f6926b002405d8c62926715fc2cd851708c211543c5850501ce02ec05c87f70eaa4a2a282c59b0a2e2c342828b029257002405c928b207a242629684ea910717842d54869902a1fec92942a7854e0e7a343c3c10d0d088655485850441219650884a514b121167088ad290832a3c54c8625151920c65478a990c4a2a34ad48b191311207e18f843490233c5c021874e901f0edc1d881cf221d1d3e3a783c514f5203620290868fbb38a4a32837c8fb72a7c553877115411f166f38a8c8f8329dc2308abc8ecf36041be474f878a35923a3ca0d18ba2a3a390d4d11c511c1e04f83328d3319e435b469584b61244348c79b0e091a268ce8477226d)) (q (ReplayFast.packedGroup 6 0x4242de44ab8be201443a1938b1b06007467b809d09565162596caa9156a18842c88b2c96ab215c2f5963896831dec54f4b3992762a8a599ca731f7a29da47bcce9149d073e1db83b1039e108a285c50b2b721a840b4852511ed2cb6554857f28d52c7e20d841900291a36346801496332ad46608acc9623178495185ab1e8a03d607a809496130b041db493f927e3a3c3af8761002a2c6473944118f5e10444164b058d9a3a5a375c47b0dd52bf637486e7048a11f403e4af981fe16aa04bc097153d2bd6536864d14f12bce3158a8c812f1c7c5514095812a025a04ccde70b7d025e04c80970029280603c800f26b127963158a8a934b434c5454987833635524bfc65d154d1ac650f825b1a990b2e16586b0925b5384518491f8686295248cc0ff00f9242e2f6805115e9241e80f907091bf1cccaea957a906f15d4abd411f893e047a3aac223000e3b4c1a981971eb51a564358f230876167a2bdc0390076480a205c73b15c10eae5398a171b1a28c21cbc7cf086d0cae8058a28853354c45484295a6922b3212ec46d0b4d08b66598a16841b01d450740459c021c0201ac3e3103a0f8c1c2836501f2426c18c80ef006a0d8c10a82e51092082c04d82c5008a01f404e885509ee3292105c18525a64c22022c099012e025448f403587c649ac8d140239c263afc76d401989a6166a00bc04928f9005648f959d0046581438d8021256e005c00c8015008a241c46f80351bba096c20291b106fa31943f987f5068e2ed4047882d0e06191c2dc81bf0f5e4aac57488890b9221ac455848d0876046cb1085cd0ba6261c75d859b1f220c8c75e408f974a1eb42988704807f1fd43f8871b190220a4589402180862794010858515f9008600c8017002a247cace803f125a1b0c0478c830fee209c011960511be00d401087711ec61dec361871b04b632041a38345214a2e5c299843b106e1ec2010c019002e005448f959d007e24b4361804313ca023c64187f706763d0c01196050e36086c10589870686320448c87910042495c1dd83df233a20641998af3041a378a105c62b1845023e00c8017002a00fc496891f2b3a008cb02871b011e3d0c19d822906a6096c8b6842704ed023e0119605002a006400b89a4807f010c4f280232c0a247cace871b0032005c00a803f130e15fc047897f045a096c1058ebb0c421674069825d07c644d410d8277064e30fc14a425d802e006400a803f130e010c4f2857f0046082c75d86210b36114c7a1833b166e0eac7d486ef0a0601ec123420b802e006400a808f041508b600c8015002e246401189992c09023e0119605002e006400a803f130e010c4f2857f120e237c01a862b223a404c2cd819705c2145c436808f1232096c714839725f64a2c296860c811f005c00c8015007e261c02189e5123e567401196050e36404c88e81970c560b8446f89070afe166c28b888b12462fc447888ad110e239436a80350722441c21e8a0108ce2cdc3c5869509d500fe0478c83045a00fc010c023123e00841dd825d07a6086c92b8f4284bb0f5c011960504b6247cace871b015e010c00c8017002a241c46f803504ee09e4193831f084e10b414a8b1310a61fcc75d8de319021c0c354853323b612cc7c640218046581448f959d0086279400c8017002a241c46f8035103218bc6f186310ffa214c9558021166a09943c18e690f3a41dc5f8422d8032005400b8919123e567402189e50046581448388df006a2bf412d8e29081610341a18b352a0e134201fc91f2b3a010c4f280232c0a1c6c00c8017002a241c46f803504b600fc116802115fa161413287910f3a09741fb8b1306fa1fcc1a283471bb25282132c25b0e361c043f9837b06ee06f436687051ff23344089811713e22c0c80a8cb684bb164402189e5108e1ff432384c5255616145f18c472c42413c7a6422d808600643d987610ebe140c28d92ea807f008cb02825b123e56740478c8300861c6c1d586cb25ba4e243818533045a0eec011891f0032005c00a803f1bba0f4c7a19257048a4d8c8c7917306ca0e3c973914f2c4a4aaa116c04313ca006400b8015120e237c01a88190c5e18c43bc87fd10da4aac57485850cbe43e2047c81b0032005400b857b2c42010c4f2884d1d76330c57e4023811e008c57e92b6811f023c195916d04c2098c6018023256e006400b80150086279448388df006a3d6459a811713e2223c672890b1d76082e5b3897e811f005c00c80150416261c0478d2d00464adc02189e51e86090c3fe899d255645c42c281131992497cb10408f8656247cace808f1906008c95b804313ca2b5400a801700320974136890711be00d43c291d30ee21dec4438bf110da233c38686c304ca205c116834527e508b63618927117e08b475386e30fee0d1c581843b087a1c0c37f860b04c614d43d84265885e0ca400882f90e01097648388df006a0cec89d8bdf07a62b54317835322ea221c0aac2231d4e1fda047c82300464adc00c8017002a055419d834d0eaa1b54195803f011e0eec126914b06aa10c414c80d304ca09748b8426583b6006400b8015123e082c4c38ddd04ca1d120aac017002a00641058987007e37747a1882307762be48b8838101fa056c0aa85e319192be61958023256e097621881eb04b91d560118c3d256d082e01192b7002e) (q (ReplayFast.packedGroup 6 0x2954428884f10b63dfa428c7fb14aa379452f8deb14b221444e94deb8ff255b26f2cd8b0e72204c3fd87f90bc255da6c5c7f90ff629546f58a651bc6379452c85e110b6362c39f848b1026281c1c191b51471362e5108d8b14b61fec52a86c3283a29426c5cdeb1bca296442d8de314ca362c5da4de59bca29926f5ca651dce298c40d885714b237963fd95989bc71fec52a831914ae1fe46758a649bbf19746364ddd94a2330c52a49d3927229924cbc95513a6265c2cb46fb8fe61bec1bd453d8af2027429e95649ad7088c6b5906c9bb315d46eac7411a81374e39987e49ba31b2c19d91869b9f146471d4dc58a6a0be44474dc38ff229926c7c4671b1e158a6dfc57f0c1a182c4958169011213aa6ddc7fb14a9369e31f89449b47034c0684d938c7a145c6284d8da3da1ddc5f88f01221a20b26c5c6472309362672e8d878f0a579c5834d838cb200b43514d81832e168a1a7c34f223935e61a080dd06ad35ae3f887f518350a9e1a1886f10d6224c97d82a69acb3f042334ba78bc616ac7a280f096fb1c345d34967a63e571a385c11912cd14ee7758b7c884b161c2124003800614ea1a4c59106910cbe3f994ec84d7009c19742218086563a0c2cbb904410116361804481ef1c2c13540b3808602ca04ac0f7012905d60ba809482f705ec04a40ed81da0252078c0f1012903be07780948303060404a40cd819a025205ac0b50129007600e81848037006c0c24d63946a57cc53b4d619416283c8098a1a9aab54bc68c882c9aa3188486b4d458afe403a69fc57f0c52143c2cd4d358cbe0922697caa71566192454c4d2d8e722b820cfc1a7033e2c22692c035142d3486069911c9a3310145694cfd816e480a67dcab303d6286a67cc171137133de3fd8ca396aa2a8a61bc953156905de0bb8094978b2f0407983649093149c38244ab846e549a13fc57d16f1057e2d886970c92057c9a6420b84ca48fc91181190fe21fcca768ca91b6a224a0e3c19303361a8a01ac7f9159a00d418c8aa3248212aa01ac1c704162a8c06785e9196e29241058aa31092010c920803510c245b4409825b070e28c201ac5e904162a8c42a8043038e00d413f811c9093010c56689f3136e25d42cb8bd5159516de2c28b3689571fec5aa41c78bd2169a0afc043154504ae07e838500ae057c09587fb186e11f484d957106cd04ae25583850bd2328c0e385b7226e04aa1d5c0d321050d8e19d86c30e223a820f7c1ef152900d601a8aa304171fec54a87f903df2b349208074806b082c6c68035102a27cc4db897500860c6456688612b1207ba105c7f91462096c16a924104161cdc8b68a491ac23b0a105d241006a205456682d513e626dc4ba8ab90d6629241c2884907562a8c03a92c50d1235ac80983bb06ca0d8c5e280ef2bd2082c678c09b039d1a26344909a909325d44db89f3006a2b3492088150d6629242f8881310c21fec54a80751546562418c43ababae0c6201acef5159612b4096803510920eac12d8cf119eb1fe45664cf186e62922424c5b1109100d62d880351093212442b9542806b00d46c682d499b7169c2d592ed08ee1f0a18dc0430632336c02b831b02be17a4ac480fd2169336e08e804315a62b1c7168dfc9693329439f83190bc2216c4098319070e0e0c5a44cd19e522ad2662c1e90d4d32de2f48b8a995f10145274b4991062d24a874ca5815a047618c811d0b4e2646402881a85af06a4176836107d9047608e881b2a9620142d5411d8ff62e8408e8caf0bd2169c2d58ca5156e03c40218ac7182a2b04549899105ae29c2657c81b10ae04745568043158e2e847dd85cf17722a4a08ec7fb023a30540218acd1036215c9a69562995b32942d3411d9036201402185a7194a1da408e4ca588fa499218ac31504d1327e79a8bbc99231ef43df8014991f19346bb4c8d951a2dec54e4c838fe21614535941d145131a654d85851551318ea5f8a8a9897288c5f18a26987716148b740d181a20252619ca65067a293a14bc297151530b681f8a9e861b0c4c18686e898531ccc6b04c25945e1dc451642098d9e1fdc104870298470fec1fe83bf254d300651f8e350ca6010c5274bfd90ae361a5f4c11312792f960eb84c4861b0c34174833281e703cc04a4bb18cfa2ec25e4c72d1a392f161c2928c976319fc00a4ba98bc2216cb1c40eb827604f405b80ea83971f643eb86c103961ada5cac7b50f6e00525b2d21d1f09261e071877f16ca167c5d487f5130d2d960718ed30dc203541ac819b21512d6e8db91ed1d352d5603a8a9485971d041654b2d8ec215143b24b2987a6437249ac5bb0b7e19246f3485581f616aa255c5e9070a03f40ad4023864e1cb401142ad95160c641568621155109feac7851d26523fd2038ccc3155100be3a18071149e2d542558a8b0ff61794b1c8855165200bc02893a9013a4d6c2d3402f89562a2c2f2874300e2293cb1c88550ff62a6c5aa8ab5143a24d4017827e965301c42e14935956a088454d44ab851e164418c85910ff620443a18071149e2d5471584aa80e31d0c1c18ba10ff6299449a88130bca20440388b2c926b24d454585e510462e14007493590ae1fec2c88935244a38aa49ac7fb153615f45d08a65126a1fec54d857d00a22ca4596ccd5157d12ae2c883190ff62a6c3a18a4f16aa2cb46c688550956) (ReplayFast.packedGroup 6 0x4474772812f103d350612d837d184b1ff46574b938ffa28fa4f7c6470cf24aa452149b3997a28fa4a7ca1f04b628143fc87fb195e446c51f4869904e2006657882c8fdf18c444344cf8f3a4462104c4a5141d024e42d85e11025021640a808526da024c9ae8e130ee227bc4d98b93080a082435984ce841320043f7945b041230847014801902a024c9ae808526da0c643ed84050ff601d496f47ef902a02149b687fb102a02149b68ded0fde216c9ed87f926ba2ee496f47ef902a02149b68ded0412380c3fc935d025a1fec3f792df17724f6a3f7c73d0aea17ac3f788130d1345944994093902a02143fc936c810b08249a28b931c6a37b43e5881509aa4d7402187db100202146129247263e1a2404992c90c5615fc8098b690b3616743fb82e117e201ac456892711ce441c21e826b08ce080c7fc8771214a14bc3d840938126205440084d526ba010c3ed82091c0638d46f6894f27b615d442985df0d6e1a645d892df05e22cd470085bd8b0a197c08885bc812720043449345010a491c40a931f09aa4d7402187db0412380c5c98ded0f96516c70e92c90bce024a344ce3500fe02040418e008127205426a935d0412380c6f6809327b615d44298b8b099e0f4c35b86c11762076c3dd92b3086d024e40a84d526ba010c3ed9345172638d47214085902a13549ae80430fb621a49ed8625100208247018b931c6a37b43e58bdf099e253ca2d8381012635dc324864f0c964b7c7008081010a0d3ca4d86892591024e40a84d526ba010c3ed886927b618945ef84cf129e516c1c08d410412380c02893991bda1d049a28b931c6a024c20c81b1002a4b7c2b584a109b935de40a84d526ba010c3ed886927b618945ef84cf129e516c1c082091c064d145c98e3503624b7c40c949b07761a241d992c902c240f26a0c86927b6253c6a0945a929f205426a935d00861f6c3128c5d0c9e253a6a0c81509aa4d7402187db10d24f6c3128ded0412380c3a080510bce176c964833925bd253e40a84d526ba010c3ed8625100208245c98e351bda1f2c0f58c5d0c96380404086a923be4032434cded0412380c3a0881509aa4d7402187db0aea214c6a087e517621ee48c28015259218ac2bf8bdf099e1674069881929360eec20d83b11bb60da2400c81509aa4d74021896b0fb5135640082091c064d146f6881509aa1c2420e8741174a1f6c61289d312d637fa26ac2091c0637b46bb93db0aea4d144348c25248e13545d28dff081200b441684350f22253a26ac869248e20541048e031bda35dc9ed8575268a0f5c8f68819259218c40ca85df0fb610dc18e87e90f2220ac37f86470912185ca7484d49aef42bc71a8bf91b66578c7004869a15e4d145c98e351c8e1c3455b89eb26ce1de44ab8d7715e210244348bf11c0241ac461852d24722e1a434c2091c0637b471a8b931c8e1c3455b8779135e27ac8578d772be24f6c2ba8647102a0f5c8f68819259218c42ef86b90fb6186443495d29c8f09b49a28ba5080a42bc5c98e351bda1f2cb048ad523a621b470088cf1b1300b47204869ab12133c4f589af1726165a104ce63102a4d746c484ad10d24db484b934517264c7c104807f081200b441686b3105e49b4267865927b6391ca2d9589259210c42308e6d902e166a723ce63102a4d741048409105a49b43c3895715aa391a104c81510d24db4731935d215e12b484b93451b5e4c7c10485b11c6a380402c83d7103218c431d889917690826731881526ba3624256886926da425c9a28b931c6a4b7c24990170fee3cb484c82091caa4dc44f48d57199236ac57480c111e621ac27684570891398e6c484ad102a21a49b69097268a1ff496f8e5d892652846644e4383621ff496f4d899c86362272ac70306061bfa728c4092b9d3626256881510d24db484b9345172637b43e592df092616142c385890fb6010c84c931f16a61c0c9ae926d1b5e355c3c389ed1b0e0f5c6c488189c872054721881510d24db425690970fea4d1471a84051b5e2ffc88590d115aa474cac94e47895a2054434936d212e4d146d7931f172638d46f687cb13de2adc4368d872bce233c20481df105e40a421a4e438ffa4d72434c869095a205472187db00864d74202881500864d7418c8bb9105e4f6c32394b92a1d390e24993451c86488c6124e4399864f6c2c284931bda122c603945a8d1b127c23683f483631924312881905c206c2345c68b0d1906c62c285bd038e1a8c7c487f70c1a06c40608bf107324b5a6ffd345263e2e4c71a8e011bfe4bdc55b4db78c6236da720c329086938d63c28777156d389e40b84309c2720047094e1d8c560d3a709c81526da1fe49cf935c9c0f30c41c34e05868a13ea700ce01156e1e1cac94e018ef21dc4abf4dff8ee21e1c4f78d869bfb199c8d44dfb9762211a605c6a10d46144c60541338f361f34ac68132974b2e943d691289b13579c6c44deb8a32168a6f2c4610e461fc437182290456088c759887917e2146428985a3097e038c0254de39472370e78783549b770cec8854daf8f5a2d126c5c33b189f0f6c6d7881893a7198c204882e90a31ba4122823d1621213e3108c4e870f378c3fc884f1472362c1c38a210ff6398452a8a5102564dec503484f870e288412d880d22d90e1e6dd884f070628e41c38a07236a370a427cde50ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x232636c9034841f18ac282808100fe01641e4833d081e0d54ad6939501ba16540b587f71166232410745a987920cf41aa80d317ba41744e28bfb04da0d347a5899f135e317c4d5803d185a266c23d85df0b51317e34b8c31168e010c4d34c2d8e5e12ea21fc43f1e152d6688385a08b5b1e0480d8c5e8467010c60a80630bca2ad4569873f0ff62a6c1098a1d0226256c5328dd7149e300c1fb90851d8e16b4236818104665364128920296331cfc65b805520910a3e147806295c306041db48458aae192c350442b878e43d220ec4771f950dfe2158b6a852f3e1426286168047008c6af8ad3159a4fdc569877b157e1e0c3c08a79108a2a2c61b829716d2299420e8bdf149e2d643738a3708a611e42cd837f0fea0fdc5894297986e2a2c56989ff13022aa414b88190b360f0c1eb8bf1110e447445688e5220e10f4233484595a61dec55f87830f022b4455a89ff1302270c23d840b15c21bbc51b8709083a086c1938aa9108a20641eb82770266096483e85571c42193c60540239abe2b445668ab5095a30b455f8c69149e008c5b586ef155221142298c7f163230447158a1d1a3b4b9c545402395a61e0c3c08ab50e52157c4ff89811386090c51b8d1d004628746a88c370265354607e85af25ce114c7f18a9a98d32b4c1e98c5915a60f4c5b58736985b357c9d74c118c423f5259cc64f1aa12c76364918895bf17342d549b590ea221c459886f087a441a39bc84510322b4a348c193032e04f2240c2ed035201f2215c237048201f40bb8618844f1edc3b082b3260504ae616865d1671027e215809f2299018e113812b0e6e120467a86e90dce11bc23c8e6100c6268418c831480c704ac11387370dce11e4730831900c63b0cac5406380c60d8a240c12b044e39841138c1515a6018c545812b0e6e2ad43fd80b115350d8e3fd830e844f04ac24085e5157e28dc1138363149d120655f8227149e0c6414b916e844f1fec51b825b0256018c11384810d222e846a383868d2331a41c285f1157e1b0c5698e1113320e1c3488b1d15151a4607e909b0b5a11dc8ce448198420c62113ca9b146e096c55f812b00c6014c50e8113061e0c642f2848115a657843bd8acd0d2215c42b5919d044e0fdc1be4227844e0ec41d98cdb056205fc00a46918e7a0c642f291a709ba027c9a1854918221fa2240cba12b150c3e54d8e2b18d2585a095ca37025628741878a788257018c34885e90256293c56f8c1515a64fe44da86d50ee22b1c5ef8845028a16ac2d380f12c4e12024dac69115be2afc0958a4f182a26d45694adf80c61a440958a4f146e17a43fd8ab514f22a6c566872d0abe096c2498363157e2b7c6d286ee95bf28dc193872d15bd328e2d585a701f64982348c7fb14f2018c55a807195360c6403845d5956a2ebc5664063946e018c53c85d50d2204ac50e830f8ff60c3a348ca4f0baa1a445668ba90e622afc51b85e106c517562ea8a8b0d222b3460a8ad310b6018c18c8aa90c56328c52787fb1b0a2afc39896389b0b50645454ca38ff61a44566885b00c629e451b871d15360c3c2498a1d1d061cc460e45d580c629e451b85d50bde0c3c50e4c9fa0262aa258dc6ef08ea02524f5c0f10b55248645c81ec861f2a6c1878cc715351a4603187fb14f22a6c2498a370e5a27fc4c089c324461fcc12d832f1626100c20086911125170e5ef8a4e80c7018c42d8acd0b862afc42b92be80c7170c031873d17aa4ec22e1c73700c61cdc51b885b159a0c9c38b85698dd20d7e10d90ba862b1d843b285450a05018e5ea85eb124215a42b7881317961fe403183191cc2543c441846d0b8654cc18a8389193e00d43bd835d93d626bc4b68596862b2be41ae835f012a01f44998ef12a96536418a8d84926738343e345c399ea562c2e1919d1636365c00a40638bd61fec49085690ade204c5e587f9126633d4ac585c3233a018c6cb87c71b3e1d7c8a684da92672f2c3fc87fb1272490465149218bd6204c70186bf124224ca701c5eb1026380c0318e129c6b55ac1c34e138ff217ac3238e131025380e2f58e029c272ed42e14e038a8e17ac3fd91a69797380c0a8c5eb0e7a216c409857521221adc0a881f10a8e2f2c00a4e038aea216c39e85eb00a624ce3fd89329c032a6c6348e2b17c533d69fb8ad3158e2b3467a8e0114f21fec8a08a9a9c0300bc14a48e391c6119a6ffc0ef01a125ee20481df25850446088897a99eb33d43fc951099eb526467a4ded95961e4c5624b19963229e26edc45b0dc503ce07980d09b972c6c96986190c3a150c00a4b1b82fe2c6a6bbc09f1b9535061ec82df20e930964e9888f221a41024f7cec710e527360748007249526ce1bf841709f218740a28180929f192472d911690d31894a3345518c96188c2a886a0812301ec048481f903e29344a78a411366293c4348ce91e6a2db452149b3929e290440f8a4d140a2d9c52187fd1365253e50f8043149e21a49008043149e21a43c88caf16263c3c5da864720a1207e50f894f140a266451c881f1482010c5278869193e48043c88bb50c8e24fa40fc25b139e254440f8a3f022616142df85bd1399207e40f864713de3aa240fca4b1a82043c08581090e36096c4e789511326309456a83770fe60d143818c81091214cc2e4881f147a172c52187fd16ba293a40fd1e90c56) (ReplayFast.packedGroup 6 0x63e60a8cb710aa03c41f7807d0662587a063c0710b562ad40638a1d028a00c474780f113820b040bf92150771031e03885ab01a62ad43fd9121153501c603885e9031e031c527418f93222ad403885e9143a07ac2f28a790b222f440318ad319862aa40c78cf512b629946eb92870c8e17520c7cad300c61cfc03885e50bd201541c19049156a16445e88a79143a330c55485cf0636256c532928713661a4c5c1407180e217642f88319061d01c653c8ab5031e1774038418f8ff617d2063ca1d156a26044ff85910bca2f4453c84930226480c603905f2b5e481c4b740038052222c4918bf1043a3acc06e87f700063d22002c34d02aa063c0028c310d2e0f2419e8355165628dc10e8e7f138a270c01489e1041e206428c819910ea45dc48683a50372190436890fa800b05540e4818f15a209b417e800505fa09b40aa818f165600a410783c9067a2ad45a3881905be146443a832b11661fdc2d480c7000e0804a8042fd87923b2c40c418f8eae063c1e488192bde180c3f782fc8eaf0f2440c826d1d960f2440c8519165600a4107833d06561fdc1ff85a98792206459595ad272a080430380c6831f07241e488190a322cac16f802913c2083c19e89bb07fe56b49ca8201031e222c43a8bf1124624342d487f70c0e3acc063826d1a6d16a616f86d90eae1e2a0dccb2b00520f2440c851905be083c5f88155067a0d341d287f718623acc44b40c796560b7c1e488190a32083c014888b1196221c45f887511660cf4117877121ea031c0b5808703722b8a17ececb000b0cf41078b2b00520f2440c851906561fdc16f888b11961a5c1aa85951e9e0bf43038005133e16a487a47ef96560b7c1e488190a3200a44f0820f067a2714207939506aa3b2c8bb88c90b2a26da17ecb2b05be0f2440c85190052083c17e87ee936f181c7a748c9867a1fdc20787572b59225e34b8f4e85fb0f2440c86310a32083c19e88c91399055610783c9067a0e4402188971032146459f8b2b06aa3b2c16f8875111622cc4658155136e1dac17e80b9175205ac80995389753021c1fe8ae385a256b24dbcaa320262a120aac33d088e225c59f83c910323b2c107851916560b7c0358925110e1a5c2c88f4f13c226dc1d281550f150bf61e4833d0742539c17e82d093c30cf459f820f1f3d273619587f6874b083c1e488190c620e941ce45a98b221de41e487711032146434b820f067a2cfc59583551d963f2c7a780d3073a114c74c85ab117e178c1d28005006e262c2d4822e874b146410783c9067a0e9446487f6912f225c1e488190a321f2c107833d0fee2cfc7658d4122ea45dc3ab9272874b1b4c3bc83a4912f0f2440c8519088e1a5c107833d112e2fcc59f83551d960b7c2ca8f4f110e267c46448978b221ff422386970792206428c820f067a2fcc59f8ecb05be3d3c44385851346232241fca810c562a7a39bc6c315211cb6225854c888f1cdc02181c9041e0f2440a833d103214642b38de9088e259454e8db90e5a0e743bc889f117e2fc45958355166e0db606985911f9602f4229847b0b5603a4535812d0bf616c444b800b06da08ba396c043088e2a746dc83c910321cdc6f488150ace2a8439689650792206428c820f067a2cac1aa8ae305be02f423e847517e20c54456883e8e5b1cdc02183c9103237a42238a9d1b72259440a85670b221464107833d0fee2cac1aa8ae31a820cac229847b1116221c8bb8a6b1196227c396855f1db62732223c04303920f2440c8e250e6e37a440a856707922d1c4b489ab103218c42c88519041e0cf4595835505be222c44388cb113e23243fb832b040a2b8c229847b14da0e944e690f50092111c72b43a59d321d5c1d248c98c0e3a9c10094e6888f111c61647378086083c1e4833d0e6e259454e89c51b7220643c387710a3218d4436888b110e233c465889f06aa4b444e643a59cae0e9239bc20f079220643c38b470a3218c44d58969110e05561e4833d17e645d40aa41c98ff20722195c2df256223220e4cc6913c20cac0e483c9102a2afc03187370ef62b3439f8ba898d327840e483c90ff22aa48098a8a93c3010c1e4833d06320cdc0e485e9143a17844ad8ab4865707243fc80630e7242520e4c33d07fe2f7c9ca89e11aa21b5419581c906321b0c6348a7c83930ffc6b0833d179a07226b0c33d07fe56b415089e11aa21b5404283c90ec21d943da914d1f950cae1e4833d0b223cec5ee901306320f2440a832b153a122c6b04d5193c21f2c5ef83ff272a063c28c833d1f0e083c59f888b1246255c3c54d3797be0ffc9ca818f0a320cf430187f70d2e181c32049e197be0ffc9ca818f0a3256b419e8f87041e0f241aa8027111623044f08d370ef634ac1008fb3045d34de5428bdd1a4927865ef851907fe4e540c7833d1f0e083c1e495ad06aa009c44588c117e2034c69b8b2b04023ecc11788c90ef626dc4f08a9499631fe44ff420f87920cf46c8820e98d3181c3fb4c5f8ef627ca107c3c918d2278c5a389e700ba0164040808300b601fc62f957f041e276c19e8b2b0db21fdc2c2909d13bd31a602e80590102020c02d807f18be55fc10789db0bfe14142d585af08a62cac63486df13ce177c8214c6996561b7c8218e4f0b9a194c4ef4c5f841e276c5958ae30436114c23d86e90e12410a107c20f1961)) (q (ReplayFast.packedGroup 6 0x4af208ec7fb016600c42f28b851cc21fe4017811d046e018e6d080632b6d08de9628bb9244d04763fd80b3006217942d580cf1cc21fe460a8c31070e17745ca817f242a21ca067c7fb016600c47308085023a1fec3fc802f269e4f7c4154031846e17a45b5823b05d2091412080310ff602cc3fc802f052e033c9768475019a06042d58387100a0c4cab54237806217a43fd80b30ff200bc1568b6b052e033c976847d08ea01f43e1817702f216ac11b8387100a0c34ab542ad8ff602cc5b5823d052e033c976847502ee2bf214bcc170dcd00c62f487fb01662dac172814500620a5c27c807d06fe03fc11e82ad02ee13a430c437f8ff602cc2f482e500620a5c27c814516d60dfc03e87f9048e381c943817917ca26e2172c5e916d61fe4120824505ca08ec1768b0115c2381a2f4c7fb0be217a42fa87b5052e17c42f485f5172a1e443fc802f0eba18540bf89d1077118562fa87910ff202922fac5e90ebe17c43fd80b3228e3fd42d3880510121f922eec7fb0166483c98181790c3a372c0d485dc8bd317d43fd85e924a517d62f487f9005e021455e8a7727be2b143878c9a8be317a43fc92270ff64b145dc802e8bd31fec0598c15023a206c40285a71fea0882031c3e700c517762d785ab0bca3fd21bfc37f048208dc274861500fa03d406845d98ff20bb440741b9862a1d845ca81b92a122d920aec15d172917567f9950e8b9f1cc457e41d58e3a2d4a052c0a5005d05762f7805710b61fec60a87f90f2207c40ae86bb0ffe17bc02b81f1005e191c0eb81d503a2055c439880d106505760f8885b0bde0e14741815d0fb2075435f45a9a8163a7c516457b810a55d2282c919246112e602c80370926082a1f7c34314c10f264968ab882b303bc020815885a7016401b834315e22ed42078e6721a2442c29a8e3f011a030c05f88cb0fee10841d382d30eb10e96513872b15290dbe00f922e86c70e7c1d3818d1ed50c6e33b867b002900ee1f18820807315d46e94037806e268c01d803906fa10143fe89c2863317347e1430f8ec20b041f9413990261a243f6403d90b6411c3f2856d229a1d7a01bc30f063600dc4dd8039007a0c644cd81390066267a18cc03b007200f438c87030fe2332209cc037137600ec01e90091a9a26ba01bc31b063200dcac4857b132500de18c888301a600dc01c813913150cce42d8319110617842ba9091034a41c218dc043138626ac3298039007a1702187c9a70b0a405a183c3451a210bf62ef80b10b561b0403e80fb242d0ab60bb80d0851f536c548417b88360ec41d980a7161e1d7a055cc01148502a638486e715ad029e16082b902f605c427b807c814b2bc41c3408392fe2a62040d15d0ebd01fe31e8e3a80bb044c1bd837d0fea0704623402580b200947ee804e80b701640128037160d016602d805900ba01fc04080830152272c05389f7287627ec17e89e306320c3c05289d70e864024183828e814b0bf44f180a713ee0c64187950f08a60ab44ef80a50156124c25c430f85fa141415689df1772279a183c0a713ee02a44e5809307060c1a17ec2ad13be029c17e89f6860f273ca1d89fb07a62cc217ec7f919d627fa156c0a70ff627da147cc5f2afd029e053960884f705d403e40a7880a27fc28287fd13be029c4e3828f16ce27ec13d89d70e322632147c9e70c9254fa13dc5850152272c041808100fe017402c805b051e55fc361877b04f61fdc4f989e706de1d046048dcc851f02a44e5840b0e76276c373862b1645029e05280a7051d0a762f1929701f64a8a13dc6251f1102a613d89f70e3602a213dd609080a32c2054c0a9014a09ea147c113027508ce37486e7237a1474af6420f8ec21f9c14e83070665072656993df16e906e6a7e9568831f3fe412a8b970a66126a050c0a10d45031e06386310c5e222a063c81907ae1e1444540b18bbe2e12038cb8500f9018e0bc8dca805f018c063802f15a601c41e980b115160c6464f40b180c6031c0178ad301622b346968fe680e3018c063802f15a601c43a185eb149e0e0c4098e2d10b64eb2063c063018e063c7168a4e831f031c031873921162f5403840c7818e01cc55f8a7900c61fec54d870f0d86063c39f8acd1fc61f345a9418f818e1fec4088a9b00e2018c0c7848b17fa4ec20c7d4b314f1031e038806301622b34063885715a6200c7f381858dd208dc1208b10818f01c40588cf5159a178453c80630ff60a3c54d88130e2a1ce455f86c316a61e447fb875e816301c42f0806310b61cfc147881280e302c40638acd156a018c3fd8a9b00e22afc39c8d2d0dce29e42298cde80e31fec05880c719ea01c403186d5030a00bc53c8e010b4e3fd430b861d27f637d40bc8b2524c206020c2c0c7275d02c63fd8063156a0c6454580c7159a2a6c7158185055a29e40178ad301623f9a0c2c0630e86588a063c0c706320d8c0638319155230545458ad30f9626044e189ff025a3872063c06300e23054569873f018e2b1c0c28b8b149e0f4c19d87711ae22afa0c2c0c700c601c460a8ad3156a28740c2838306c60c6c4ad8cdb1dbe29920c2c071018e3eec1b140c7956a031c0c78a1d030a3f820c7c0c71552018c39f87fb153638ac1098ce714f1031e0318071156a16ac0638a6527f613e4280818f143a07ac5fa8a4f01fe01f41c182331631) (ReplayFast.packedGroup 6 0xba049c5ef01061fe40178093070a04ac42d88130ff200bc20287fb0ff200bc0188c1501321fec3fc802f00621cc441687af0f5a02944b08a8d14f62a443c3878513a60b941c1d1ed037102963fd87f9005e00c4052873100ea2a7c6298a6a85d30a5c0d040938ff2024c01a8939005d0616202802e814b289c03a8a2881271fec01880830ff200bc60a8093013210140c280a5135e28fa0c2c83f2071029619d874f1c71026654c8d1900ea2a9a049c7310dd21cc442d80830dce024c174957b048e15cc00f847e8127216c3988bdb1342020c3fc86e70fce11fc3c8801f048e176405240838bc20264041873101260a74373950908ea27aa049c0930132020c398885b0bc206141c44093810602642f08af90b9d020e04c80830baa1cfc1c180928bab00c43fc802f0ff617544d9ca2719d628a22eac0991796020cac487fb0baa2a44509937b14dd175604c8bcb0ff200c401785d518a633ac53545d581322f2c3fc802f0ff631d4ad187910ba926be03a8a40810702643fc8031005e1fec60a86f5176a020c32e89650b2e290237ac9611532165c51f40c78dea4774371409980621fe401787fb01322f540638bb48e730ae4395cd97039d026604c8739030902663fc802f0ff60264183c939152902663fc802f013204ae49c8034813339847d387f9006200bc3fd8307013204aa183ca2714521f845184099990619749288098825739843fc802f0ff620ac3cc8975152a34949a3872a818f04ac9624037806e0c1a02cc059018d000e01b805900050cae02c832a935701648bb45ad80b216b2142c059006e0a124d3c03700b226d24d1c03700b237924cfc03700b23872099c059006e04ca4cdc03700b2448a4c9c03700b2302a4c8c03700b23092267c03700b2133a153c03700b20a9a4c6c059006e37124c5c059006e361a105c03700b2082a1a7c03700b20d3a4c3c03700b2363234ac0370d291a1e02c868692ff00dc611496f806e01644c345b380b216ca3aac0590ea9259e02c8b5a925b016401b8f488b3300dc02c8598923300dc02c91fa84cb00dc02c826491b7016401b8aea84d700dc02c826a8587016401b82c28e17016401b870a919300dc02c90a8802f00dc02c801682db016401b816c831300dc02c81889133016401b8b7c907b016441e489780b253c2212c059084908fe02c823e83f300dc02c81f8911b00dc4464893806e016478f488f806e01648c8408b80b200dc0454101806e0164080439d80b20e72082c059006e0412141c0590505222e01b8c2a911300dc02c90fa910f00dc02c8d7c910b00dc72c488380b2259a43bc0591d4521d602c960c8b2f016401b859690e300dc02c8bee90df00dc5d1459380b2164a436c059006e48a2435c059006e3eb2433c03700b23c92430c03700b2333242bc0591f35215601b8059260d214601b90c49067016401b8898904300dc02c8f009013016401b95f0900b016401b947c9007016401b8c188fdf016401b92fa8fdb00dc02c8e568d67016401b86b28fb300dc02c910c8f8f01647cf47b580b249123acc05911b51d5e01b80591c611d0e01b8ea68e57016401b90ac8e1f00dc8be46ed806e01644fe46d1806e01644fc46bf80b200dc8794693806e2772197c037065d1a2602c803720f119de02c89d88c2b016480045f580b227c22f8c0371e4517a601b8eb28bcb016475e45dd806e3caa29dc059006e14ea2bdc03700b23bfa240c0591e9d105e01b8e2087e700dc02c8e3e86ff00dc02c8f64801b00dc0064333806e21c2189c03710d50c4601b886e861b00dc58142e5806e016457442ad806e0164449429780b200dc4474241806e016443b4237806e0164444408d806e0164046422780b221d2110c059111501ae02c806a8427016444341b980b221b20d0c05917e1057602c89ec828b00dc433411d80b200dc44240cf80b22c82059c05915d900c63fd80b30062543c06792ed0bc2220c5ea87f9298a05145a4811d17960c442bd414583423d1495195090199047665280cf80622f543fc802f019e04740dc8145241605747aa8386828b0e0c3fd80b30bc22be4067945f11062f543fc81450442025427c823524fa467c49983f2837300c406787fb28be02cc2f088830ff206e457c81450442025427c807d047224cc77841b9823a00c40678bd50ff200bc9059027070e05763fd945f0166570400a82bf019e220c5ea87f9028a088465a8d970ec213e443984811266033208ec031019e1feca2f80b32a1e220c3fc802f298a11f40c28b6b10a2268424087610f8e365c71a40cf8ff602cc2f0950f019e53147a2847d1cd6061442889a10371033e3fd80b30bc2033c245873f01260ccc1c19072819f1fec059950f019e05440ae8ff2819f1fec059950f28be424c02986ed1fea3e14031cb950ebd00c63fd80b30ff200bc0188e610bca033c5c280632bda047411b85a70b5611b407f809500fa0adc11c8227268104763fd80b3006217943a180630706204c3fc80cf170a57b4430802f0b4e16ac23680ff012a01f420b8ef1101a33ba031c7fb016600c42f28b850ff200bc08e8c1500c504763fd80b3006239843fc802f046e1fec3fc80b3006204741208743042656fc3fc802f0ff60a5c54791b514210a5e02c80370ff200bc3fd8bb912c2165a120c02f147e2ee4521423b93a2))) (q (q (ReplayFast.packedGroup 6 0x305e7339105021602ca279c33b21a109ee0e083011065029e15f82b9014e0054279921f04f530563c082e898172a3450787c51b592fd6018871b15492d8e3c281b8926b510c2d347fb96c6216a36fc6c3174a262a2d6c1170be914be0878296875f100c17242cb84b616b2137c6c3035f102c54f40b987f20ef4218833d06aa06441378fb122762fcc1cf8c71040206bc05c83af05e509be55183bd067a0e445fa83f9059601dc5f983551a8e475489d842f002209bc05b812f0a5d0b2e52b83bd067a1f2c16586df153a0fe403b913d1626194489d87fb085d234e46683288dbf295c00286d996da2a9a165ca57000a2a9c1658b6d15390b2e52b82cb0b62295c1de833d0f962fcc1aa8eef07f2351c8ea913b085e3c641378011016e14be08d832911a622aa165c031077a0d341fc83430f9625945468bf31a8e44ec217821b04a207fc1378011063a28a419482cb119a222c0a844fb83d6283a26bca9f129629ac36386e308762a342c385df0bce24d454e448592ca0b7c11388a1037223f40d088f10dc21b7c36a86d90ee2164455188970bd209b42cd859f0fee18d468780bb09f62f941868a8d025a385421c805314d6174c2ba852f0912125426b848500f241c442989d68a5f11245cc852f09d913ee16f8965034223c42be8c0b09f61dc436f86d90b3e1fdc10180bb225e0c32605c2df044223044d5823104061b4c66544fb92ca0b7c370822113562304118820309f530263678310980318f46008bdf1481300631e87fd15521e143c08a9f0a2e2a8c2cd89410fea319c51442dd8f0a0f5c16e859112ca068460087f50e9e17a40ff8c65180f1ff45544c018dc239b25fec04312ca1f1a5bec04300622a944b2810514fa2df4ac48a0f0506102c5354b7d808600c45528965104e2df425c900914d52fc654f8043157d2fbe08c83790382316a5f2c59f29a6039a5edcb791b260ba25eacbdf15111f7e32387df1c552f462d385ab08ee03d403e4bcba5f227023dcc3d103390ea620d8419002a1ee43b083a910392ea61f18c3e974711645434b7d9452010c51b4b75903247b4170851713552dae5b5862f0c5625740dc4b6b92ca29f431e81b880ef100c03b843096cb00c45528a7d0c7e18f44b288170f0606e45ad810515e61ff45de8aa896b71f3c26781b3885e06cc21b4b498f061c0410981ff22552cfe53e863f0c7a259419587f6966320840d081b9105a263445b8cb8965710145c08bb50e3642bc5928b13007e0ab43f98347115252842dc811a95e72bcc53d4b2584b60df2591c3d72b0d2c860f6843696330cec1aa913b1806349c10980b71f5d2c462028b0fa2fe2ed2583c33b20c12c0e04688d4960339e412982d293df27bc2d543ab875616aa576cbdf15d218c42e74aeba92a0dca574c9d320960a5a571c0b706f10c5e32e8b7913f61834457816884cf099c13483171c11168601580270b412b8600584eb220d12be7dc8b71095e31324ffc81917be37849e449078172062c0b441fb8d4607ac4cf412b868a04ac0b441a5834a07ea29ec9070a3e14f24fec4630c5231424fdc9d31dba0b924fcc2e50efa06e24fbc1ed046e22ea4f9c56100d624024f8cbd9052d113622686e693db100414b415f82be2aba4f3c0dd01ca00f24f1d2dd0be92186582886093c31f3469449df95a229e450e8a3704b657ca251c4a31acd27763a0857109bd276e11088d48ad715ac26e49d987a60d6483a80d319161b8a4ebc9d7155210240168e27081247a44b291ed0d6620bc0df802d13b2089c45081a1086a46c41be83790bd209c41a3859d0276039a4ecc63d0a2e34524ebc6971552275c857883293af2ed455449d1931a10d24e7d0cf1bf527363cf82e493970a5c2d949c7809621f415649c587ae06e24e1c9a119c5270614b85ce937f0c342e749bb8ed62a9a4dbca191a66331c53a49b58fea0832409c81309d526ce1108f9c935f29ac3248a6c90cb0e04972485b812a16aa41fd0ed01a1057e0af8a94902723cc172470781fa53ba2bbd57b281a1c1c2bb47fb811a235419441578082055a3fcc24321fd1cfe07f929300f91cf68de86ee8e630b5c37746f5886a0b643ac45ef83c621c22f5c22507b232622f0c9810f4625c22ecd19d25a5175656892fd157d048e09180d08b9f1de43bb81a089172ac454b93390c92010c55243898c26183c3a1862704250e160f481e320de0682197cd7b0bea2e62183c7f304ca0cbc6da82ac841b52842df418586220ab201ac4f70ebd00c63fc87fb006200d47158bb5005d05465f18a6a82732194547412b866622ca052cb130289024e0f1811a810728fc2c28a40806b1fe40178405006a17ac01887f9005e1fec04187910f3233dc42d873d0aea054409c4083905a00ba01ec30d034100d601a87fb0ff200bc049808304b600f45348a09080a446a041c7fb00621fe44d9802e807b1fec04180310e9e00d405287f9005e04ac5468939152a305454c862b007a2c54548403d8ff600c43fc802f080a1cc44168791007a529a095ccc719d6283a052ca0b14f6331c5334093806a024c3fc802f080a00c410680830ff600c43a787f9005e33ac6638a6a81332c9c16f889681271fec01880830ff200bc5348093152238b45ea86f481272a3453d874f08c20c1c60a89bf153100d604987f9030a122c01a87f9169a) (ReplayFast.packedGroup 6 0x6ae5548d091c1105ae00f8a9f00422a9c0d5816b1c1106ae0188aa50ffa2a3400f8a9f0d86295c05c84d1148228a411a899d041105ae3d984c68043000c01081ab1c5605ac5548003153a10143b28761104615148a683bb0b4e17446938a0e835705ac0108aa921be1d820b5c02105420b0452b8aa910460eec6fb402182d629043fe8a8d0356295c105821513321294010420baaaa206a0d5c2c1234505ae40d80b914ae20d4704401f82d6007c52b80b9148206ac11e87fd151a082c5518941133228a2105c003153a1bbc229847b19ba29aa00fc01f041505ae00f816b14ae082e6b989b90776068c18a807b0f7e2e7c62c8a4082d72aa41058aa702d608f45ce95ec8417000c54e8965000a29046d88bf908220a5c30a8aa312823ddc51441b78f0e262a0d5c031154a1c245fa870d191228a43758a9e8043283c4ce8a2880070084001418380ca0f4477480e506b21fd419f83410b3e16742308455032a0c3421b88bd064e08ba09dc5990dfd04de3bf813680072aa449c8002826f11844d1859b0a32164a010c7fd0041033e0ef810f026d00860c18a4102762a9c01085072bd9008609d8aa716ce2aa40678021151a000c4b290f121d2355c43890e4830702e452b813b154e060c2839264830700840018a8d019e0cec89d91f31eb243a409d8aa70d2e25940dc88b703da10d443890f1108504ee0188aa50042000c4b28bec819f000c09d8aa71682000c0188aa50e26060c09d80cf154d060e09d8aa7000600845468c5108a62f7c52086ef0436090c85e8a28827704ec4268405155105ae05c8a4082773a740108003151a164409d83bb07ae0f541e183d3084e295c5208b650042000c1fb8c510ed6310455080d31ae60ecc1d880a708a6000c4b2877b0f022a7c0dc821311ca1b9c377875f0e120a3410d8791145209dc3ea827d06021a4c25a8d6482772064067c003004216445b240b18c36167a02ec7750ee60682001caa30db22a8c0018a4100ba101401085910d2e25948f6882d176a2e0405883d5019e16c46ab8d930cf22cc4181911a819f00842c88aa30006290402e840523da02c41ea8b81176a209c34b8965151a275c60081a1037224444678669010e3622058c431085e20648e98b6b0e1d017602e8a6b00622a940108965180e2a341e28cc909261c6410594a114521b0c4a08a9e80bb2aa442980210aea301c54683c5095a0084058869712ca1adc35e85ed03b6283c6f38e5318ae035c2df91010276125c37d8ccb068a00dc189891510f619ac027825b00b900ee1fc83bd06763ba48468d4706aa004c1d080dd036e05ac3fb88b10b020c42001caa30db20f4c19d80210b222f7c31f863d210632642ca82df00062cfa010c69712ca0084520803b019e2a9a01dc1ab108500860d58aa900422a8c01d8a5717fa2d9c553403b83062a7c0108aa303562aa401d893a8307008455181ab15522d9c33f8b7d154d00860d58b6d00422a7c0c18a6b00622a944b28c07151a124c10589411451008655381ab1552214c058869712ca1b540108a5716d21c2c3ed83f7058d00860188aa5030629ac39181ab1552214c0588965180e2a3436193e709261e446a6820d108e109420d84190a4600823dfd19d08fa1bbc1b085ae8e73172c95144d58e3211a2137c04901d506ae49c8aa30db200c4552818314d61c6453e818314d62a8c13781ab080a2b544b286b3148220b43c8873907aa0eec5c087bf153e13543c281a104261f9c84e8369151a086c6ab894b052e00dc6da47e781fe01f47048573012a13dc57285208f7f2a8c01889650daa1eec07f807d1282141c5148d0b13551eee1b483650486340239cc4050d2e259440c870ba3a61c2a0d5c4050d2e259452b81ab06863e1c385426f84de0b34202869712ca1c2e56a8519090109be018882714fa06ac40c83bb07a62904137873909a909be122894124ad06ae5b48a56830729f4058896504de2a8c0c18aa703562aa420286b317fe20b45208aa10f2202c40c18aa70aea177c17e86b903b610c41e18e0914ad06ae05881aa84df24e4554826f0ffa2a343858a57017212945209589141d1c2e3c887931542177c704876105720972137caa900622a944b2870b04de28a4132867e8e1700c455287131af62aa425689650dfe320438082630cfe4cdc24c84250fee0cec1a38a410bea0c4cac4887b141e013ca728c468cff1ff4546425d84ba2f4226ac03109aa2a9233cca8d12ca0f148f68bda85fb097442d40b18fce02c4520869712ca2d9c553883d019f41fc8418bdf0332146416f848081631c2c5d887bf0f762db455381f70e1620f453e8031154a19fc5d88679151a1eec323896514ae433c55080b114d61c646ac84930d963f4c64d87030f4a033a058c8530aea02c417e919d18ed20f65d882f10cf22a3432389651f72316c08c883d068a16b20fbc3f903ed1c2e4b28031154a191c33c8a8d154626ec53587290b833f4c24990050b821e6c38549bb954626ec553877b153e40244dd8a7d154e00c45528965154619e45f6c105151926ee5e6884396ce2aa241dcca301e119e633c87e7979a2aa2357c7e70d5e1fa20fbc3430786351c711839f04a207da3dfc64707ee210c72447bb90762f345548bb10f761efc5518aa1103626ea41dc79110762fb45544c198b121fda18ad5c50629)) (q (ReplayFast.packedGroup 6 0xc4b28a7d0ace47b440c83bb07aa0b74069836506d2090c1c7812d03fa166c28b81a10426227c07380bb016e1ff4344910115190b760018a9d0ffa0d22163c4b914d609be2f38fc2835f01a45208003153a25940d78a5710460eec0078507048f0d0c1fc91d5073e0e84218842f059e02fc1c241af80d206ba09dc8e305c9007e137801f14fa00c45528003153a04ec50781eb00d229045548965154e159c8f691df0ef62064123806b1202028416e84610e463c42137c003153a04ec50781eb00d2290441183bb07c610c41fc8a5684d71fc436d413b8d8604ea123c5070f0a1df45538aa3001e30fa09dcaa9003e04ec0fec7fd0e9d04ee00f8003153a29f409d812d00d2290455489651c7a1fdc1a18983068a295c123840104d607f40f491690c6e534c354845b06261a4a135c7870efe2a9c5d48aa2848f38f421891d303d207f610988c9113e2f9209dc069003e04ec0acc12d000629f44b28d0f07aa0f5c3c28213113e05642cd8df30b450566520812d0ef6000c54e824714520e041ea896507ae1e1403589010426227c0d08aa3102a114c230845b14d60284028874103b609ac0fe800701ce0d242ed8159093e136a135c7850bd21b5c135859c848f0f544b283d70f0a01ac480821310fa00c45528003153a1c9404b821f0909025e39380a1009a10b413e401f80d2290400f8031154a091c514896518424b9c53584b91519007e0018a9d012e2a9c1238a29003e01a4520859112ca283c0f591df04de206460684310c7618e418f82130372227c075804904e229ac17e85cd151a0dfc605426f812e2a9c0018a9d048e28a4034859112ca0f5c40b81eb23be1dec62e95fd0d52084c0358529113e24041378562848f025c553859100622a940348a4100062a744b2870d0d86091c3bd877110321e1c3c283bb07ae084c0d0806b113e249c4808293141e07ac62e80eb0d52028429484b31caa1ec45cc429381fa4f92123c0691482025c5538003153a09b4554863b0c72091c22982930b5e034c07e8a0f03d604f48ef8024848f1dec3c382468527000c01884ad08a650c2123c96500062a7431d86390372233c0188aa50e1a1b0c13686e3102e086c8ad899d09f5007e36a8097003e1f6a04bc6c300d2025c1a18a57035f2e84520409780622a945548069148230f455186d5012e000c54e89650ed22a8400f81af1742295a0d7c7f707f2351c8ea80c3035e1b8c21f90e30efa1dfc0f483850b660e9c103830c835f475406181091a8e0fe42c8821b03fe0a4c21c830d048e16cc0d781e917b10a4e04a83691e060342123c00d112906be0618587111604642da83130b660b942ab8cc482a3134c23240bd90460eec7e54069835e2a9c0188aa500062a74554896500d230f455187130f261dbc3b4876d193a0cec59b844525ba4f846bd8151018602f4601835508060f4421384170fa9054618688bd034208bc05cc3d1193101a60d7806914d604ec5538823067602e452b8aa724c6141c4b2835302a2107453e415185be3ba40d089b30d86088c0a8420b8df616fa0a8c5e90fed01a6034813b8776208c553406980622a940018a9d0e322a845538aa90276054403485190ab2145c8ed8cbf0d4212fc25b81e3092614c433689131236241444082410096004418f842f04ee0c14114907d0f1104ee0188aa500062a7438c84ad12ca21fc0f483f7086e0c7417b820b1546157c5d783970d5207040cc83550fe60cfc1a0813a84171ecc42588470fd60a4c7ba415180622a940018a9d15422a9c05c8a5715522594123820b15461ecc42583a902a2211a105c20b2c0226ca123c031154a000c54e8aa71552259440d884b154658042af822100d606e4491890f16b61e3c32288991fae31fa0d7c031154a000c54e8aa912ca0f4c1b681af17be18ec31c8719048e1e0c3bd855f03722d6c83e8c9906562d220a8d0cf02a1091e0188aa5035e1c640018a9d17be18e431d896520fe0b7c109806b034226ac3fe88f90d86088c370841f151905460188aa50e3212b44b286470d162a340a88fd309261fc43fa85890e060d4c00982df007906be1638aa1003e02e452b8a6b048e000c54e82c7154229ac6dc896517be18e454f878700d623e411088d5042623940d0877b1546007c0d786c3078a28a49688741141e179c4ec82230dc2107c546868d13d5107e445912f0fee10661a08310878b2a7c535859104523d8c4ec84650b9a135a123c34d08f6102c3778247288e270a0d7c031154a2fd438681af14510db60018a9d12ca36e43bc839d117e227c2e787710d962a7c16383d30062000c19d8c9921060db43fb42c7902a000c2b38bde823b047432b82e4823b047441542858e021c14366849a84171184361870d0abe3114114822b04460a1425f896f0bca4b8a104c66d046e245a0d5c76d03410556053875e8043034c07e9121141d007e0108155003e20e440d4155954e008400f8209153e05540d58a5682ab008400f83f702aa0d0c5208b1306f208f451487fd133a1f12104c031154a008400f83f70d86082452b815514821ff4546834309a20de451487c5046a2672104c021003e06ae16093bb0f7a1d82010c01f07ee2aa4010946d105905ae0018c8c8043107c00fc003153a00c45528965003e2a7c0108aa702d62aa45fc81ab14ae1e1c6d88fff1315) (q (ReplayFast.packedGroup 6 0x125c51094a1164905f604f885307ee03b458f881b010615d43fe804305322a6448f817d16262bcc51391851baa2ec214cc09f10a60fdc0768b1f1036020c3fe80430006161414c835b062a177c6ba862b184d0c562ba885306290d6e2ba88530bda0c5635b8d3917610a6e3a0829a85330d0c5b48e391579067e3a080510bda469a041c7fd010505f65b48a98810700c40218003104e020c1f78a971576161471c412991860c34168894a810704a484b817d028216144088a9914aa5624002808282fb1fcc39b86c312da052e59a88608283050472e8c1314a1050648f87f6825304a43fa8585153229541e188190c0e0e82094c12912da0a6452d8a910cb60d0c43041298d861fdc3ee891f06860dc46648a5081db00c43d988530ffa027c04e867d0ada2ddc35b86bd01da04a40fa85f9242e01e42d792311fea1cb2094c7b310a619f45bb8141029638243af815509fa0342076c09d0bda04a40fa95d3242e067c06884fd093a1532053c33b10c21cdc3fb409f814e214c3d9875f28f2010c975856d229a027c65a801508363cba04fc0a710a61ecca3c92eb0ada1d7c02185730a061ff401c85b5108e191c355809f09a21cd4413881126562f8c9bc40a782fa51e415f87b30ebe029c20d80150a7220e497540a7806205f436c94790f6638243af80a70ffa03b437386ef0e661cd402b83b507660d6c1f08361216a0ea42f940ed82fa1b6461e94790f6638243af80a70ffa010c00193d90a3a0c541d980ed0776034408486db103216ec55946db987a1ff402180030ace210466c85851c5e33244d746d9987a1ff43d9875f09c21b540218003104e1d343e586d91022159c305940f1a5e38cc5ba859a8db300c4a3c87b302fa38243af80a7187a1ff466c81590bf620e42d383b313de14748ce467f99864de20bec7b30ebe51e4021817d0e66027e374809f0dcd05f63d9875f28f2451c0be87350f661d7c3fe914709c251e4975884b0cfe010c001868d0c161614a0d8a988d1b010c00188410b0a53343128be314d919fe02180031a5e19fc345d31716d238da33fc6251ea519e65ba92e88cdb00c40218003152e16142458acf1c4a182a335c03126d919a601890308c37010c0018a890ace40f230ac87301a10cbe07b832e82ab05543b0460f81da03422f7c7b1048224c22ddd117153116d642989ce8b27317450d458f95324d3c2dd45578b36167407088c88a972b4c50e92e7149e0cec7838ecf14391516018885d0a7914fe02180028a1707a42f743898712188c3074215a1de10d45c089d313ed05ce10a817289f700dc10942ab85562e1a271c33b1109136e6598a8e89af10f428544d38a9614fc35c44d195ca169a263cc91221d127e5138a6917922a52242c54d00291116013802906b110b6438843717b20f3c1744387870e2982017c02f15a1109e27384e30079107e3b98212883b00a43e5822b044608a471c857f0e86162c2c688d106260ccc450841d14ca0ef48ad835503d607a4074441d8c9a20ac3d689fa878b20ec2d543bf9dc61a8c0d0819907a20d52034c6a1198a01a21d4ce090ec21efc3af80a707650e160dc91c286ff4724109436d8f0204ca181c2971cc904765ef863b0c721de435981b91b66101c08e41598ec2336400fc75f228e4baa001c01f02b22904001837285b317d41a08c188007007c0018bb4835f145c43b400380622a940d7870d00062a7400f8159148236cc8578bf905ca194c16c8007001641b46b5858e85b3000c54e801f0ca600c455281af0e1a1b0c0ac8a411b6642bc5fc82e5052e259416c830310fe20b40d086fd2bfa0cec60194a10187030c1f94303880a007a16cc70d0d8643548e9822b068220a4371831308762e620d7c01f177a000c54e801f035e194c0ac8a411b6642bc5fc82ad11520a5c46688bd10521e6419d837318062c4c89d8261065208bc21a835703d63b5a0d7cbb5003d05ae6868ee30341056600f840500062a7400f8db302b2283c0d7882f105a2e0416c816b154d0b660018a9d03d6007c4b2918107aa10d417c91db101105ae0018a9d03d60d3440a843508620be44c682d9119a235c47d83dd00ce065c0cd86a90fa22fac2b14159835e295c1a6801f00622a940018a9d025a10140ac881507c605ac1498a291b662caa0b5c1af003e000c54e896514fa36cc5da8bb9105a2e040b582730b3a18dc34d86330dea2c42139c30311360d24073819704e50d2605d8ae28607229414b8ed706060df20b5c7f502d50b762ce8d1302d7160c1f94159803e10141a68003153a2594553816b069229f42b38c011b062b540ac881907aa2ed45c082dc8693007c20292e702d50b764c38809237e26aa0accaa70006159c0ac881885a70ffc387842d115e06e41678f7a835f007c0018a9d176a2bc40d78d8307fe259416981eb1fd210d41df83c1131a476c0d042d3803e000c54e83ff16f62bc40d78d83058f2e041a182d3000e0fca0d7c01f07fe20bc0018a9d00420f041df83ff12ca196434d8af1086a2634034c519034100861ff8b0e803f007c0d78aa700062a744b283c3048e14645b4401f85ba01a45208aa900062a743fe8a8d004201a4520801f153e0b745548a570ffa2a34163919d08fa16ba163c031154a25941b28369048628a4163838e85bb06bc553803100d2290400f8a9f1552) (ReplayFast.packedGroup 6 0x122a3a7c031136d1d2e01889de804700c401143ef80620fba054c0310151045601881148e9300c49ba47458062554a396c0312b351c9e018931a8e4b00c474a470b8062495a37ac03128411bae0188d5e871f00c41c746ab80622172346c031146519e60188ab08c3700c44bc45fb8062218a2fbc0310bed17e60188ac2871b00c41c645f380622b222ddc03110bd164e0188ace8ad700c453a4567806217ea284c031152d13ee01885f889af00c4543449d8062292a227c0311431111e01887fe87eb00c43a5434f80621d1219cc03115750c560188748852700c456b423b9a9a296a106c2352a4d07de0188ab1159e2a1c31a8083005e07dc323864d000608343c88b9504764fc2106c1f700622ac4041802f0c9a000c3238acf150e18d45b4893f070d07de041809f976a00ba041c74d0f961ecc04f8083187a1ff4106829307ea209c40880430ace000c3e581fb03ee2acc54c8a89062a1aac3a08051067107ee015895d18a225820fbc1fb14fe29ec6ce81f7150107ee0fd8aab151e1c34361881918a21fdc1e183d707aa116c23181a1167a22b447884eb053107ee0fd8e4d0c962c5440c859b07ae0f54231834f070a32fa1fac0310086159c00187cb15622b3c2458a87006225e40fd42938526010c0018827248e2d841fa8ab3157a2a646978a890c3628d459c8ce5166a27f48b48f47092e1afa1fad24716c2159c3a683f50cf22a021fad2470ace20641ea83d716c22da440887850d8606843fb88ad19c20a66305861103764192106c7fd187a020c04f87b30086000c3a687cb041a10e49ec875f09c2113c1498299108216141fa86250c6218bc6f489690d861fdc3c384fa87eb010c42080030f9625f418a85090d561d041fa42998086000c14c8a991a5e111a14cc2990086000c7268a91088f161430542998086000c413874d0e1a1b0c40c83d707aa2d8402c8785125e084c01b85ba85271d7c270866c841b00c43fe8c3d0106027c3d980430f96083414982990086000c3a69247088e2d841c88e09016a12742b58ab3157a2a6469793bf0d461b0c2c2860b0c1a1b8c0f484d68ad720645ef93c9147e290c70581f6893b010c001874d1082127459a856b0a110a4e10680430006027c0418c3d0ffa16443d988270f960a4c2f9868d0b26210424e8b350ad5164e5ef85928d1b1aac54c45f380622ac4567848b1432389462e4293806208340218083187a0a4c14ccacf2aa6389440c4293841a010c001809f010630f43fe87b30f960a4c4208585166a12742b58ab31a5e0a622b5c04300061614413874d0c4a18c43178de9076a1e1c4b4870d0d8641b47048213034202d4188892701d91276526862514850a4e10680430006020c61e87fd0f660a4c02885e70ebe1d0424e851d13b9127628192210ad50a4e18a8bdf147e290c6618a3a841b010c001809f010630f43fe87b30f9612742f9820d01fa3084149899d212e0eec10d868d10320c56a1f83148d1b010c34685af1c9a114c5a1420d8086000c3d98083187a027c3fe87cb0be60d342c888270b2621042c286ab0c4a37a44b48a110e1a1b0c3fb8b3d0b7a044c1a3820d068a1b6e24b86d98bea02cc200837c8d57010c00185851a5e42022c9c6ab156634bc2c946ab8e9a1aac4b48aab151e284438686c30b0a20645b483d707aa29643c281a1167a16f470488ad11e2249c05a816901da1af627586108d571aac4b08a910e6e283438681eb18ba2064afe864f0c960f5c1ea821303421aa444f8297070a03ac259c4b31ca91aae3248c5d1292284c33ec6c303ed17ce0188ab1152e17cc65e8a188be700c45588c21198629d224ec0310086000c2c8849d15622b3c55d8a97091628cc712803112f217cc3c287871d2219f424b8ce48cfb084c47285850dda2f8c2328f628be716147a3860c893b010c00188270e9a491c5b0849d1082161459a85090c4a18c43178de914561b0c3c387f700b2084c49780ed0be60d2c05a8e0914b103b624b80ed266d17ce18886bf1ff2021c3d84509966a16145598abd146a189c3118ce5222e1b0c24b87f701821afc0de91d310ed12769238b610086000c24e8ab3157a2a646978a350d461b0c2c28ce5167a445cadc86a103d2182c3068497017e142435f449d8062010c0018819077617cc24e8e09012a26f224ed3170d1612722f9cc2f2bd21d822ddc70d0fee44f43a185b584c235ec6a685330f6115b62c6857f06763264111874311a2456c0f481eb110913f68e98e40893b31742fe44479cbe0ed602180031aa62d1c52c844714850d6e3fb8b051626163418690c2862b2acc6728a9885332d7c8b78abd152237a468688690c1614345f18b35070a1a820fbc7850361050666a8abc81db39543d840838f66027c429829901da16d46fd814114c60fe404189990aea375451a4141828200c43d9809f10a60a6407685b51bf629841fc80831bb23a520a0c7b3013e1ff407685b50e9a214c6fd82f10086000c41387cb03ee255452a8a5b0b0a1b0c38681410aea3754510825b19021e1c6a685330f620164497429990a6206a0bec6c70d9207e2076c7b3013e214c1fb80ed163e206c041857502fa1c243f2417d8f66027c42983f701da2c7c40d80830aea1ff4021800302fa25545318a5514b616143618ad50fee0d141a387870f0a06843f2830d0e82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225e2fc86cb0dca00bc29f80c5230e135a44ac6e50ffa00ba442c735178d22066538180889b1cd45e386190302113430b46e58062209c095466d8c36165a062c0c5005e17e44ab80c50e910ed60c08002818b1ff429f80c5089e19e465e8508818b031426b83b5067217e41f7833b068a0d1c24e870701fa2e842c986690ef23364336802f0b7615dc89b884c8aef11f485586e5048a15da336c5930cf2186c29f87fd09163434213866c8c1b0cec12d849d12821a32062c0c50f9904ae3a4882c818b1ff433c848b109a00bc29f86210fea17e4306860b22d22ce427383ef018a186c1c8812a909b14245dc867883571dbc0d54173876e4b4c0b947d39b662e0417243b5876a1f3601785f90e92255a340c6850d0200523ddc63712891a7e5bd85088d3b185ca6380028c273b4469894710c3117de768851d1fea53a430c95ed1c36068c69e45118bce2e1226cc1e903c60ba225ec39f074e1a1c0b282e489373e5c0b18510876b1b543358c3d03bb17e42f98769067106d65089117141905763158d68818f213450d40af95323ee454440878c460572023c49d008e2914386808701062924057879b076a2e62057c0c703ba06d45218087010629240238a45093a02bc40a870d1c16254429f877d0efe126c0f481b9044223740f181e90fea0b9426795b10faa0f7434f869d2419126e8aa80ae818f07740da8a43010e020c5248047148a12743868951064a0c843be87cf0fa6142c97e8b9909360ab445f8347016610ec063449b836a290c29f864f0d4d1266324823e87fb1e743cd82970efe1f3403443b589322e4a0eec0471c1607721d1c49b11d623bc189825f04810d6e2af8baf0c021aa2183c7f70b1a15fc582870d06ee098418688e1060e1b8c3be85b308ca07a431390d8860f0ddc130912d06b507763fb83070a7d06d65b380af810e020c524804720c5021e023931d187a1a3c526405b87fa05941d183a1085e10c416782a90fea0d2c0ee81b5084e184a023c49d12a214fc36a80470f96020c52380af14720ed434b8c3d149a354c25e8a3d19b228ec38c88190c5e18c43bc839d0372239446788fd010e28142a7856508d2004402484d900b50046365801125e9153e36587a51689021e46788b70d2e04b44cc915b03da021c26cc329036512f65268d53202614fa1dacc3d076a2932057c0470106291c3658c3d149a1ddc3bc80af147a020c52386cb0a7e12743fe8a3f19b2161451d835f8e323972057c3910a7e15fc31587fd147e332c628859d068e0d148738754808f011c52680af093a29243dd895106be28f40828b9286bf14fc5c9849d12a24cdc13288db143e102c51d4047808e2d9c52140af808e290c5b38a4d015e29243ce879b12a214fc3fe8a3f0cbe0b943e787830f0206e41eb8b23103102be5c980af1a461e440238a430ec20d7c51e853f0716114c628862b16ce29321c5c6e70dde1cec4d0435f88f6102c5cd40af947614fc3fe8ce7147d028e2af907d0faa0c8405784910146193c156887d06be142c0f585172c650d7e35491db02bb189c43840af8abe1f54190954920fa12f425b851722662ebc354864f0c96189c02d40a38abe1a9c743850a808f14fc0238a3b19862e4a023c15d0f76292405180af143e011c63040af8a7e2204028873b140a07ac3fe8697147e02ac6728c790d4d028e0ae80470d2e02bc0288a0503d604f406987fd014617da0aec53f11020d7c057873b0ffa1a5c51f80ab19ca0e2c2448a3d09b2179c2a78bf7140902be3dd8a490d2e12b436a89510a7e287c1938885147e02ac6729117166a125c44a85e7140a07ac93f8c0d0b7a31740f3810d0d4e3b8c4bf815d0c4a02bc3ac4895947e161434b80ab147a17dc3108e75189a166c8b48d3f025a3d5c73d48858bb6207a1afc53f110222143dd8a49143e0c9c50f835f0ddd221629f873b1e9a28f41c58b929103114c23d8c11147921a608b831290c743b400a48618d9a236a183c5851725046608c83068e23144c3ea468f810602120f9c1f30d7105f63f8817c895f1924257410186760402005c7110015000619f800085331fd414c45ff8fe626d2088c1df022105567048154803717fc00d401d8bfe0072281c5ff0a0518762ff868e8007187400146178c2e000a30cc619000506060c0800282ef05dc001417982f2000a0bfc17f000513d627a80028d0b1a1400146758cea000a338c671000519be337800289ff13fc00146818d02000a278c4f100051406280800289f313e4001485f8f960a4a42ec029169105f63f9817c895f18842574755804e269a0c7c62b1b7d05b619e816c818f1b0c063400b8016063a000c0010ea9022e0458354814b1fcc05243c9879217ca2d6c62b12550cd640a8334847708ec1c34183823216b202fc05f0305044632f8110909b358c2c946b18d621272378c7d1183901c62ef807083fb1cd43784043808607f2287c50f1b1d211e3978ee09087009c4f34841805224b241ec02b119120ee0148896865700a41954839813635da41ac5e313510e961d28508904b12b484b47ff8e1a00ba264c4c90cf11fae41286788fcf524c2c947dba326164a3e8ce0f005d1f165a8861a8f7b2b6426b47bb95b6127230fc61f00050bce10382f28c1f0104307403180624da23d9c0310f751e260188ba28bab00c42ea448b8062) (ReplayFast.packedGroup 6 0x3c39880bf049e018c61e811525ce2d9c1f181290ab6123c1fc8a54891f0fe4269412990460eec1f1800f0e6202fc0318c3d049e2d9c247874d022a4b9c29f8507085e10c424d896114d22a445478a9514aa247c0f48e291b320c941d0839f0342059c094449b90460eec0078731017e093c0318c3d16ce0f8c247853f0a0e126c67293471cd214fc97386490b0a03f43968ff5237a265462544d38a7e19244aa8a5f0b82294224dc585085e25a45558a59155e0c941a180770fee0e840b1817c891f4b9c81593e30a7e16141a193450fed07465558a5905462ab20d5cab507fe2962031c823001e02fc97384d30e62141c1f183bb101a06ac40d85fb00c60bd42178981157e299454d8ab5068601dc1cf858512de126c3fb82cf02f9018e27c86170006074403141ab90460f8c40680bf25ce134c39889a71046003c05f84d301fa1cc428383e3077606ac24785af0bee185c323880d12fe2ed44c0824714c9134eac480be8407080c41d44bd8aa6192c35342d3a81e10bc21882d325822872169c82f105a2e0401682f9106607ac0f482d3140d123e30984d30b55108656683ff14bd07d621781f508610fae5068075143907d60ef893e836b49dc53c8a9b091e196c6d4413996aa2b3205fc823001e1cc428383e3077602fc29f8c3d03ea1084829813907d6156a09cc4bd0272503c2178431064a07ac0f181e927ba28340da817d0fba1614a4844bda83e2aba210c82307c602fc61e83bb001e1cc40fa842105424fa42ad940f0a7e07ac21b840307f229446608baf0c96021a210c1150a0e1ff42104129840e04a2210d40f0272107c734842f08620c940f5850b226628247c18a0c87d70fe44e142a187f2297a0facb67017f07d441183e3101a0eec15080bf13ba2ad205fc80d16ba2ed45c082b5281e29643318e670686108405f82a9960a02ca150c1f50552206c2fd8823001e0f8c40683bb09f2185c001864703a205843b182a129be2ed44ee43e9a72610c20fac82307d60fa4038882305521ab45b6800f0e62141c1f583e3097a427416b81f4897b203420f940f2bc220b45c080750f221e8452a891f0ec20a8425e46ad801e0f8c27c869d0d590aa64e7882307c6203439883bb13ae0aa4693879693af208c1f1800f139e141c1dd940f101a21944eb89dd9a4e28724ebcbb5105a196420a842f086207a416946138c2616aa4e7cb6d10460f8c406873128964aea356c6ad1035273688b810901a205845d649c3940e32f452a43078d860d0c1fc8306937b339464e8a929377454c415864d151d26de3868abe936b000c7688618936702cc1bb49af8b0a0bd432e90fc8e8f2a3c4b787468c271a7430985a69353106c00e49a785ea2b1c55f8a9b14ca1614151497f905e2ad24bcc0b31a9921964328ab485530aa455a496f8c92193454d496594de330c548494b99d60e9a20fcfeb14bd0e9e549925d15290bd65ae8075151d094e17a841f0e86094c3b989db06510aa6406894b12d22aac5568a590d8a0d0c5da8bbd0fee198c33086090f560e9c15682a90e85252e4068b5c926720345ae886599a22ef2127c0fd049d1cc600783e308fa1cc42d744d389f21a720fac5cb0b4e1fec7fa875f126654140fa84d28f2f28445ae8a1c8ec72e543b1424f88ee093a29bc3e910c906aeac486ea82df1b0c3cd8b4481b32b3453c8ac70b0a10040b780d90f2e139432d848f0aaa14da0b7c1c102dd03662c2898105ca0a5c19d8e051d320c4c0d583d101b20d5249fc1e510e124ee3568ec70006186428e92ce8d5b16ac2d786ad0a3a185a498c993125b193c17243af88020eba495c87f1631249e11c870a923701f49a985aa922f55e41d08a54922b3fd42d746458c8a089c486491389fe185a488ce751565243e27c876491e33a64317858d0c0e084c18882a9074d23ae46f8e090301238e041803891bf14043af48dd89f24dfa46bcd7b117a1b3418848bd9af61c0437f82630b312296a8f80150cea185a44ac7a1139922463af920f09f201f242dd2d5178e0cb241bc27f0f9b355c17245db8bb622423a7c07d02f21862338c4ff0ce2185a38bd2a301f64272336c4f90c2d071e0e382e1042519ae38b87130d191836a888acc87df0c340d5432d83021862171c9410aea237a0eed18910dd031626e8549234d00e601c853f0f9900e606285f90072164c0ee88950be5077601c83ef0b250756171832d039d00e601c802f03ba135c2fc861b03aa18348f685ce8c1b1eac4c841d5825600ba01cc5f90cd2021406288530ffa14240ea8791007215ac306868d128222f424e460d892616dc38e85fe83ab19a406288530ffa14240ee80850bf21e2419d849d12821a3419d849d0c1a1b2c9c481d50e1215acaea883687df2db406241dd8cda22940ee866b0ad603143a783ef12821a3446b823d2b12113c9bd85090b963d1442d48d792821c2c1ef83e1173d1d3e33680c503ba2294335874e91932664346474f92821a3412d88c90a7e1ff428485852b121d3a464c74906ed19b62fc80c5114a2db42c9849d0cda00bc45ec53f06761ff42db8508915b1cd484a48a5818a17e433485f30b2622565b3802f0e9244c20eec1dd018919ae062889503bb19ac5b681dc912b402406246e585ae16ba062c5f90d961b94017853f018a22547da850891330d941b48243071d)) (q (ReplayFast.packedGroup 6 0x15401e905324c901560098055157e2ad401e80d912de2a6c2c2824f2c2d036654d8013156a26040318a4f0b22205406c824f143a07ac19d811321aa303c0a6405580aa33a4009803d02da414c93185cd10ca206c2fd891b0572483c6788b9480130024221875680ab00f400980630252093c0b685cd1f4a01542d5416d807a004c06c8bb48253206c2fd80df9046093493140d980c6208c93184770fbd00f60318013007a05b40948a4f1866299455f8023156a0ef41aa8bf321aa107455a8981149e164440a81a501b2287432381eb01be0532094c12902da018c00981ab976a19344b494511556296452181ab077a0e84834843102ce182438785dd1c9506967678e8b1fea1a720b6c03d00c6004c40a816d034a293c2a581e7156a29e40f584bd00461f2c55f89810676435489e95fd04a60efc297868884a7193caf282e483cf0694009803d102a152c0b68063149e2ad453c8abf0eea07ac25e89810676094c0f38e87077e06e434483af021e0a7a129cabf0d8a2ad419d87f714f21dd40f584bd00461f2c4c086090c0232fc2ac8253075e06e406f87b884a71b1419d87f70eea10d443f825322d906960b681a500260aa66748678834b0694009816d007a018c15485d105ea20ac3c88e0907890bd62e8864d15ea198433189691556290c412833b0d8642bc64a87f7055a0bb6111874285532ed40318013281e05b432686610cc62844521867302160cec1548372853f10d46cc8296834b06945da41d9a3be06820d2c01302da1934432416d807a018c0098591102a036432386850d0205b40948ac7149e26042a58abf156a31740f58775029a3f440cd8c5482db206c15f85fb0ec6053e27c9264829b1a8c7718644825300f40318bcd01b103c619d80bc81b30c2430c86170ba2126a01ec063002604e401e80d901e2293c6198a65157e2ad41de841d1a5503c606c803d0026203417a40d9807a004c03180f101b2293c4c08c3314ca2b1c55f8ab515360ef43628eed1f961fdc1aa89891fea16245f9861704461dcc3238fd102d903c601e81390026018c40d8823077604a41f68d3d05ce0bb41f585af0b4e034c2b3814d029e1d843eb829f18623c141ac8a3881b300f407880d90b5d03c603180130c2616945da80ab2ade0cf405e403d8272004c031803d1046498c1f3824d0c3a03c455a8a7919862a6a078c24d05ea26ec1fb87911c1200d407885ab0b5e159c7fa851f1bf20afc1d684a701a2153443140f19c1203c42b381a51d8e47c481d85a703b23fd428f8df9057e129c242424d89f2000c060c8eb02fe2e5201ec01300c609345278981158e2afc55a8a7915361b143ba803d12de3a1c88b85851f6a3f4c060906d0622084c1e88fd118a900f61268ac700c6293c0098abf14f21dd454d8ab51302164441183bb24c6141c62a80d30b5616bc2b38ff5025a185c00086471fa63f447ab803c869f33a4536424d802606a6202948c831326ec17a8829176904e600986ea825306a40d185af1fea000a07dcb4d0271004e5b38b6d0252004c0c4824d1d9e3e9423680f101f6414c03e824f056e1d943b08b2d0a0619bc30c950527a109360c4824d02510626009806307ca04a400980630312093c787838c8313004c094812d00c61a5c5248caf147e43c494b851101a6208c1dd92630862378c78791bf03120e82127c51124c904a65b680130bc6018c0948ecf1d1603ec1a78823049e353c1f682e707d60e4c3b28b2d0a0615e433786b91e8218621f5cff50ec90d3e0098129025a2054abe854a866f19bc18441298026178c031834f10460eec6568f0f02520cdc52741298026178c094834f195a018c4118d4f0726178c94b891b2c3603c21a7c01300c60d3c1f2ca4f06760e362f18f08869f04a400985e3025a093c4068bb5105a191c18480750cc60b1c52a43099fee185a127c82324c6178c1e282c1126904a600985e300c604a41278a4f13022b345638a9b06763d64656880d0c2629947da8989180606d41de86d3022e0a9a127ccad1296184a094d2bb0026178c4a585a701b33fd45e686168027004c2ef80d910b215d483886c1034e307a06cc0130bbe018c094909d01a60364787824f149e462c532424f9e1e2ef479a8355077a515a126cfcf20a64aec93295c28253004c2ef8063049a04a4af0424d80c6004c2ef8129101a49c420f41298b56036641181a907ca345c12e40559d8e26d2009cb6d02520364009909d0b96169c02a88231e8a11f40d4807d05ce1d94596850280ab034c02a8063071a208c1dd81a91a2e09341a7830918aa207a009c0d90252018ca0788230776093c5278a1d14f22b3454d848720ba044c19d81b506f6417c1d780130625093e1dd8063049e3c3c4068bbd00ea1e447c58a54849f503c1dd92630a0e10141f58139170207d206cc12900c6093c06c909d0b96034c2d3847d10460eec9318f0f101a0d54a258a4e81b3018c4a58a4f15360364243424f8252018c127909d01a6473c98e424f9296293c55f8ac715361b148e3412980c6093c0948823091e57845da8bbd0c8e1e4430c876103460b9c1f6449b9d8e2452094c063049e208c1dd848f101a206c24d8161122e2034af0841f226204a224dc619136a4b3a247d2631276206a127d09d0cde3b1c30c4129948e28548da8ac6817f06e41d740639046) (ReplayFast.packedGroup 6 0x19bc30b861902fe208c93184f1002a092ca25956305e21b2c6d781c11065018e01c8ba10026018c5278a9b14f22b345458811158e260402f833b17de38144c4876d0ede07e2031c08700c61ca492e8a70810f004c5d0869700c602940438a4714e22a4c6ab91bf21b608dc45d8d5700be25c42028bb5180647cc2dc925b203a10b2043c3a70026018c5c8882307762e8405290db0afa312489881c1195e0cec2798e051312021c1aa40a58d6a2ef2031c01317422b0454a8a85270a09fc031408785ca037418940639aae25d452485c5067613cc70281171312061202ac037055900f655b8abf24ba2ae2009c03d00aa02ac61e801308f61bbc10d85f308161a34193847b015242ea009c055002602ac3fe856b029a14fa02ac0630156011c01e80bd00aa11ec61e86ef081602a410d8bf320a9015605e80630156011c01e80f1014a04a40b187fd0e264c84041853f1bba0ef45f9811500aa0d5410d86e90dde0fd4229826d010e29a4324858519ca3d5c09c87f6810f14fc2af84bf096e124404389c682c7011c29f833d0ffa294466195788253029407880ab010602f403180470a7e16444ba8a5f067a0ef41aa83530542079a052c0f10156020c05e8063008e14fc009896928a229645368aaf077a1ca41aa8353022a2c142ad82b52276215c1a4879b014a22f2078c0bd00c602ac023853f0026164409480f10e264c840d2821914e21b2c1fc816284330ef419e8355022a4c84051879b0f26133c0438e1f113a40ba0d2c71314a229743c980a282731b3c2fa40f180c602ac0238013017a04a429f85911e1e30f40784129808e14fc4b4945114b229b42648aad077a1b2c3fb8b050b1a2fcc08a854f00220b9418981ff056903c64ba8a5f158229cc15083bd043224ac0d28e8681b30e949cb8942817b02ac031803d01e2011a055c03d0272336409480ab007a04e40318013017a03640318013007a33a4a288a59077a180c39a8d70817b04a4055803d0272018c00980bd01b329949fc8bf30e6a39c205ec063002604a401e8139104602f406c8bcd1a9e0eec30c861703461ea475b85c90ba207f44068c3107d102f60318129007a04e44118d4f0156004c55a945114b202f43018475291e0cbe5da93290c8e0c260d18618854f0cfc20c4205a2760ca20e6d1f7151d04a6055803d01e3208c931847d01e102ae0318013149e290c6748129002600f409c806310460eec055847b0dca4132055ca4f14720ffc5218d27140a3aa432380ab0c32185c2e88ecf27a207343d485c88253004c0318a4311ee004c031812928c22004527416594ca33a452c408783d633040438436822b0594b01405587f640b201ec05500c600f4023853f0026164408a8aab14b60cf41de82a706a905161028145001a0c4c1938925099e1c443c742a794b62fcc19e896d1afe079e0b1913b069202920b1c3bd067a2c143fb8bf306aa31c41cf858d0c12058c303820118ba0ccc4508f7883570cf43a187ed118e10ac109414b81461e740a54115807a1ff408a414b8abe1df40b781aa822b01540318f0f002600f4023853f16be079c3a680830526093c0a58115077a2fcc71c82230e86231c07b83f9206d045629f8a550c92045488b414b952a0a840a5424f8ab6052c54741e780c600f402380551e1e004c86a8b5f0a7e16449a281e70fee1f2c42585850b1620749bc8a8f077609b42b64219877a01dc4958e051d3215441aa8c03016e0a9a0f3d321205616143fb81d120321b1c324911714ba311c08b8f97077a138a02ac03d0ffa01520d5c4d90d521a9c31381b91259029e327864b04310156009803d00aa029c284848b0a7e32cc127844e814f015401e8063008e004c0f381ab014e2a4439b8c3d152a2584256853f0b22054217ac2230dc5054638f877f067644f43fb8b05056e188c31386050c0e084c1c488e50446054437142b78d461a84422855d09b1029e0098063007a011c0d5853f222e30f41498b61056e2cd42c28795227a3d6408b80a710d61fda15bc03d00c614fc2c2829f9c72094e19d804684a34d1463d41e78026018c02a803d187a011c29f815f03ce1924327864b15222584256853f0e6e086638f833b160a1fdc2c683a312f1079e02381ab8a7e2aac61d8a8e80ab00f429f801300aa15ac0a6c5090916339a08acf59022e0ff41974055807a015408a8a6f03ce2a4208ac063002600f461e811500aa05340238b610355079e673853e835714fc0d58a69152a3a1c5d7877f067605bc89e84d8835730ec29f416d83d2189c5e1414d8a7e2a3c6738a6c80ab018c009803d187a04541c880470a7e057c02a86490c9e192c4b08a6915221dfc39b80a3099e4e5c3ce88c5055a0abc19d8b050fee16343a180b30446084202ac013007a30f408a853f15562a3c53685850926332436194a0807b00f402a816d157e018c6198a4f14ca0ef41aa80d315be018c6198a4f14ca0ef4009835501a643545f980230f964fe41368ab51536107477783bd1302164440a85ab0bce28740f58f1917f605348ad83fb0ca22c0a0b6c063002601540d5816c834b1824638416d979a00f40b68fa508da17342d580550c26414c30c93d1019a1f0c0e682b7104617243b082d709121e4410c825115e208ea0b6c0130312018c009805501b32ed432380ab2ade18641ff936a80ab))) (q (q (ReplayFast.packedGroup 6 0x4c0a6813914ca351c8ea8abf151604bcac586c30f3629941a189810fee16042bf87b510ae19bc0318619035a043c52784f927a22874500853700f9053609c8abf017e02240098a8b029a1b0c2bf87f702fb0cec1d14139927204be55c8acd027210845c08013150a1b0c52f89751a960d0c885812e8273022405f814d02721984920882e82734a541498138829f07b48ef4139a4822ae40098a85007a02242e980bf102a053c0be8139146105f6592825b02122e5c5da84890c8e172209cd241072225d413687af0d86474c172808d11b22354194842f21de0f748b6833b025f1ed43fb4089827204bc0098abf159a2a6c54581a301121dfc3be817c83ff149c2948fb882fb29944c0880d21d20d0c0be8cca834704bc55f81390346004c5668a9b151600f4256869714ca00bc38f8981101a43a41a18bef03bb1df412441a380262b3454d8a8b102232a45328981101a43a41a18bef1b6a272a09cc013025e2afc54d8a8b0d863e041d1412f977a04bc009813915022a4455c879f14b652ac6ab889512da054c874888c827304bc05f928100263cf45c8874d1aae2ed432e8665034619943d08297105204e20d1c57d14be2c743d786c305ca1fdc479834b0bea068c18941b58e2208620d1c45b08921434276412f825e2ef2098c4f90a4104be3cc8013150a2e845248ab922b22a52095c45b030902feabe92ba807b00f405bc02f0be602ae3cc812a80bf01d40f340458fee2edc593403d807a004c055804500be02fc05b8823101a0eec54581e707c6498c2bf8a4f16fe28740978c590ddd04be2eb942508e61d7ca8f937f1a36010418d85490b9102fe02f803d008a1b5400980ab15162b3453c872913021d3440a80b710460eec7348a37017e2994098857f0b3e04bc5278c3317e6045472580dd160a44ec0a2412f81a60eec12191d5132a10c40978a1c8263004c031866f071a1864a1281a31a0d02fe0098a8b10460eec4c0869703ce0e941f1857f1a8a293c5bf842f08620c9411388bb24b6300a05bc0450156114c37786e704360fd41218c6e80bf004c0558a8b159a29e439489810d2e204454d8c6d26ae124c0df901d00be02dc26694d3096e12ec0988555104621c41dd80be816f017c00980ab15162a6c53c8acd007a260422a880d11b6079a02fc0ab1536004c5458acd14f21ca401e8493203a4d5c63681bf1022260434b805f08a6509426694d3096e12ec3af80b7026215543c8882310e22d4c99b83bb0d9e10cc188892080bf02ac54d801315162b3453c8729007a0114249901d26ae31b40df89810dde1b9c10d83f50486293c02f8bf3104629941dd81e7036a10ba05fc43703da27b445a4045817e203405580bf14ca004c0398abf15162b3453c8729130200f43618c45056a2a6c1d38b99008a12340ff81dd13020e344378393149d0e9e15a8a9b0d8626043e789e120d21234527838d03bb15fca6981dd0b650e3603182c989f257b215ac2b527cd06d60da8870817f004c0558a8b159a02fc55f8acd14f21ca44c086c3173201143bf877d188a12341d281a1043607fc2f482c901a6210c89a8a4e817f004c55f8a8b14f226047af838d0efe1df405f83a580be0e8e5d08a4e8727017c2d9438d94f2004c5458abf0722260440a91d30efa1f3c4f0842f21de1bf48b68758856b124c4f042a184da0fd2055c405015509fe0bb8618815702ac416424990e21dfc10cc9f30fa907e634b899a834b15fc76240ab8f3202aa0b1c667049104e687485b2815700f4009816314be02ac92c8af10f221d7ca1286ef04362fcc52480bd84860fd2055c1630842297c009803d0e9a1a5c40a8a73150a2e04578882f1cce02f405581bf0b6204e20b1d241007a004c0b1882d0f2206920f3c6711046229427c9262834b1d7ca12882317421bbc1dd8c591491058e542874d102a02f441685b1157229cc3a68697102a02ac0a78f5f0271053e4e9814d829e018a055cab914e60be46da90ef0fe61fd40558b148273023449191d30f1a35144cd40bd94e62a1455c8461152a43a462886c301572ae45398975188a1464896887681331fcc19d83450a32026201ec697002600f40558ac714e22b0452e8a83296a17e45c091bf105a1ca441789711cce0d0c88582e5027202f4163845d0d0e07d209cd0e90b72407444640bd970246fc4cd82e50afe3514a69888c815700f400980ab017a04e453c802f15161ca43b6876f14ca26041a18d470a9e35ec59b85e90f6a06841e08076827300f4a8880aa826f1ba47448a4e825318b44a240bd807a4974055cacd0842512a043c83714be25d41a1923d1c0a2624434403d807a00e2031c66f0c2d00f603186970026021c01e8971158e29c454180bd156e02ac2bf8d4513a646fc5d08a4700be49dc11b82ad10e2564c45d83cf086e07b4078cb7f17ba115415340bd802600f4541808714e22b1c4b88697102a2e84523805f0efe04dc6a289d324ee06e48df82e4807b021c0318013174200f405e8a4f151629e40558d450afe017c4c0833b1c0a3a643b78c43111102ae33780aa817b497404340ab9046185c30c9263075a50940bf84f109ea005419684ab07ea1b9a01ec0870ed200f2043c06300262b340438ba1159a2a145248a7313a62b046a28acd12ea4904416833b0fb244ec77481a0810f29cc56085b10d2e) (ReplayFast.packedGroup 6 0xcec10c90d51ad61fdc04985f10bd221dc28983af00d214c459d409386760ddc1308b1306f244f408090d504321b0c4c187f70be2268c43b91db114e219c049417d83ce1f2c007801305460b9c406817d033a3c3c5dd8bbd1b662e04104823f0fee1ed41bb43098d861c345fc8d6b0fee17c417242f78cae196411b808d1156235427e81eb0d363b5c2ce42e7800e1014416882f0f22191c46f8e0906590a8e5da8295800e191c33695ec8017002c10f8c44847f1be46a3420994b6255436190af105e195c32c87d323a60ab42f281ef0fee1ed463241ef8fea433401b419d955629641a186c3215e332c885899a82fb29fc2028a532b962ed44cc8bbf082236c429a82c7052e0672003c00f0026001c44b40198c660062048c57f047d001e003800f002605f4499809082fb001c007817d158e33a4556417d800e004c5ff8a8b0afe05f459b405d99d229fa003c00f000e2ab456381e70f9610145bd805d14ba2ef45c08db3068636d41638297162606760f588cd09f90176003800f03ce2b1c556840516f62a4c02e8ba1148e0cec14a9472800f1b2c0ce805d03ce003c5ff8981156a07bc5278219088e001c01d8a64800f16c419d913d1302082414a8a370e36447c5898e7d1902100c3d282e5055a15ec2f288a918ba001c08d4295889a1cd45e3868111024b4c1dd8c99136a3652104c647089a28dc38d911f190206fc29a820883df079c02e8ba103472504ac5419d802604be1248a8a80bb003c00988970026068c545800f156a2afc56386c503ce01742bf86211d5e06943fb859b0b3a116c097833b149d04be05d8ab5167218842bf87cb069a04bc8b48c5d0c160a54350412f81762afc55a87cb12de192c0698a791302067435f812f146e076c0f58a1d0702176a0cec1e9032e028421b843111f60bdc14b412f83de1aa202ec01303462a2c0078ab5157e2b1c4c0819d22d204bc527870d00ba1dd43628d6b05cd04be00981a31516003c55a819d22d22afc56389810ee62e8453282a3101a1c848e98261025d06760d18abf0e1a004c545800f156a2b1c3628981033a293c6b582190eea0174173c5e90fee0d0441e859f06a24cc20cec1a3158e0b9c2d8801315162afc3b9800f156a26041848583174229940ce91d5048e06fc08d8687114d06760d18ac705ce004c0078ab506122e8453287f50b622a2c55f870d0ee61b144c081eb0eea0c9451b92f7065e18dc1e08f3301c21aa421b8431033a09c413a8693073608442f8432f8b0616040d086ed11d217a4593800a864b003c0d18ac7157e1c3455a81eb03ce2e843b987cb04da29944c0880d25ba091c27e8687119d0c265638abf0d8a1fdc1a18ba114c90b9e0098a8b157e1c340078ab50d8a26044088a9b0caa0b5e3fb85ff130638144f1429589ca158c07388a3120108fe2ce8907207907be3ba838483472ed411f8013034609249cf8bbd1776518438681ee834708fc0f387cb002620541248bbd069a178493688290cb2195c32981a30f5e0b948e985e5052a04b413982dc852b474c32b8659011a248c50a95fd0f19068e41486590cae1eac3ec81a305c909268598bbc834723ec3b987750bca06840d184d90ac610c42308d80847f003c4324219a1c257e20f7c7af0f5a19644148d6b10fe474c2bd41e7801e1baa0d3c7610ebe2684a1286ee805300ac0138029235a25420d1c4d90bca1aa20abcb7112c10536251801482730cf41de903717e504be2f481a081630d0441e80b0820f15fc31695f4816f1c344f440ab8afe45ba048ca8b158e29942bf89ac81131c345224087aba6186202fc17f0cea1862007cb6d001e02da01ec0ab005d003e02f880d010e3c3c007953d169a4ed2007c08700be3c3c01e8089001e174c009873b178e208c37486e70776353c16b821b08de4ca40d380912a56041c64c9126820f2a145248bdd142d02460288156810f00f4044805f010e2034119873b2b162d3416a408780be20340098091010e3c3ca25898115162b1c5328a4f0d962cdc2bf803a81232034a258294810f00f45b7808880bf022401e805f174204bca8284c7128e079c411926307ce11e4048801b1371017e02f8087001e022401e80130e7655f45458ac7149e0cec22c866f0c3205e408386e6810f00f40448b6f00bf55f45668ac7146e18344c2400f810e00bc2f985090e92017c89885f900ea003a052c38716de2322007c089005e00f441180a5001e1bd439d832e814b15bc23c813080bf1d24017805f0071021e044803d010e029409c81370e76562a09bca65046604da09cc0a5101a021c5de8bb50f22191c07d87610ebe208c27c82e7061201f2052c089010e1d3436a803d095a1a5c009881503ce2e840528a8b159a2a6c527871306762fbc89e8b35052e23ec48e812f0f22054c3c785612a9104be3b0905b071502fe19d8f81160a1b3c18881170415029604381e7127207ba043c013017e20340438981158e2a2c5668811153629941a189891c0a43a48ea811707dd021e009880d014a2d345608a95270a297c1a190d1010d02fe009957d13022b1c5458acd10222a6ca8886cb0e2632743808b3d25ba35ec11f80bf1a6a260c2fa40bf8d2e2e844478f59149d02260a6813914ca2afc0098a8b007a022414985d30686475408480bf0d862e6424485c9230e19ba05fc0bf0112)) (q (ReplayFast.packedGroup 6 0x2ce410c882714be44f48cc80191af6224c291817b0029006604980190d461a8429584d8801b15fc310859b1cea037459c821901222114389800d0fed02460488ac082db004c0518007008e037c0a2853f227a310c1aa8077038a05b43248b35197a3d5c18141458146094c00340df8146001c023853f0026037c4b48a7f0fd62abc2bf833b0fee041c0be81451a6a0a2a0bec0070a7e15fc04580a3008e35e406e821b1df6167a0a2c0070a7e028c023833b160a15fc59b808b0daa205406488b918862f7464c81ed180a0512053c8a705ca046c583409186762ce43108e77165e15fc74c8e050fee0c4c18884af114e22c408d908d20c20294048408b81be029c00980070116020c44b408b814e0ce4003853f01be19e400980a3008e17cc26b862109ae15fc19d8ee901ee1b0c30d878901161dfc586859b077a16cc41e86d1118605de13082af0421003636686cf0626003426788e70a2e221c23340e58efe041c0bb906d015702c43fb40a78146037c003801301ca020c023853f1776029c2bf80ab15561e5455c86211672211489e8b0d02a30ab4064cb0518121fda055c0ab014f0a4c53f8a811b3a2a1419d80c902961fdc0a88585014d05de3f981a521aa41b43638137908609ac1ab40e5800e1ff40518007008e209c009881104a1028e00387fd01450296325892c8147028c28480070a7e004c26b80df0cf204dc5d080e5010617cc42780a50ad504de05180df0cf2001c29f801309ae122c19c80e5010617cc310861b01ee1dfc15b40e58072028e00387fd000e14fc09b857f01ca028c5b38ba1165e05dc310859b08a61cf437784e104864de4324860a82ef29641a1824e826f001c3fe8013000e2d9c53f895d0a7e29ec6728b35092e21b45d08a5281b32ab44d68a58814704dc06c817d000e14fc051857f02ee039436a859b08a6069c3e587f926f219246728c4d1a863f040ff850e834f2ce459781a715822a4c52e8713137a12646a341a7965e15fc59b8343123e297c389816481b305f4051817701ca001c29f83e3187e39d406991350436090c0b9816101b22b045178713217903665d680d882fb001c29f80a30afe2d9c4b48aad151e1b2c665834314b234d41f18165187e1faa08bc95d102229ec702864919ca445c0b686a10c16045c29384e7084e0c4c1d791d282ef001c5b3853f187a028c2bf86210c5a18a44b48aaf155a38143f58def28921dbc3658b370342260c1a188c3084e48e20b2c6cb05ad028e0728007187a2d9c009853f12ba2a0c53f8a850f7a1e4c9f080a3144a2dbc53340e581be001c07280830a7e004c5d0817712da2aac55c8a811afe296c2bf8621068639d43fb83490b362ce4422816482ef2e8406f800701ca004c0d38177000e14fc2bf808302fa2ce43a681e7108a1b0c0e841e799aa297a0e8c57f0b36116c2ce8b2f034a1fdc1a181ef116223d448386bc82fb15fc0be41a79742037c00380e50a7e004c0bb857f0c4205f666a8a5882ef020c1a6853f12ba29fc542830714a505963f98441136504de3fe800681cb0394080cc3d000d039606f80070a7e004c072896d15562ae45408ab70afe18842ce8e05026e35fc52d810106920d0c74c83ee826f14fc310857f0b3a034c1f1913502e605845d687fd1521039606f80070a7e04dc2bf80e5072207443108aee81cb004c003853f01be0d340728137165e06942bf8165155a297473a862107c6034c2cd8845226a116c0b981610c2213ac47a81ef0dad059600980070a7e037c1a6876901c904de00980df000e14fc1a68d6d01cb2abc4ba8a85158215fc31086c51cea2c5470289830fee06942cd81ef08b623fc19980a111422f5a06fcb67000d00ee310864d0afe360c00c859b0c163b74825843d1025003e455811a800f039400380df0076079c0078013026e2a2c55a8a4f0afe18842cd84530dde1b9c10d87330e6a32640d383bb18f904de072803b001e004c02e857f19d2290c202833b06e620b437c87f681cb079c00380df128200ec3a687cb001e004c0728a8b156a28dc2bf86210b362ce422986ef0dce086c384873304b629e413c8277096212d418f870501261a82072c0e50076079c06f8941001e0e44a68882f0c9a3d4a072c03b001e33a4afd40df8076079c003800f0026205407280df026e2a2c55f857f19a904de5da805d0c9a15fc3e440e58e9a1f2c09b898115162ad455f8a4f0afe39d4310833b01ca022c2cd83cf08c621da09bcbb50c9a29fc55580ab1485037e01d800f1742059201dc01303ce001c01d80df02fa003c1198c310e6a2f1c92c86e708de30a40fe81770c32191c5da81368467003c787880d03ce1f2c0098a6512aa294c52c8c6506f22dec589913d176a082632b86590f6a0bda0bec81b04660b24643403b807600bc3a4817d105d037e0f380df000d05f601d817d093a0cec3a4802f001e19e400381e70f96191c32c819d070e26641de839f085e2bc417f82cf131a234a0cec0c10c3105f601d802f0e920a5441740938a6a17ba034c6c30e1a2e946b58309055a15ec153822b1bb500ee003874d03ce1f2c0078013102a05f44c08a8b156a2afc3ff86c300d2203453291d30e42266413081010076024c71e8876820307a41e0843081271b0c2f48851123a1b8c231878c80d31b0c3ff89810e9a1f2c40a8ba1149e) (q (ReplayFast.packedGroup 6 0x724415882d03820ab40718833067635ec10c40e39af60b62055c257034e491c34b80250b222d843c380ab146e1b0c11487850ef60f4c5ef89d906a6021c2e585df0fea120454d8a79166a06f2055c1a704ae1e1c9238b6104fa1a5c012859101561dec8fe8785146208a45ef82a3026d02ae3c3924716c2001401280ab01c62884101825281c7172c14d40ab8f0a1b0c5d291fd0f961e1c2c882b704520a6c2f18dbd0dbe02ac4bd8a0c81571b0c07180ab18f50ade3c38a271aae2f7c4c5829711a62c8a14dc22913b1095e003827d034e491c012920b12a2293c70587850f0e579c14d8a3f0b96095c19b82a395d225ac0d04257949e2e94af3878712a232bc40f8bb515aa095c33189188537293c5d2878712a2355c4c58caf15a90a563fa834b1bfa17d412082e51b5623e4892831284fb02140d342778e8623420d3c0070d862b4c51a9247004a0a540d3952f13e9069e003874d146a4efc7b185170d862e948fe8a4d0d2e16443e581a714c609dc6ab89d3038a2a6213bc241124a1e341e7832323be324c058813504f9069e003897d04ee069a14ac0070d862b4c9ef8c8085170cf45ab4285800e09e63fe8a9884ef0f1c4d84139800e298ca5b8138844b001c68c807484331d0c3fb40ad800e02b2102c80d17761aca0f3c0072b7d066e0038a63296e0cf41de8af1176a41a472882f9131a2334102413f827e0daa09bc087090103a66758a9081cb2dcc2cb40b180ca08941918e7d06b210dc1a081ed247603a2044c9d30fb2371c4c840878332066c1ac40298c9a3432012c007004a00a4393407f8afe0322034cb0b050900a600380251aba00a45228007157a021c8698bf080530094014853f008e434c003853f0afe1f9c0728aca80530094034807f00521c7c4ba8597159901fe0038069004a25f45658ad30efe46fc68c833b1b762e0477489f880d3001caca8025800e01a401281f7007100a63c3807f0052022203fc7f300fd01a60038069151228f44ae81e70106165c5454069800e009413b80692c5a2af2034c007004a09dc034853f010615fc04284a918f501a6012827700d21e1c05894c300fe1c340444069800e25f45698ab3215e36cc10c806881631fcc3fa870d016101fe3f886c90d8e01fc09b4277800e011c52689511486291452786351b061e1c40c8ef907ae262a012c02511c60094128c00704a108ae4f48c3512ae0c042fa40b19ad61fdc3c3915f016106f638687f720da0d040de42039b6e0716337819c837b01ac0d08901061a159422b848d096d038e3868ba50f0e31ec3fa80e3189e262a071c667105e06f46ac4025800e00945408d9d151228f4071868f1515038e0038a890e1a25743c38ba518f61fd462782028157161c2c4806b0342239c186846505e9029e31581fb133d00960128083268a14fc2bf8c7b008d01166a089aa804b00940228abf010f001c1ae8abc809719bc2e98575010e1ae2022c025014e0114361909716c20222022c007212e1a5c3e5897d14ee1f043618c450452088c11580450fea268c2f4806710f223ec401845f03362f7402540a78e1a009407181c5014e02ac5b0859684a71b0c5d282039b76262a053c00715a6001c361870d12fa16c40968d6b174a0cec3fb85830be236ec05341c5804a038c2f6857504060714384924700a20a6c06285470d721fa41e981db195502ae4c080aa811335ac0444203800e1b0ca348c7b0049038e012870d095a0714003897d1436038c38686c306761fdc60d8d6b1306160449b85e9045208ac1888879009e1a4410986d11bd507165b080ab9ad61b0c044c78722be1e140d085e90155009600386970f9629344a88a45149e382c04482530b62009451d8461038a1e14af38277025a175c4cf866f04f209b465791ed1336080c8854279825a16c450f86b128562c0424487911472172470488df008109de0038a3b0112382c5268daf148a311416f8951140a207c13682770fea44144c5863f01c233fa13bcb150fee369c04c4025800e29145278253149a25448578785004a071412b901305c247b4135cae90341095e2e985750b62293c34b866f03e632bc416899b0f22442c4488f0e804b001c0448e0b149a2e945228785095a2544502881f04da2ed43c391ed004a53944c542038dc60b7c1014253800e29344a88a3f00323cb48738dfd036d0946017849d0b26186c3a486b2849f25742cb423f9bfa2f6a119cbbb133d07fe3918a6683cf001c96541d18c2e140419641c5800e171a0d3ce7f10ed05fe4b28aaa82fb2cdc556417b88ba168a0b6c2ad0e8620ca0a2c6810201045e26d8a108203244c30c817f0029037e30b86190f52049206ec2ad05ca0c440dc86291619028e1808846811745bc5244019947a15f451f40138afe3702006c585198d001e003853f0026003426b80a30c42310c003853f0026003426b857f0032022a054c1b904420ebc17288c106ee095c11740a3801a001c5b386788123045c541400d8202003200cc0a3008e326410d8efc801b028c003804701be14fc0b6857f0c42166c2298e7704320514a61808b0dde02a410d8353001a188442283cf1cea037459c913d082e15ec62686a91af610a41f9400d800e028c023814501be022c29f816d0afe18842cd84530daa530c00686ef04360d4c1e783bb17e602a43a68e7501ba) (ReplayFast.packedGroup 6 0x30c40ba836b038204040f3830997fe07820f3cbbb17fe075e2cb8a46820305643c887b7190a191c326810082eb01a46a98a5916222062068c625179500861b581c1004203445278a43147e30e43c8815924010346010836b0e6a05d40b78ab5000a2f7c532862510b62f1c96a81810006150c26284e903ae0c240684175804203940f341398f220562010c1c106d61cd409c8a4f148605d452181a71472354c0108dc882730dac0e08735066205bc0bb8bf9215e36cc04688cb027205d60ba86e686630dac7e785910daa1f2c0728ab5130229e438c833b07a632646278bdf05be18e40dc892b1356153c1d741759f9e11f423a81230e6a5034198807d19d20dca091c735010207f45e38b9502ea03d4091437382f226d21b5c00111c6000412841bb8376182a1aec0050355001e0038910818f001c06340af800e02ba0fbc00703ed0506003814086b7001c9774357800e15121a8c00717a90c3e003830e8667001ca1f4329800e37b2192c007186d049e00381268647001c67d431f800e3462186c00716650c260038872860f001c3414303800e1f02180c00728d10bfe003895285ef001c41842f5800e12a2176c00728a90b9e0038d9a85b3001c96242d7800e50a2167c0072089051e00381468593001c6ae42c3800e489a15bc0070bf90abe0039584853f001c9a7429b800e3e4a140c00727bd09f6003943284f3001caae4277800e3862129c0072a2908a600394b68447001c3ed4211800e25f20f4c0070d5507860038ac48383001c2dd41ab800e164a0d3c0071499064e0038a1a8323001c544418b800e2b2a0bbc007156505be0038ad281ab001c53b40c9800e2a6205cc0071579021e0038a3480d3001c53140258f0e2d8a000c007000225b455e8a4501722ae41498783004a14fc3c08db70426089c0dc88bb00d21a5c9e48b5b010e2a442c29337054e1fdc1a980c90656417419380c383662c82043c7fd004901a60038001157a02e4012853f155618944ff4025800e000455e8a4501722ae40028a5b0f060a4c4b680250b222afca8c876b10562adc3238069139246fc3c082a30c2e120408086190a022c8c04381812872086c41c4069800e2d3455e882b03821e0c4b68bf9187236e43c0957f0426465c18088ed00d101965ef8519000a1acc7968d57215e0b9414b88f31206241445a878b00ca477c16f864103da035416140b9800e000455e8085000e1d3400087cb148a2af44b68bdf0a320a0483f819905be26aa055c0b311ae20a41bb408b87b25802000c007034e022c0558ab30186011c0128007015a1c345658b61000214fc31380670efe1b0c3a6833b01ee02e43fb8b05044616343a1831311ea02940b78355031a064c1c48eb50d4905be31380670322062c3528fab07110006003870d15962d8429f8591015a1d340bb877d0e1a0cf458286c30fee1dfc10981b903562394111825f00021b8c232816f06b6078417241778efe1b0c29f874d067603dc3fb877d06761b0c10982210e86232c111817681171c340d38b61018602143a680470a7e1c346db86c30f0e00143c282130442232c04587f50e86088c1308d7b06ee084418282ae834f001c06180830f961b0c38680470a7e02ac5b0808515662b1463d87750fea069c1e881e900220d4c21b8229044609dc19441a7800e14fc38686c3010631ec3fa8ac50eea1dcc1098743044609846bd87530421030e00380c3052602ac5b0920b244e008c3618ba51b6635543c38db91315030e00380ab004a16443868b6101862b4c5278ab5000a36e43c28bdf26ba299431280c10006186428084ff034e1a0400a84e903ae26e430a41a7800e2b4c0028a6507a60afc1dc83f71631030e003870d0186293452180e38f0e36ccaf186de8187001c38691fd0d862e943e58253156636cc172827901862a6407193550b0e16240d3831284f31c348fe86c3174a36cc14b88cd05ca2414156806500ce0f440f4915b04523d8c1a9878d054e10ec4f440c38e1a47f43618ba51b660b9444e85910186435464983411fb6477a061c70d23fa1b0c5d28db305ca06e4afe85b10e1a1b0c5d28c7b0fea101441680c3180504e600394b712ae04e2129c7cb04a60f6c40c802d0452021a129c70d0f0e094a12bc7f7167a03b415341af9b6a098c2ea40e38d861fdc8368341000e2b4c4be8a990b1e37f42fa40ab804a02ac29f80470e1a06bc5b080e31b6e1dec3c38785042630ec54a85cb13b20bb4045c77b011506be0558083010a038e05580070a7e0a7c2c28278815702ac13680e3035e0a4c5b0877b005a2b320d7c0e301561a5c01285910e1a2d843c38257149e2f7c3c281af1b1612020d7c70d0f0a1b0c3c38db7042630ec54d85cb13b2088c0d742578f960866136802d8e1a47f43c28787040600b42048ad513b613f2101c70d0d862e948fe86df011a0f5c46a92af103107268fe87850f0e0a8a0dec19d079a258a0cec7870e1a1b0c5d2898b026f103c4af40e3800e1b0c3868ad3149a02ac136869723fa038ca4e80070e9a29344be87cb034e04dc54c81bd0cde06740cd41bd800e1b0c3868ba523fa29344be89d3055a06be3a18c7a826f1b0c3868ba523fa355c09b41a7800e1b0c386897d067e088c76990d506a61b8c0cb81ae826f1b0c16c8d4d067610943fb40e3800e2b4c5d2897d27be))))) (q (q (q (ReplayFast.packedGroup 6 0x2ffc0ebc51707aa26aa0b3c02106d6336402783d302ce404c57541678ba63364399857507a620643158166828f174c33d81f10d7102ae0278021015602c60b78a4f07a620643158a8b0b9616ac06983068157001402780b1015625440d38a3b215e051c51e90131a8a0f54151414780420dac0eb8146815702ac072c0e504a9075e2e58b9503ae382407ad09d2546134407a41dba15e0a8a0ebcb95241d02ae058804f00420dac0eb80d50e32412c85789d315d20ab445a88cd02ea064c4e9904b04220c7c601882f0676042c58280aa82eb09b434b87cb025a05d418f819109fa0cec77481ec83af1a5c1b586d50f96075c0ed904b281e08245058a6706a225ec1e990af0e3218bc14b82a311c223ec8ef82df0aca0d6409a846883b70dac2e587351e8a16ac2d38bc701ea11f40fe41d786d61f2c09681750466093a058c0050722013c1b58cd9016225440d38a3d03ab18ac2bf881907aa0f5c857904b13a60a8c17285170a1a22bc5ac40b180420dac02780b103aa09541b58cd921a62baa0eac1d519b2075c0c88dd103c1075e0eb862b0afe2f844a4859683af15d43998cd90ba6059a0eac5d30e6615d47be8b9525221d7c3f480150a820a2426e416792ba36dc5ef90af15d218bc2e781a11506477c94881db06361ae2058c36b0042013c0b3825506d600840278167025a336434b90d312ba28941e988190c5e42bc4e980b10545059e66c87330aea242c2508015252204ec0a8c31f12ae078209dd0d3049d005e00b804904b23fec382400586b600140d6804f0276054410881a704520cf45828bf305160b5c208904b0402059c0c241518276013c1b586d50f9608144a88150827701a451c8955101a1aca08ac71914a100667968497027500160278019022a0014080ca4f147647dc51f4005820200140cdc0c923ee0352002c00514aa47dc5284115809e0dac36a87cb022a254452781a7147205461ff8b6915aa18bc19841158202013c0cd821100d208a419e82cf022a412c2088bb50c12059c0a8419b809e1f2c0cd8d53004242740698dc2833700144aa820914a500661b586d50f9633640cd81d5149e006451c41d5833600841b58cd9009e1a5c08082db033f0324114807483370dac66c804f0336069c51c91eb1479066e0cd8101820205ba0cdc36b0042174c027819b055e0cf466c87330aea08a40c883bd0afe41a4218831d03b61ae459b81e1172a1aba0cdc99700d1047617581d480330ffc51f81a712a228f46c98ad50032474c4d54019834e1de451f8951147a00648738dfd1d922f6a027c25103360474010836b009e2a2c0b78981149e067c54d8d9317be18fc0eb8af7158d075e36a87cb0e9a19c44528e8f135613e42808015059a474c33a807d07ee33e4196419f804219bc0b78a4f17be18640608ac7149e0c1c19d8595166d013e08e804f12a228f40d3819f147e00648738dfd215e2f6c65791d2833f013c0cd8021038a051e9008800809f0474010804f028e067c0c880c915ee07820cfc35d0d2e1f2c4ae8a7b15060f4c5ef87791e5a42bc6ab8519011a120446a8199032a0d548ad833f06821c6c1154147809e0c24010811d0336013c12485b107221a5c8af8bb507a642bc7288445133620cc0eb88290a5a14c436587790b9e0aac3ad404f80420dac0cd86711d1e00540d681c5023a1a5c3e58373042206440648f2d215e08dc1208297121a240443c804f01aa0ccc38c901d0aca12dc22a8874809f00843388255095a064434b826d033e013c0c9814704a63ccc28a864286e71d3436a835d0d2e1f2c4ae806514f50d760ab8596833f15d40cf419b83360d6e0b78101149d0b6e16d835c8337066c08e802106b6069c0c8806904520ef45da853b15e10d6e1ad835d92a228f451c8a3f00320ffc56a841123a608fa1adc69705b700146a9895514aa294c6c9835b1e5a18fc42a82df05b6477c59481b3215e27da198d1d312ae26aa0cdc7cb0662069c0cd826d04a90cc66a982af004228e42d886971e1e0bfe1ff80770822266a157d3210b2d0476010811d06d504fe38d8719144504762238cd90b96427433780df023a185c38b87a92a1204fc2e440df8b9619bc06f4175910a2e9a08ec5cb0cde2e9c06f4101800a2992054cbbb0b2d00860108175023a02a45218807145502a63e5836b0daa008408e80a90202095618f82ae815302a453f42098c5615fc5f0899e83cf07dc01c411d804204740bac16f156a0bfc2e1411d82ea1f2c1b580210daa02a408087cb024609b408e41239772032208ed0af034e08442d8831f105e0cec1bb8209180504061b586d50f9618d456e8d8310323be417090c723da42bc4c382971356226c28b91db0b36168c0f58df2815328f40c8895d06a236e45fc83d3023a42bc6d98639052e26ac44d91df05be07ac65d402186d6008424e802f0152201c34640a986ba0e1c22381c1081600e439a86e725aa11f4091402186d61f2c010810102de2ad44c08a4f146e0f4c38d88190c7618e40548a9b03ce2b1c97b85cf066229e4249854f278a0a5c12a865511162f8a198c47b0e662d3c2d7821b01a60d620f3c16f1302070436a87cb0e9a05644d58cd90f2235045a98a78815305bc51b871b07a6260436a8fcf14f20cec83f85eb00ee08744d5854f0151040608081759486533c0bb41018042) (ReplayFast.packedGroup 6 0x442436f408d804216c4034816f017202340c886c30d2e0d0c3fb857f0053103c1a18bb521a22e04885883280430084014806902de021c1148e6e80530084ac58021248e2d8401485b101c605ac05f40e380022ef43c88bb50c8e172c57c85a7010a185c3368ff50a02141417e830f124d02fe9238b610392296a010c029004205bc05c86c30e1a01a410886970b6210445d28343176a39e488587f704c205b2010c0010052172c07180bf15f2059c84b8071059a217c386896d16d218c431780210109059e07180bf16c205d455f8343160a1e1c390826107862da43b8816682eb2d8407180bf0b6205ae09b81bd2096545c1a1840f1cf20b1c5828c1681c709b403b40bf84da00a403b80010b96169cac4866f017e2fc43bd8617159a012c7fa40bf8d2e16c41e18bb51ca22bc41ff842f0a6a0be441940298b6202340b5924716c2038c05f8a6514b2296c82587871b6600a44c540e3a48e2d840718175156a2fc451b86f10d860d0c3c28fff0f0e320458981b90a661fba0bad24716c205d47bb8a2c82eb1e1c0278f9881c7491c5b08a6514b2038c52d408d842201a40b780b902ee08a438686c3068642bc5ae882d1702255c6d88e791cce023411b82c7182e232c459843f06c60b44371416b84da01dc1e1808b00020f0c40685b116d24b9c28c82d2817f02fc55f80f199d22aaa05fcb6101160f2c1e681bd00461b0c1a187cb0f0a1dc40d787f7042608843a1892f0b6902a6404829702d5022e40c86250c6225a455a819d155501de176895514ca296c3e5802c808f0d340004005959a26043e38a64800301dc29f800103561d14002901309ad001600080050be605d40008077008e06ac00285f30a7e05f4284877b06721d1430d878317be36dc3c08213117e022c2b580a90d9e326410d822f05421ba2054c14716a5022e00080770a7e06ac023800517be189433c85f30ef6402419c400180ee011c29f808b000208440c8857f067644f40be80c9166a2fbc05f82ac800301dc02383d30116000436a853f01521c4c3c088190c5618c44ae878320fe420c19d814702f62c14420825b19f902a60458077008e14fc00280a88117000403b80470a7e0014045821103160cec0be80c90b0a0394078818581aa102c043417d8ffa01da045c08b00ee011c1e980010daa14fc389878110321894318878316be06e40a388b706762c141a9817b064e210421b81b320ba07b20bdc32b10b9022e03b8047000a0cec4ba83d300021b5429f88191a06313c312862f01a62abc045909d135616dc54a41758e2a15ac335840b0525059e317863103421fb4aa740a9a1a62a1203bc251000a000436a80a902de293c56689810e260f4c19d8077103232646278783227a1e040a38213037235ec45f82e5045e096c424907c828f0e5c5ad8195037102a60a380a9000a053e18f8060828f00146578b4d1491028e3c18327014641ec0da413b83561dec19c41018cde19b43a740a38f0601240518691103206540cc8bd28147436c0248781020206e444a82e5105a465c05141018cce040209ad0e7047d0466484818e820f18f40bd41019ece20ba07ad277182903c612d82650fee1e6c08c837a81cb21847da40dd80be19c400a40d1a012037a057c667082620ba055cbad222e39145e14061969a062a027cfff1b621b7a002c04f11c60012027c0d1000a011c04180af01a2001402380830a7e1f2c0308013009e4e0c63d4061800a14fc02380d106d6336406e808300c222b405540dd81ba001402385e3075503760028047010614fc06880af06762f7c3128a8f0b0a05f2057c53f019202bc0f040d18ffa0012065c62514fd02c68098b4714fd02ae05580af8b0a499a055c13f281e29a45068a270a9e0cec96e825b166e2c4c0248e992be616347b3821d030902764b88a9314e212e45174061952629c40068a14809f18ac5f08232808b4b742a7804901a100863a689aa80330894064400584a2013c010869706d61b543e5800500320194080804517be18ac0308a8a80cb066c0b740458daa1f2c0328981153629e41e985850e32124c40c862f0c622cd45f1865f008a0ab4172808d052e06e449785cf1a82095a022c3d30022011472a40658b221a5c36a87cb00c30f4c5ef809d0c5e18c4030904b215e2ba457688e111f60684032856505be477c5348359026a135204ec3d31b6e2f7c22289d3215e2ba431788b5029e068200cc005009e00841b586d5095a336404e8a4f034e28f451f862b0cba364c03a8c511f72101c2048018813b336404e89a502dd027666c809d042203240c8865d00ea3cb40578c85080e102424b86f7055a0a9c665409da1a6336434b86d50f9629ec4ae91530f460192002c04f004202c402780dd000a02744a881a7147628f43158d4510320f540ed409d800a037405581ad009e00841b5813b042203540c8857f1a8a041c82590af15d20ab445a88cd03420f3c078819302ea0952002c00500420dac2e5809d195e255c4168a470f22382490780f4813b039401080ab0b96037433d809d06d61cd47a285ab110a2e3c06585c881bb00841b58cd90aea02ac0278167034e06442bf8211035a051c0c98be1067618b45ee87f7160a0f3c367904b215e03720b3c02106d633642ba80ab009e1f2c0b38a3d0afe18ac4a886d5028e28146d3859b1032)) (q (ReplayFast.packedGroup 6 0x32f4142408d800a14fc046801f0ffa036208acb6f0001036631282b70d163172046c0112a7501de0af822d1529007e002853f00ee05dc00f808d01aa330c142408d80022dbc13b401f80ee00440c5871302ee0844002853f0172007c06a877f0295007e034853f003e022e610800080ef00040968011000a14fc0468077022a092c1fa81411782037c9958f530f8a0364aea922f0dce14740454141800214fc973932b0cfe3d4a08ac01100ee0234002853f01c63d4c16a8625168e1e043fe815726f21a2c5d681b1038e3d1c3668c0881c7000407e826e81bf25d4057c99f150901de008800500ee14fa030d5b502fe0184573408d80020044002853f00ee090c38386ef08a6037c676817a80ef3dcc31294ea80c3330c16c40118022001404181e10d9601a41a1853f0ffa3ed4064405b88b2064200fc1910afe0502008c011003e016c08a817d0e3228242528a6880b7001400f87fd01c63364041853f032a004c52e8a5514a61b2c702862b23da31442ce90131306145c0c7401f8002004438480e3131e000400280e30022007c0418b6f19b205d438d8a25144228bc9e78a26803f00440718005010614fc02d816b0c4a007c5b48114803f00045b78cd9003d016e00080050a7e4b9c38c801f16de0454538895914ce0fe4057401f8e3628841e180b08023001404187cb0a7e209c03b817d00c2503c046819d0d96007c2a78b69078600443bc862f0c62016c174419d9526129450a408d94ba1b2c046401789262cd400b4061800a020c03b817d01c614fc66c8061032b47ac6ba418f85c21d5206cc0050a7e063c5b486250c622ab42ad80d90ef20d0c478418f94ba296452892dd0eee1de43128b470a9e271449840df84f23f54529407781c6001404180df02fa05b404e80050a7e1b2c9bc8077265505f63fe800482f731cc53f40df8002038c002808316de037c66c8175000a14fc0098061135a56420bac5ed0aea214c34c40df8002038c5b7800501061f2c29f80df1ea64de43128b470b0a192488b8d49166e182c1b887512711037e00080050a7e04b49738f530c4a2da406f40178b7a005a030c1570026018452a416b951e161406c412b965e267a06fc95501bd038e347800481bf267c529408d94aa294403bc58506bd018652e8a53004334d40b2401f94d202345044005800a05bc114806100020014010894104ed001600f800501be007e00080210346007c01080e302d604ac3e586d50e9a01da0b5c16b01c72034010817500021b544a08cd901c625645d9894c82eb00044aa880d003e00844a08cd9144204fc528813796262c9466787f30fea0d141a394a10f5e274c2cc412b87fe04ac5b4904b12ae04dc20891d30a32564a03bc3ff078604ac8098b6912ba01da0b5c01f12aa0754529401f803e001400f80df901a008436a8b4d14be25d4071401f8002008400f81a2815f1b2c1a183c315aa2cdc1cf85811c52173c103886e803f111c00f86970b62037c0578bbd0de6351c20a40df803e203433785b10d2e2ef45da8b810f221ebc46f87610ebe20cc27c84ff035a005415e82b304fe01f2057c0210daa11ac05786cb186a255c5d2827a815f52d452e897101c5007e06f801f1a0a299200fc02101be07044068bbd12ae1e440b5816d1ea602bc31a88191a92007c3b0416d928200020b5c02101be07045de8791101a255c399816b1ea602bc31a8819041e35220b5c0011282008206fc001004205ac804958901be5784000816b2b12008480480df0f96250401086d5027e503c0b683ff01c505b634b8a21140e294452a8d57215e01242498f2d100905ae000802102d6299455a880d0686256c5898a1d0e0e28da0b5c80d0382008436a882d0f22056420a85e101c500ee0c8816f02ee323c01d404f8002172c57c8afd02ce013c1fa416788fa01ec038800115fa02f4377415782ae25720adc0ef02b504d638d8a30824b20b45ae8ec0815f318c7c74093800201f4aea92930c3213042658124811750941b7847e809f000423d873f06310086010804f042201a40b780b901921b0c5da8af1033e191c14f87910502022c0c883010126332a045c0010c2e140427c850524623bc404a404f8042013c4c08a9b14ca2afc361870d16d214643bd87710f0e022c4088a8b163a18fc59e8025034224a4076886e8117013c532802101160004ac495e081172da428c83c313022ad40458246809f013ca558b4d295625b452d812b015e513a071cb4d16d204ac057c95700ef474c28c89aa809f00843868b610f0e579c03b804f14aa4ddc09a8a5280ef1c34af3878716c2008403b804f837a013c07180af0dbe04ae1ff8ad481c72a3c1e183ff1ca207e203bc0010b221c343618ba52bce1e1c5b087850042295403b8d57055a1b7c47283d7103218ec0cc8b23032a2964ac48a07027a2f4c13a82710dc645ac11d40bf86be0352049cb1d0e1a1b0c7ef834b1bfa373c208822b02560a52046c34302261fdc2c48587162e2754830840d04c202cc2fa86ff1c2e1e9404940298002177c17e4021804216c4046880d00522afc52d8a8107860d0c05f901305fd02fe8c08bb480530234406802100522a2c53286c307860d0c8098ad513061e1c3b8839f07420bcc7144029811a02fc2d8870d16c21e1c0b5804f005102fe40689550e1a01dc3c38b2515aa) (ReplayFast.packedGroup 6 0x14207cc001000a003c05b857516de1ccc202882d0f221fa418e811d085e0eec18540e1800215d42f687330cde07cc61495d500f902de007800501c61f2c096806d031e003c071800500da01a43e5812d00bb052c02e406d800207045b78051032a030406580db01de20fc5ca405180021ccc61495d5233a01f40bc80f903864d8a007c06d016e064405c8051010e05bc111812d063e2e0441780e113a6197485786c3164a08dc4c1800e81c320b43c88001010e001413e8b25032a030446f81091bfd02de0a0800100da05bc0bb831f16f64b9c064407382de05440bb406d80a201cc05b806d157e28dc53c8a8b23da1e140ba406d816e014403985a900da1a5c3e5819f01c22064170812d023e2d8404c411f82962a02070c12d0c5618c4317895d15021e1c4e98227034210145da88bb105a07b44e840b7828201b2039c0510f9604b403980e1031e1f2c0969247012e02dc2d88b61023e28b412d89d3215e412c2028c6506fa08dc1a3800e823f2064170809993a60262070c00100da17b45c540b7a48e04b404b81fb133e20640708a8107aa102404c40978c5618bc4ae8a25150202063c395d1054501ce0cf806d8f9604b40368073010201a40a581a315150206028806d0b52070418a8097157e28dc3618c81010a1e44040409780020144036831500e60704002834f012e20641dd8c2f2bd20ec40e7880f1a75025e000862525ce0732039c05100da16a43e58097033a04b455f8073146d025e00092e7088d01b602887cb025a01b455f87d1146e022c039cab50f0a26041928a8b0f0e20648f68025034221ec47e80970dc2087c2f4859a80db01443e5806d00e604b49238b61133e017204cc3d70dbd01ce072818880db022c0ce4051800204b4136806d00e6084405c816f034e56240c8857f00a203541818723162a534c2cf89d3063e01d44168b81069202641f94051800200140d3958900e605bc05c806d070201443a085ed0aea242c05b84df0896078400c83f11a36047c0ad41a780e605dc0b7806d02a30c7c5ae4073800201b43e5812d02a256240d6818f000256243e5812d034e04ac03941ad80020544ac4806d0f9604b40d681a7031d06b600087410aea17b402884df08a65624676815e834f0004ac4826d0f9604b45b0899f1502274c3c3820282a3000403683810f9604b40a88ab50c4a20640a583bb21362a2a0a8c15100da069c03487cb025a052c0d141a780020e0400280e5133a426c76f861d046a0eec002881919d60bda0a8c00100da1f2c0968c2102a2063e4c0899f151505463e58001184201a4096818f029715fc0a5406d800a01b40b781a70006054205bc16f1216122405b41a7808e05bc108812d000a0e440bb8db3063e20bc5bd882d17020a7c13980e503220b7428c91d30c6e1d64588406d80da067e0028003010901ce0ff8a8080070004060800301ba13e42ec406d825a067c0d3819d157e2a2c55a8a790e4601b41eb8072833b0214002817b032b0004060819482f70014060817b25a60ecc1fb8b83084620b430f81d30f2206720d3c0010702001484d919d049a02120d1d09716c22a045338a7f1b3a1e1c3c28daf1b6647f44c588091a19067e00080050f9604b42568c21033e260455f832515162ad48f68787103202143c2802504260eec06088a711fa07bc1d980a10dae0fdc0f1857d0b063aaa0cfc741038202140bec001000a03040ca8005018205f41db92d307662e0c211861f03a61d740cec50101e622420cac2c11612243c8ce418f80023084136895d02ff00b4540417d800200148ce8571000a030427c87e52b42187a0bdc001000a0eec8ce824d066905d6230825b0d863d8c6a68983091a1bb20b5cb1b0001057e3868a808297166c015899e8223000428f872c81e703cc00040db8ebe1d8410784f909fe036c97540e5a5ce0002070c82f014e197453d40d98f0e1b7a039c04716c22afc192807315161b0c3c389830b461e141bf40cb8e6635ba05ec57d047d023651b872f14f101fe00085cb25ce42741ab85a680d318ac06540578ef60a6a008d5d50001001602b801102fa03240028069032614fc2c281130686007e10587f68023004402b818b00d20844002853f02fa032400f80e501a9007e000801f000a015c034853f068605040c882770afe2dbc3fb86c30171015e0008011000a14fc4138057011a01fc0be8811017a004402b80050a7e0a940a540bd8c56166c22986ef017a1b9a03fc011011a015c002853f104e03640a5817d1022055c088862b0b3a166c809878105f60adc07080d708a60b8411382130e7a22cc03f84e125160e6414c411180ae05f400880d902ae001429f814b095a007c34b8a530f7a29ec50583c302221e0c5b48781166a051c31888710369052e52f91eb1509036600084ad011a015c002853f025a2dbc06c91eb280102be0ab80ae81b3004416a805712aa294c510871323da1e046308783037237c2046c05700224c9c0024057802200140a58057011a1ff4a0787c701b103961a180e481b3281c528828314a9015e00080110296036400f80050a7e1c1c1fa80572656057c9bc85851992042441a8afc82bf000406c87070022013c00f414b81b2402400f40d98022007c002930501b20506ac4800081b31dec046ca5f0ffa3faa00fc08d003e00140c981770a7e))) (q (q (ReplayFast.packedGroup 6 0x18ac0fd80910ef604145484091802a04b4053405f801e00640a08d5b002a1a5c09682d9275a2e442028ad5105e364c0b1882d23a60684113898d1e6d016e12581150e2604d200ac7fd025a0014007801900b6005408f80df0f021dac02f806310320b84048857f0b420182048c939151501a6170895d150a28941eb82ca80c7006434b800f025a18ac3178631102e25745428a250f060c9c11388bb0185017e002800f0032016c00a811f025a017404681cd022a06c40c483bb01be1bbc3b58473284a03bc68d90131505005629f81e90cde175c031861900be1aec35b81790a3614e40ad81b100fa00540a480f90562067c177405b80b603940078d5b0c5615fc056874d025a037c3bd87810f0625b4030881880b7001400780470031015e07084c2808f14fc056803b82020ae4095872a804f015c99a4019801e04b400c803b008e01a40098027015e055c40c87810ed61e0c02a806100b629fa030c12d0b3a065c035821311f2227c2d680e680b729ec099826480ab28940828a26804f015401d8026808f0064007804680770064007803b008e0154071809d001e038c1fa80fd0c4a20641dd92d503662734007862510320b8454a896106da127a02ac00f0032011c5a594eb001e00141c8862505b22eb405588190c9216140c688b305c2182c2868226808f14fc5f38022807703f400c800f000a06fc0ba808b034601b4056815b00c2044427c813108e20ed200cc00f00321ff401140198032003c20281248033003c29f80232afa001400c803b04ce066c007853f00462ed432381d08077039400c8027801e001402e81cd011a04540d883bb0312206414d86ef0ed650942398cd71a3603ba00cc0e500321ff4034800f025a008c16482c30c9a39d44178d0d01be360c01384070f0603d200cc0e5001e16c429f802305920b0c31a8d831df204b4202882d008e0b72007c00f0106006402a81e10076214c0a087fd060203240f686cb017d00ee007853f00aa00ec064858502ee192400c816d010e020c0f082110e361b2c12d8be304ca03543d287a701c61c0c24182ad00b6125c01b4055803205b4007805510a607b409f800f104e01543fe81411022020c00c816d0a7e1f2c0968157133e289453d93831506096c97b8b371c0a1c0c1a385f50306197c7174055801e020c29f88270f9604b401d805500d2055c4cf809114fd015600c80e302da00ec02a809d92d228ac54784b914d90156007853f000a020c01d801902da038c04e86cb027e18943bb88190ef20eec0ea817302c22eb45138961138a0152000d50d000107b6171800083c7226400041db841a00020eacc2f0001074e1d48000808f011c13941cd872a00020e4c7bf0001071e3fd8000838b0bf400041c38f6600020dfc707000106f614680008367070c00041b1975600020d7cbc5000106b61b38000812b025400040ef81de00020d4caf9000103ae02380ea834f2bf400041a3933a00020cfd4ff0001066e8518000831f509c0004189932a00020bad3e5000105c6385800080df01bc000415ba33a00020a8d19f000103fe07f800081fb03f4000414b808e08c209cc369000104de1b2800081cf011c073412b87be000208dc3e10001041e1b0800081f3091400040e18472000206dc23d00010236121800080db08d4000405d8702000202ad2f719021e944984019801e020c29f882700aa1ff40a088110032064410880b903c20324386802080ab003c041853f0032084405c81e105ea05dc01d80c90b0a1fdc702834719ca120c028c70d13c500ee3fe800e80331a3c007c05500a205bc00c819b00a201540b7800f02da021c09685b113a642bc825823711560c7c5928b13068e046a00cc005001e05b402880870e36015401d816f0aea006408e827c80ab00ec028816f000a003c0b6808704221c6c02a80d500ba12e4064405d82da071413e405581c2111a01dc051001e015400081770076038c97380d51986032202ac005001e05b4028808700da035439781c102de0c7c13e882d0f22036a028c005001e05b43e5812d00a201744c08a3714f203e402a899f1516047c25c8a9a80ab03e4002800f02da014402e808d14f228dc4c0825b09722a6c2eb866f038a2b1c97b854f278a122424685c902120df41bd840300a903e6000805100ba29e4007816d146e26043e5812d09722a6c07c899f1a3903e602e898100a229e4002800f02da023451b84b91536096c55a81c101f22a2c19291ed10320eec1708107158e1ddc97b854f073a4f140dc899305ca123433b81bf006e0dd2083c1c101823a3c06d872b0d021d7430f405d80a2003c0b6813f020e0144002800f02da1f2c02e812b023e111a095c12b12ba28945338405026d04ae096812a823f00042eb80fd226e1c5c23e95a680bb0004083800f0f96070402e92e7035204e44dd405d825a01a402e4107888e0014007816d0b62041c34b8405105a1e4408f90cb105e20b45c087af106606fc592411fa41e0402083c047001e05b42d880510daa1f2c09681c101f210145c0882d0f22036c8598cd121961784a2291ed1b6647a44c389ab04e6041a07cc001000a05b407e8577226d014600787cb025a038c02880f9031d0476000873316de575413380b71852032c8518b9500fa05c430740b780023a3caea8bce80a302dc002800f0006) (ReplayFast.packedGroup 6 0x324032865d294a00a2015c005010605bc2e5831f0b4e06a441687911c12009a00ac0890341004e00280130069002600a800f16c200ac004853f0ffa011c5098a2d15722a44a1c87830f0216f459a907b2afe084c12f8259117e052c85f4047802a00243fe802b0a7e209c3bd809c80571a3c004c0090109005e025833680131d3400b8047001200ac1644009808e003c00b81270e9a015c16c93ad0b7a1614002839101f624f432e8dab16f2101c08689fb00121d5c47984eb00ce18bc18b4057802e00545b0800500ba172c0d4826700fe00a402b8070808f005c02382d916c2017c164805d0d2e4eb40078127002a2d8487390af00d21e1c05e405f802e4eb400b8015001e049c02382d9000a355c5b0805d01ba0afc17886971e5a0a5c03487850f0e017c78a81a080d33cb45168ab92a32028a02fc6970b22003c09380050f0a1e1c3bd84810406061c0f28ad503320fdc5e983b1061a04ac0384047802e00145b0804700bb003c09382c3004601660f58db323be2e3485791db0151005e3a6801700ba017c02c4061804a0b9202fc00f0056282c5458be914f501660028003002a003c5b0801700ba01645458a37157e287455a8a9b064a4cfc62091ed0d860aecadc95fd1996116c05d86be80bb005c3a6801516c2017402f881905c200ac54580991501017e04b89e480bb0014060805d020204ac9ff405d802a003c5b085b1002e1f2c02c8a8b146e2afc50e8ab5064a1e1c3618c5d03d657f48f6832f0d522c54294838480b3067400bc7cb000a003c00a805316c2017401a805f0d2e01643178061002e42bc1518787152247dc5374017801e28dc50e8a9b002e29e2030c5df0aea07147048b950396031202fc00f16c2001402f88190e8e0eec4d78abf0cfa2ad202fc6250c622a3c5558ab51aae036201ac24d0182056c01a83b680bb001400a805d0b9606a4133909d0b4e009c26182c11d1e041c0e7405d800a00b400a8b6100b218943178aab1456020455a4059802a001440c83bb1b2e073c01ad5e902e100b612680c102b64b4c0a24027838e071403e82b907d5005604280270a7e1d3400a802b8afe18ac00283911032166c1eb83d50056447428b806b044e23e44599107087a046200ac015004e020c6ad4027810a0054007802716c200b409382d9059215f487380350c7a044c880800f024e4eb440b8d57080a07d404840358592439c2be8b6110324eb40a982e11aae2de441080bd20420242013c74d002a003c0028391005a049c1648b61004e18ac2bf911d20263f546d380d707aa4eb428b806b044e10143aa88f911662e045704027805a2d8400a800f024e0b2400293ad008e2ed420282c3004e47b432c8657105a07ac5c48090805b1d3400a826d0f9600b45b080350c5615fc80982e1133e44747ea91ed01ae145c4d58557068a1b5a01ac17f151500b63e58005002a09b400780c1000606545b0817b15162afc50e8325156a1e1c3c291ed103207ac1098221077607bc46a83b3227a0fdc27e4015801e00543c087830ef6284c4b6802d152200d429f85850b7a2cd414781130df6125c00f8345068e220c2fa832120f500d63bd87cb010a00149d689730fc23284161864701ba07440368838805b00543e587fd12724eb200ac0850e9a003c00a88270a7e020c50b897515721e1c36187fd152a16143fb8b350b7a016449780ed02260d141a386d90bfd005600a8ab9275a25d410c4015802a09b40078b61006a00b454d8a1d1966044c2c2865b0cbe007c2df8345068e1b6a016c02d01d100d65b08015000a02140c7859104da003c02e8abf143a1e1c3c286c300be018440c83bb07ae0094109889f00d200d455a406991fa07ac62e80eb01421aa425980a480c301e40428625156a172c03881c70b4e3fd468d405f8f0a003c50e800502b601f40c380ff004a04e409b81bd213a23f414381c1156a503431281eb095a028202ec0850e9a00b42028ce915aa474c55589ab0b9606a4a1e4035a13a001439582c1012a11c427b8035192e114200ac08504da004c55c93ad12ea00b2009c005001e000c0c7824d0182056c03e83b301fe347a007c01500260184064805d010e017c034800f0316084409684b904ca03543ce879b18c2038c026819110f234d414b405d80d2004c002805d011a04540df81b10dde06240c88453284a11cc06980ef0b3e20e42bf83010d02185a034c06100be004c0648585001e02e40c582110d8603dc1af87f701aa0d141a3808b032234d4031c5f50bfd018602f87fd0026003c0c5812d02de0c7c8df8ce9105a1f3c10a405f801e004c0c5853f00ab05bc18f8b4c803303f40e481c28027004c00ac00f00b60a4a009c015014e00640ab80ad0026017c031876b0f021e0c40c8061001e029c00c80ad00c6206400a815700be01540968a7b097201a2056c0150032029c0ab853f015a24e45458105153502b600a800f02ae2b345428a3124822a549c291ed1aae42bc8f48bda80bf003c09680de8033029c02f8019001e038c1fa80110539029e02f8015001e001402e81bf011a04540d881890dde034c2298473284a03bc68d94092ae6167a04ecb4b015a1d3455c8a31152a0f243c3878500b22bec361825b125e1c0c29984970f6200dc17c830521de084a048c1b71571017e00a8019001e05046ad805f0a7e)) (q (ReplayFast.packedGroup 6 0x414980090d1e0004004800702be217c1498013010a003ca078001000a1d34001862b133e3f54809804b0a2e1b7417089aa8027002404280130002425c1498709038205f438680f0802726dc000400980021c3405c400780020a4c34780850002425c9238293088e00140c780070582076c0e7905302b5001e2e6825c80030004009818b001e064c00380090a7e06442bf8211004603244bb8b35022600cc37d801f092e260c1a280b30626133c380401380020024041801d0002001c0c8800903c214fc2bf82110041001e0008009050a0004009801b065200240078193042214fc00385850226099466481848037000400d801d8046032200dc007000a004c0b6801d02b611f40008009010e003c02981930a7e1614089937b0b7e035424487332285004e007800103260844004853f000e020c3fe818b01920a0c65e80d5201205da000c0090a7e0004009801b001e00a41dd800703c6034c88e82e68053057440c401b801e00140048013000214fc003940f0036078c0698103223a0ecc5058a83163e4b744b580350a46270200dc00f0012000400280070776056c08d801b10a615cc3fe8c2909f641c200dc009016214fa009c001000a002429f8007001e020c00981e301a6040c1d983f7163e148c3fe8157223a282c542876712d600d43c091b704c60ba2009c0090106003c00380010a7e00141dd815b20262064283895d14162a1431887830426051c015808d022a1bbc533942508e600d446b8d1b0169000600280090026003c29f80070392078c00e80ff011a00a420d816b0036202c000402980260014003800f0392007404681e301fe0ec410b816b29b2000603e847d0001007600280070012003c1c780450a7e078c0b880ff01b600740b989a90199007629f83b107660b14066809b0039008e3fe800880270024003800f000a020c009801503c603fc0b381a700fa03e415c804505de0a440b8401582b6046c0b340138012020c3fe853f001e01dca0787830f0225ac11381b91166004c00a85850b7a008c324865b022621c466484cf0369008e004853f001e4aa408b4015801214fc007878112d61e0ca0782271166004c0d08007151e00d431281eb108a27c2009c00f000a0e445068a110c4a02aa004c0090052003c0048193002606440b78211000e001418f90af17fe2ed401a882d17020ab417281e10f2205b40aa8e09010e46c45898b25007e1fcc1a380370212528434a84391b45004e004816f029e00240b78007001e05b41c7827d000a05b4043825b001e099c66c819b018e086c0b581ac80130024009957d002600249fb4013888e002400a8023000e003c002803b008e004c5454047801207a400a8023000e003c002804f0b96011c046840b02561bbc29e8138802b111c3a68009000e1b5400a8049127225d454291ed0c56404c0eb8fd4809300540048bb50c9a001c49c800524822abc41687e3008d00562d88009000e00145da86470092014400a83f71699014627c88dd1a36187c27781808093003c50b8975248201648578035133500ae512800f141652544fa8d7b0e0a1b34188810b0df500560ad83b3076205e4ae24009888e0024003800f005600544c08a1d158e1b2c8f692dd130600d44e087a50dfe35ec24a89be806b003c0ef8403019e012421840158b621f2c0038015001e503c01a8405215e01644cd8e51019e01261dd80d303c500d600790a0802b001c36a862b0afe404c2d082e123da3f5428b8015135500ae0078005005a004e80983bb1a42078a004c4470012001c0078005025e05b401a838f008a011c7e7802b281e004a023c5cb03521ce2022c07b01f20542015c00702da00aa01ac007001e03447e7816d071e00ac50e8a37156a29e43a581eb0092086c09e80d3035900ae01a800f281e0164015403597fe2ab2015ca151a16280a009ca1d146e2b1c55a8a7912d60112004c447000e05b400780050722503c0048a8b14162894857838f292a101403791b1176a3194047882d15aa47a45928647007e1fcc1a387910212043ca508155046e0ab41728599116600dc0dc8a6702d210e42838aff01e6024a004c00702da003c0028cd9005a099c0cd800b00262ad4004862518d5002e2e581a9001616aa009c1c11a120562005c16b01f21ce2004c74b043605ac09c40078012004c00580350316003c0c981910a7e02e40258211000e00ac34b804701922cd415a81dd0f3a272a025c57f0251011e29f800f032625dc1424007801e00240c980130322002c29f81770ffa001c310894f019100d600480350056032201ac00f0012064c00981910016020c0f0853f0afe08444bb816480571ff4005c00902de0c2400480290012004c0c880b900160014001857f02de274c36191fd174a0ab43fb800500061f2c3a681a504220c7c0f791d30c5a21da005c7cb001205bc0098191001e064c0bb8323171a36cc05c82110d8647f4091829704820b942d888cd11de00ac043800b0be21eec71e81d8805709b418f84fc8027002405c8013005214fc361818b001e064c10887fd019216142de87f701ee0d141a38062805301540c540138012004c0f0802b00520a1400480b9001e064c10885850226007c1a285ff068e16f40284029801200a2015c009002614fc014c30902dd004e0048083002605bc00280730056) (q (ReplayFast.packedGroup 5 0x1c5400580050d1a0fd41938568800b0014000800b001a135c04686ef08a6005c676853e800f000c00080050cd212b40078001000a0024346866b002e1ff400a86970f021e0c00680430a7e004c6678009064e000400280070012100400684d70c561f548f6801080271e443af84e10032000400280070012005c29f800d09ae259c00984ce80330004003800500121e6c3c08783001a135c1c183ae802b00040038009000a1e043c185090a7e19e42458cbd1a1a084c43e804d18c1003e08a800a801b0004001800b001a1c940079009003200541fa838f034e4b540d7400f8002002c33c801b0a7e34cc65e800f089e038c2b5401b80120004346866b005e1d243cc8cce801b000400581bf022a113c2b580170a7e1ff40068508802f000401e800880270014315857f03764a2a008c1b9036a1a4c292860a801f000400b400b8012000409d4009800600042f940038002238c000802f0006003c004800b09ae006c0088509007200040098ddf0ad5004e0b687330aea02dc3c891528023000401c80010036002c0048003005e05b474782690e92066c008801319de1d7a009c0010d1a15ac38e825b0f525094377821b002633cc22740138636175c2e48121029a0102008c003001205b400d87330aea30a40658011023a004a00dc00103ce002e000803900020024001800f005e002c284865d21be000428481d307ee01d200bccc30cf1002e0008009000605b4007802f04ce066c00582a8801f111c000800f001300041c3800302da2322001c0170006000419c80010a1200bc8a980050f5a1ebc00d881907ae002200dc0050c6200260008005000e142401287cc800700040048003000200bc4268017800200140038339005e005c010868d0f0e574400d84d70c561e1400f826a8037000419c802f00421a3400d800918ea1e44018920f003900860008017003600240108039031e0072010c001067200bc26b8749176a198c3308cd3000a001c3158061003f3c54002401d8b9606a42d3807d0a3a346c013401b800200bc33c8ce9002f0004004800f805a00e2004c001070e0ce4361800f09ae00248bc85088013003c00b8009000200143378387005e0f0c0a18618802f001400084d723d60e1a007c001000e00140078387005e0f0c19c90af002e198c33082e512c6009200bc001013d003e0048141088e172c00b4009800200240fb80010cf2003c0008005089e256c1c3400f80020e1c017867907fe039434f4003800600e2004c0010071001e000861a800b06ac000c0070002016c0038001001204fc0008709001e00140088c290196004e0ad807d071e06ba004c16d000f) (ReplayFast.packedGroup 0 0x6002400080070ad6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466049 : (runProg 6 (evenMask 217) (s2466049,get4 s2466049 0) p2466049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h51 h54 h58 h59 h61 h64 h91 h110 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u115 := (R u51 Z2594 51)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466049 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3052,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z4014,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u27 Z1539 27) 32),Z2277⟩,⟨⟨(R u7 Z286 7),Z3359,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,Z4116,Z984,Z984⟩,Z1742,Z2419⟩,⟨⟨Z468,Z3696,Z468,Z468⟩,(R u7 Z1127 7),Z1895,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z625,Z3937,Z625,Z625⟩,Z1415,(R u57 Z2072 57),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3208 u110 110) u118 118) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z850,Z4034,Z850,Z850⟩,(R (R Z1583 u91 91) u96 96),Z2330⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3417,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4135,Z1004,Z1004⟩,Z1777,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z507,Z3813,Z507,Z507⟩,(R u32 Z1172 32),(R (R Z1952 u110 110) u118 118),Z2659⟩,⟨⟨(R u70 Z664 70),Z3958,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 Z3255 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,Z4054,Z884,Z884⟩,(R u1 Z1650 1),Z2351⟩,⟨⟨(R u1 Z382 1),Z3495,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z4158,Z1048,Z1048⟩,Z1828,(R Z2487 u110 110)⟩,⟨⟨Z560,Z3899,Z560,Z560⟩,(R u57 Z1226 57),(R u71 Z1997 71),Z2692⟩,⟨⟨(R u7 Z706 7),Z3976,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1484 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3314 u96 96),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4087,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1707,Z2396⟩,⟨⟨Z434,Z3632,Z434,Z434⟩,(R u54 (R u6 Z1077 6) 54),Z1852,(R u54 Z2560 54)⟩,⟨⟨Z580,Z3919,Z580,Z580⟩,Z1312,Z2033,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z746,Z3996,Z746,Z746⟩,Z1513,Z2261,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u123 Z3086 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z4020,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1544 32),Z2289⟩,⟨⟨(R u7 Z296 7),Z3376,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z989,Z4121,Z989,Z989⟩,Z1746,Z2424⟩,⟨⟨Z474,Z3706,Z474,Z474⟩,(R u71 Z1142 71),(R u6 Z1909 6),Z2647⟩,⟨⟨(R u6 Z635 6),Z3942,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1422 u91 91) u96 96),(R u57 Z2080 57),(R u54 Z2775 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3231,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z860,Z4039,Z860,Z860⟩,(R u32 Z1590 32),Z2334⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3425,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z4139,Z1022,Z1022⟩,(R Z1797 u115 115),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z525 u91 91),Z3820,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1186,(R u7 Z1967 7),Z2664⟩,⟨⟨(R u70 Z676 70),Z3962,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R (R Z2165 u105 105) u110 110),Z2820⟩⟩,⟨⟨⟨Z161,Z3291,Z161,Z161⟩,⟨Z894,Z4059,Z894,Z894⟩,(R Z1661 u161 161),Z2383⟩,⟨⟨(R Z391 u137 137),Z3522,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1055 u69 69),Z4162,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1838,(R u57 Z2497 57)⟩,⟨⟨Z565,Z3903,Z565,Z565⟩,(R u57 Z1234 57),(R u71 Z2003 71),(R Z2697 u115 115)⟩,⟨⟨(R u71 Z720 71),Z3980,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,(R Z2218 u105 105),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3318,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z4103,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1718,Z2404⟩,⟨⟨Z443,Z3642,Z443,Z443⟩,(R u70 Z1095 70),(R Z1874 u5 5),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3923,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1320 u89 89) u122 122),Z2042,(R u54 Z2754 54)⟩,⟨⟨(R u32 Z755 32),Z4000,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1525,Z2265,(R Z2908 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3098,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z814 u145 145),Z4024,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1549,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),Z3384,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,Z4125,Z995,Z995⟩,(R u51 Z1752 51),Z2430⟩,⟨⟨Z481,Z3750,Z481,Z481⟩,(R u71 Z1150 71),(R u6 Z1920 6),(R u51 Z2651 51)⟩,⟨⟨(R u6 Z644 6),Z3946,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,Z2117,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z870,Z4044,Z870,Z870⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2339⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3445,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,Z4144,Z1032,Z1032⟩,Z1803,Z2471⟩,⟨⟨Z529,Z3825,Z529,Z529⟩,Z1202,(R u7 Z1976 7),Z2684⟩,⟨⟨(R u7 Z691 7),Z3966,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1476 u89 89) u125 125),Z2170,Z2830⟩⟩,⟨⟨⟨Z187,Z3296,Z187,Z187⟩,⟨Z898,Z4078,Z898,Z898⟩,(R (R Z1687 u105 105) u113 113),Z2387⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3547,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),Z4166,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1842,(R u57 Z2505 57)⟩,⟨⟨Z570,Z3907,Z570,Z570⟩,Z1277,Z2013,(R u54 Z2703 54)⟩,⟨⟨(R u71 Z727 71),Z3984,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1493 32),Z2253,Z2869⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z4108,Z957,Z957⟩,Z1724,Z2410⟩,⟨⟨Z451,Z3661,Z451,Z451⟩,Z1110,Z1880,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z609,Z3929,Z609,Z609⟩,(R u27 Z1336 27),Z2049,(R u54 Z2758 54)⟩,⟨⟨Z772,Z4006,Z772,Z772⟩,(R Z1530 u96 96),Z2269,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z4029,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1575,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4130,Z1000,Z1000⟩,(R u51 Z1763 51),Z2437⟩,⟨⟨(R u27 Z493 27),Z3756,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1156 71),(R u54 (R u6 Z1925 6) 54),(R u51 Z2655 51)⟩,⟨⟨(R u6 Z651 6),Z3952,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1434,Z2135,(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 Z3244 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z876,Z4049,Z876,Z876⟩,Z1640,Z2343⟩,⟨⟨(R u1 Z373 1),Z3471,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z4149,Z1039,Z1039⟩,(R (R Z1821 u44 44) u164 164),(R Z2483 u110 110)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3895,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R Z1215 u96 96),(R u71 Z1988 71),Z2688⟩,⟨⟨(R u7 Z700 7),Z3972,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1480 u89 89) u125 125),Z2188,Z2840⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3304,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u51 Z905 51),Z4082,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1698,Z2392⟩,⟨⟨Z427,Z3599,Z427,Z427⟩,(R u6 Z1071 6),Z1848,(R u54 Z2548 54)⟩,⟨⟨Z576,Z3915,Z576,Z576⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),Z2022,Z2713⟩,⟨⟨Z735,Z3992,Z735,Z735⟩,Z1499,Z2257,Z2891⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3351,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z975 u28 28) u148 148),Z4112,(R (R Z975 u28 28) u148 148),(R (R Z975 u28 28) u148 148)⟩,Z1731,Z2414⟩,⟨⟨Z459,Z3670,Z459,Z459⟩,(R u7 Z1120 7),Z1886,(R u51 Z2607 51)⟩,⟨⟨Z616,Z3933,Z616,Z616⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),Z2060,(R u54 Z2762 54)⟩,⟨⟨(R Z790 u96 96),Z4010,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 (R u27 Z1535 27) 32),Z2273,(R u123 (R u121 Z3026 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u123 Z3083 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z800 1),Z4015,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 (R u27 Z1540 27) 32),Z2280⟩,⟨⟨(R u7 Z287 7),Z3372,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z4118,Z986,Z986⟩,Z1743,Z2420⟩,⟨⟨Z469,Z3697,Z469,Z469⟩,(R u7 Z1129 7),(R Z1900 u69 69),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R Z627 u69 69),Z3938,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,(R u57 Z2074 57),(R u54 Z2768 54)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z3209 u110 110) u118 118) u122 122) u125 125),Z35,Z35⟩,⟨Z854,Z4036,Z854,Z854⟩,(R (R Z1585 u91 91) u96 96),Z2331⟩,⟨⟨Z315,Z3420,Z315,Z315⟩,⟨Z1011,Z4136,Z1011,Z1011⟩,Z1783,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z513,Z3816,Z513,Z513⟩,(R u32 Z1174 32),Z1958,Z2661⟩,⟨⟨(R u70 Z667 70),Z3959,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 Z3256 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z886,Z4055,Z886,Z886⟩,(R u1 Z1653 1),Z2353⟩,⟨⟨(R u1 Z383 1),Z3517,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z4159,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1831,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z562,Z3900,Z562,Z562⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1999 71),Z2693⟩,⟨⟨(R Z709 u143 143),Z3977,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u32 Z1485 32),(R (R Z2196 u59 59) u171 171),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3315 u96 96),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4088,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1710,Z2398⟩,⟨⟨Z437,Z3633,Z437,Z437⟩,(R u70 Z1086 70),Z1860,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z590,Z3920,Z590,Z590⟩,(R (R Z1317 u89 89) u122 122),Z2034,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u32 Z749 32),Z3997,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1514,Z2262,Z2905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u123 Z3087 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z808 1),Z4021,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1545 27),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 Z297 7),Z3378,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z990,Z4122,Z990,Z990⟩,Z1748,Z2425⟩,⟨⟨(R u27 Z477 27),Z3743,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1144 71),(R u6 Z1912 6),(R u51 Z2648 51)⟩,⟨⟨(R u6 Z638 6),Z3943,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1423 u91 91) u96 96),(R u57 Z2081 57),(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z863,Z4040,Z863,Z863⟩,(R u32 Z1595 32),Z2335⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3427,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z4140,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1798 u115 115),Z2466⟩,⟨⟨(R Z526 u91 91),Z3821,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1190,(R u7 Z1968 7),Z2665⟩,⟨⟨(R Z682 u110 110),Z3963,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1457,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2821⟩⟩,⟨⟨⟨Z162,Z3292,Z162,Z162⟩,⟨Z895,Z4060,Z895,Z895⟩,(R u65 Z1670 65),Z2384⟩,⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z4163,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1839,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z566,Z3904,Z566,Z566⟩,(R u57 Z1235 57),(R u71 Z2004 71),(R Z2698 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3981,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,Z2250,Z2859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3319,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z4104,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1720,Z2406⟩,⟨⟨Z446,Z3644,Z446,Z446⟩,(R u70 Z1097 70),(R Z1875 u5 5),(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R Z602 u5 5),Z3924,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),Z2043,(R u54 Z2755 54)⟩,⟨⟨(R u32 Z758 32),Z4001,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1526,Z2266,(R Z2909 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3104 u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z821 65),Z4025,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1550,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z303 71),Z3385,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z997,Z4127,Z997,Z997⟩,(R u51 Z1754 51),Z2431⟩,⟨⟨(R u27 Z484 27),Z3752,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1152 71),(R u54 (R u6 Z1921 6) 54),(R u51 Z2652 51)⟩,⟨⟨(R u6 Z647 6),Z3947,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1429,Z2122,(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z872,Z4045,Z872,Z872⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3446,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1034,Z4145,Z1034,Z1034⟩,Z1806,Z2480⟩,⟨⟨Z532,Z3854,Z532,Z532⟩,(R Z1210 u96 96),(R u7 Z1977 7),Z2685⟩,⟨⟨(R u7 Z694 7),Z3969,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1477 u89 89) u125 125),Z2181,Z2834⟩⟩,⟨⟨⟨Z188,Z3298,Z188,Z188⟩,⟨(R u27 Z900 27),Z4079,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1693,Z2388⟩,⟨⟨Z421,Z3548,Z421,Z421⟩,⟨(R u6 Z1065 6),Z4167,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1845,(R u57 Z2506 57)⟩,⟨⟨Z573,Z3908,Z573,Z573⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),Z2016,(R u54 Z2704 54)⟩,⟨⟨(R u71 Z729 71),Z3987,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1494 32),Z2254,(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3324,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z958,Z4109,Z958,Z958⟩,Z1725,Z2411⟩,⟨⟨Z453,Z3663,Z453,Z453⟩,(R u7 Z1113 7),Z1881,(R u51 Z2601 51)⟩,⟨⟨Z610,Z3930,Z610,Z610⟩,(R u27 Z1339 27),Z2051,(R u54 Z2759 54)⟩,⟨⟨Z778,Z4007,Z778,Z778⟩,(R Z1531 u96 96),Z2270,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3205 u110 110) u118 118) u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z4030,Z845,Z845⟩,Z1576,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3412,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4131,Z1001,Z1001⟩,Z1768,Z2439⟩,⟨⟨Z496,Z3757,Z496,Z496⟩,Z1158,(R u70 Z1935 70),(R u51 Z2656 51)⟩,⟨⟨(R u6 Z653 6),Z3955,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1442,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3245,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,Z4051,Z878,Z878⟩,(R u1 Z1644 1),Z2345⟩,⟨⟨(R u1 Z376 1),Z3472,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z4150,Z1041,Z1041⟩,(R (R Z1823 u44 44) u164 164),(R Z2484 u110 110)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3896,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1991 71),Z2689⟩,⟨⟨(R u7 Z701 7),Z3973,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2841⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3307,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4083,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1701,Z2393⟩,⟨⟨Z428,Z3602,Z428,Z428⟩,(R u54 (R u6 Z1073 6) 54),Z1849,Z2551⟩,⟨⟨Z577,Z3916,Z577,Z577⟩,Z1306,Z2023,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z739,Z3993,Z739,Z739⟩,Z1500,Z2258,Z2892⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3352,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z976 u28 28) u148 148),Z4113,(R (R Z976 u28 28) u148 148),(R (R Z976 u28 28) u148 148)⟩,Z1733,Z2415⟩,⟨⟨Z460,Z3689,Z460,Z460⟩,(R u7 Z1122 7),Z1889,(R u51 Z2610 51)⟩,⟨⟨Z618,Z3934,Z618,Z618⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),Z2061,(R u54 Z2764 54)⟩,⟨⟨(R Z791 u96 96),Z4011,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1536 32),Z2274,(R u123 (R u121 Z3028 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u123 Z3084 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z802 1),Z4016,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 (R u27 Z1541 27) 32),Z2281⟩,⟨⟨(R u7 Z293 7),Z3373,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z987,Z4119,Z987,Z987⟩,Z1744,Z2421⟩,⟨⟨Z472,Z3699,Z472,Z472⟩,(R u7 Z1130 7),(R Z1901 u69 69),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z3940,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,(R u57 Z2076 57),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3210 u110 110) u118 118) u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z4037,Z856,Z856⟩,(R Z1586 u91 91),Z2332⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3422,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z4137,Z1013,Z1013⟩,(R Z1795 u115 115),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z521 u91 91),Z3817,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u32 Z1178 32),(R u7 Z1962 7),Z2662⟩,⟨⟨(R u70 Z670 70),Z3960,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1453 u61 61) u157 157),Z2158,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3257,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z889,Z4056,Z889,Z889⟩,(R u1 Z1655 1),Z2354⟩,⟨⟨(R u1 Z385 1),Z3519,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z4160,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1836,(R u57 Z2493 57)⟩,⟨⟨Z563,Z3901,Z563,Z563⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2000 71),(R Z2694 u115 115)⟩,⟨⟨(R u71 Z714 71),Z3978,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,(R u123 Z2202 123),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3316 u96 96),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z925,Z4089,Z925,Z925⟩,Z1715,Z2399⟩,⟨⟨Z440,Z3635,Z440,Z440⟩,(R u70 Z1089 70),Z1866,Z2583⟩,⟨⟨Z596,Z3921,Z596,Z596⟩,(R (R Z1318 u89 89) u122 122),Z2035,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u32 Z751 32),Z3998,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1516,Z2263,(R Z2906 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 Z3088 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z809 1),Z4022,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1546 27),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3380,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z4123,Z992,Z992⟩,(R u51 Z1749 51),Z2427⟩,⟨⟨Z478,Z3746,Z478,Z478⟩,(R u71 Z1146 71),(R u54 (R u6 Z1915 6) 54),(R u51 Z2649 51)⟩,⟨⟨(R u6 Z641 6),Z3944,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1424 u91 91) u96 96),(R u57 Z2083 57),(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z866,Z4041,Z866,Z866⟩,(R u32 Z1601 32),Z2336⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3441,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z4142,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1799,Z2467⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,Z1193,(R u7 Z1973 7),Z2666⟩,⟨⟨Z686,Z3964,Z686,Z686⟩,Z1462,(R (R Z2167 u105 105) u122 122),(R u51 Z2823 51)⟩⟩,⟨⟨⟨Z163,Z3293,Z163,Z163⟩,⟨Z896,Z4061,Z896,Z896⟩,(R u65 Z1673 65),Z2385⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4164,Z1057,Z1057⟩,Z1840,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z568,Z3905,Z568,Z568⟩,Z1269,Z2005,Z2700⟩,⟨⟨(R u71 Z723 71),Z3982,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,Z2251,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3320,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z4105,Z951,Z951⟩,Z1721,Z2408⟩,⟨⟨Z448,Z3645,Z448,Z448⟩,(R u70 Z1100 70),(R Z1876 u5 5),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z604 u5 5),Z3925,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1333 27),Z2045,(R u54 Z2756 54)⟩,⟨⟨Z761,Z4002,Z761,Z761⟩,(R Z1528 u96 96),Z2267,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z824 65),Z4027,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1552 27),Z2317⟩,⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z4128,Z998,Z998⟩,(R u51 Z1758 51),Z2433⟩,⟨⟨Z487,Z3753,Z487,Z487⟩,(R u71 Z1153 71),(R u6 Z1923 6),(R u51 Z2653 51)⟩,⟨⟨(R u6 Z648 6),Z3948,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1430,Z2124,Z2808⟩⟩,⟨⟨⟨Z88,(R u123 Z3242 123),Z88,Z88⟩,⟨Z873,Z4046,Z873,Z873⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2341⟩,⟨⟨Z368,Z3469,Z368,Z368⟩,⟨Z1035,Z4146,Z1035,Z1035⟩,Z1812,Z2481⟩,⟨⟨Z538,Z3866,Z538,Z538⟩,(R Z1213 u96 96),(R u7 Z1978 7),Z2686⟩,⟨⟨(R u7 Z695 7),Z3970,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),Z2183,Z2835⟩⟩,⟨⟨⟨Z189,Z3301,Z189,Z189⟩,⟨(R u51 Z902 51),Z4080,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1695,Z2389⟩,⟨⟨Z424,Z3550,Z424,Z424⟩,(R u54 (R u6 Z1067 6) 54),Z1846,Z2541⟩,⟨⟨Z574,Z3911,Z574,Z574⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),Z2017,(R u54 Z2706 54)⟩,⟨⟨(R u71 Z730 71),Z3988,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1496 32),Z2255,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3327,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,Z4110,Z963,Z963⟩,Z1727,Z2412⟩,⟨⟨Z454,Z3665,Z454,Z454⟩,(R u7 Z1116 7),Z1883,(R u51 Z2604 51)⟩,⟨⟨Z612,Z3931,Z612,Z612⟩,(R (R (R u27 Z1343 27) u28 28) u155 155),Z2054,(R u54 Z2760 54)⟩,⟨⟨(R Z786 u96 96),Z4008,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1533 u96 96),Z2271,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z4031,Z847,Z847⟩,(R (R Z1581 u91 91) u96 96),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3413,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4132,Z1002,Z1002⟩,Z1773,Z2444⟩,⟨⟨Z501,Z3810,Z501,Z501⟩,Z1163,(R u70 Z1938 70),(R u51 Z2657 51)⟩,⟨⟨(R Z656 u142 142),Z3956,(R Z656 u142 142),(R Z656 u142 142)⟩,(R Z1449 u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z880,Z4052,Z880,Z880⟩,(R u1 Z1647 1),Z2346⟩,⟨⟨(R u1 Z377 1),Z3488,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1043,Z4151,Z1043,Z1043⟩,(R (R Z1824 u44 44) u164 164),(R Z2485 u110 110)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3897,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R u57 Z1223 57),(R u71 Z1993 71),Z2690⟩,⟨⟨(R u7 Z703 7),Z3974,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1482 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2846⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3312 u96 96),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z909 27),Z4085,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1704,Z2394⟩,⟨⟨Z431,Z3603,Z431,Z431⟩,(R u6 Z1074 6),Z1850,(R u54 Z2553 54)⟩,⟨⟨Z578,Z3917,Z578,Z578⟩,Z1307,Z2025,Z2742⟩,⟨⟨(R u32 Z742 32),Z3994,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1506,Z2259,Z2902⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3353,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z977 u28 28) u148 148),Z4114,(R (R Z977 u28 28) u148 148),(R (R Z977 u28 28) u148 148)⟩,Z1736,Z2416⟩,⟨⟨Z463,Z3690,Z463,Z463⟩,(R u7 Z1124 7),Z1890,(R u51 Z2613 51)⟩,⟨⟨Z619,Z3935,Z619,Z619⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u57 Z2067 57),(R u54 Z2765 54)⟩,⟨⟨Z792,Z4012,Z792,Z792⟩,(R u32 Z1537 32),Z2275,(R u123 (R u121 Z3037 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u123 Z3085 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1543 32),Z2283⟩,⟨⟨(R u7 Z295 7),Z3375,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z4120,Z988,Z988⟩,Z1745,Z2422⟩,⟨⟨Z473,Z3701,Z473,Z473⟩,(R u71 Z1139 71),Z1905,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z633,Z3941,Z633,Z633⟩,Z1421,(R u57 Z2078 57),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3211,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z858,Z4038,Z858,Z858⟩,(R u32 Z1589 32),Z2333⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3424,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z4138,Z1019,Z1019⟩,(R Z1796 u115 115),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z524 u91 91),Z3818,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u32 Z1181 32),(R u7 Z1965 7),Z2663⟩,⟨⟨(R u70 Z673 70),Z3961,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u51 Z2819 51)⟩⟩,⟨⟨⟨Z141,(R Z3261 u125 125),Z141,Z141⟩,⟨Z892,Z4058,Z892,Z892⟩,(R u1 Z1656 1),Z2382⟩,⟨⟨(R u1 Z386 1),Z3521,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1054 u69 69),Z4161,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1837,(R u57 Z2496 57)⟩,⟨⟨Z564,Z3902,Z564,Z564⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2002 71),(R Z2695 u115 115)⟩,⟨⟨(R u71 Z717 71),Z3979,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,(R u123 Z2215 123),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3317,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z4102,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1716,Z2401⟩,⟨⟨Z442,Z3641,Z442,Z442⟩,(R u70 Z1091 70),Z1869,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z599,Z3922,Z599,Z599⟩,(R (R Z1319 u89 89) u122 122),Z2040,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z752,Z3999,Z752,Z752⟩,Z1517,Z2264,(R Z2907 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3095,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z811 1),Z4023,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1547 27),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),Z3382,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z994,Z4124,Z994,Z994⟩,Z1751,Z2429⟩,⟨⟨(R u27 Z480 27),Z3749,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1148 71),(R u6 Z1918 6),(R u51 Z2650 51)⟩,⟨⟨(R u6 Z642 6),Z3945,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1426 u91 91) u96 96),Z2086,(R u54 Z2778 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z868,Z4043,Z868,Z868⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2337⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3443,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1028 u5 5),Z4143,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1800,Z2469⟩,⟨⟨Z528,Z3824,Z528,Z528⟩,Z1196,(R u7 Z1974 7),Z2667⟩,⟨⟨(R u7 Z688 7),Z3965,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u51 Z2824 51)⟩⟩,⟨⟨⟨Z164,Z3295,Z164,Z164⟩,⟨Z897,Z4062,Z897,Z897⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z4165,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1841,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z569,Z3906,Z569,Z569⟩,Z1275,Z2011,(R u54 Z2701 54)⟩,⟨⟨(R u71 Z726 71),Z3983,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1492 32),Z2252,(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3321,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z4106,Z952,Z952⟩,Z1722,Z2409⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,(R Z1105 u118 118),Z1879,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R Z605 u5 5),Z3926,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u27 Z1334 27),Z2048,(R u54 Z2757 54)⟩,⟨⟨Z769,Z4005,Z769,Z769⟩,(R Z1529 u96 96),Z2268,(R Z2911 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u54 Z3178 54),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z4028,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1553 27),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4129,Z999,Z999⟩,(R u51 Z1760 51),Z2435⟩,⟨⟨(R u27 Z490 27),Z3754,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1155 71),(R u54 (R u6 Z1924 6) 54),(R u51 Z2654 51)⟩,⟨⟨(R u6 Z650 6),Z3951,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,Z2126,Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 Z3243 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,Z4047,Z875,Z875⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2342⟩,⟨⟨(R u1 Z370 1),Z3470,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z4148,Z1037,Z1037⟩,(R (R Z1820 u44 44) u164 164),(R Z2482 u110 110)⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3868,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R Z1214 u96 96),(R Z1979 u167 167),Z2687⟩,⟨⟨(R u7 Z697 7),Z3971,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1479 u89 89) u125 125),Z2185,Z2836⟩⟩,⟨⟨⟨Z190,Z3302,Z190,Z190⟩,⟨(R u27 Z903 27),Z4081,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1696,Z2390⟩,⟨⟨Z425,Z3598,Z425,Z425⟩,(R u6 Z1069 6),Z1847,(R u54 Z2547 54)⟩,⟨⟨Z575,Z3912,Z575,Z575⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),Z2019,(R u54 Z2707 54)⟩,⟨⟨(R u71 Z732 71),Z3991,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1497 32),Z2256,Z2890⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3328,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z973 u28 28) u148 148),Z4111,(R (R Z973 u28 28) u148 148),(R (R Z973 u28 28) u148 148)⟩,Z1730,Z2413⟩,⟨⟨Z457,Z3666,Z457,Z457⟩,(R u7 Z1118 7),Z1884,(R u51 Z2606 51)⟩,⟨⟨Z613,Z3932,Z613,Z613⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),Z2059,(R u54 Z2761 54)⟩,⟨⟨(R Z789 u96 96),Z4009,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1534,Z2272,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z4032,Z849,Z849⟩,(R (R Z1582 u91 91) u96 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z313 71),Z3415,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4133,Z1003,Z1003⟩,Z1774,Z2450⟩,⟨⟨Z504,Z3811,Z504,Z504⟩,(R u32 Z1168 32),(R u70 Z1944 70),Z2658⟩,⟨⟨(R u70 Z661 70),Z3957,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 Z3254 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z4053,Z882,Z882⟩,(R u1 Z1649 1),Z2348⟩,⟨⟨(R u1 Z379 1),Z3491,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z4152,Z1045,Z1045⟩,(R (R Z1825 u44 44) u164 164),Z2486⟩,⟨⟨Z554,Z3898,Z554,Z554⟩,(R u57 Z1225 57),(R u71 Z1994 71),Z2691⟩,⟨⟨(R u7 Z704 7),Z3975,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1483 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2847⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3313 u96 96),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u51 Z911 51),Z4086,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1705,Z2395⟩,⟨⟨Z433,Z3613,Z433,Z433⟩,(R u54 (R u6 Z1076 6) 54),Z1851,(R u54 Z2554 54)⟩,⟨⟨Z579,Z3918,Z579,Z579⟩,Z1309,Z2028,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u32 Z745 32),Z3995,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1512,Z2260,Z2903⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3355,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z4115,Z981,Z981⟩,Z1741,Z2418⟩,⟨⟨Z466,Z3691,Z466,Z466⟩,(R u7 Z1126 7),Z1892,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z622,Z3936,Z622,Z622⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u57 Z2070 57),(R u54 Z2766 54)⟩,⟨⟨(R u1 Z795 1),Z4013,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1538 32),Z2276,(R u123 (R (R Z3050 u91 91) u115 115) 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466049 ok2466049)
