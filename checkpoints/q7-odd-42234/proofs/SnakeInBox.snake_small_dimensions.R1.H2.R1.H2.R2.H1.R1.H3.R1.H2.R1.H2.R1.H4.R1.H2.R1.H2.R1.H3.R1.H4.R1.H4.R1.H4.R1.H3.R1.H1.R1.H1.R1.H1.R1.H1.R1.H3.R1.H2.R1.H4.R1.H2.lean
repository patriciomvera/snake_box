import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2458048 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8255299691) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 3211631) (lf 2617548835) (lf 2617548835)) (lf 12685107357) (lf 135804653084887)) (node (node (lf 253959) (lf 140753462165712) (lf 253959) (lf 253959)) (node (lf 1384489) (lf 15301927012) (lf 1384489) (lf 1384489)) (lf 5570617411) (lf 51133398294557)) (node (node (lf 99516339658901) (lf 69826371108926) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 102266661453876) (lf 7449468967) (lf 7449468967)) (lf 1044949476048404616) (lf 122610245099679)) (node (node (lf 102815008776339) (lf 3277077) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228177943) (lf 139654620758136) (lf 4228177943) (lf 4228177943)) (lf 14027448525) (lf 468429893160960036))) (node (node (node (lf 1597587) (lf 129207784521898) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 10200743941) (lf 12013887651) (lf 12013887651)) (lf 4228341807) (lf 14564384981)) (node (node (lf 927837191354318982) (lf 1859795) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 12080783412) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 84023517438318590189256710) (lf 141304359002361) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702701) (lf 126456320278586) (lf 11879702701) (lf 11879702701)) (lf 120410416439491) (lf 53332622835744)) (node (node (lf 6241624093) (lf 3309861) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 5839151123) (lf 61029808136231))) (node (node (node (lf 581639) (lf 69826438324271) (lf 581639) (lf 581639)) (node (lf 99517145063587) (lf 15301640197) (lf 99517145063587) (lf 99517145063587)) (lf 12819341497) (lf 15101272217)) (node (node (lf 3422740499) (lf 1153058410315186360) (lf 3422740499) (lf 3422740499)) (node (lf 129204361715875) (lf 15704662122) (lf 129204361715875) (lf 129204361715875)) (lf 47834057990211) (lf 9298154428528259072156)) (node (node (lf 252219172996694024) (lf 17249018081) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 761933) (lf 9445746397716005126304)) (node (node (lf 6375612447) (lf 3277119) (lf 6375612447) (lf 6375612447)) (lf 4501284810151336230954) (lf 51132995624981) (lf 8781695141208057757862))) (node (node (node (lf 630813) (lf 131407411994831) (lf 630813) (lf 630813)) (node (lf 56627600613411) (lf 10201653272) (lf 56627600613411) (lf 56627600613411)) (lf 12416589985) (lf 121510733373595)) (node (node (lf 46730922074131) (lf 8389615677) (lf 46730922074131) (lf 46730922074131)) (node (lf 499757) (lf 128653061865496) (lf 499757) (lf 499757)) (lf 14564253893) (lf 69825364451359)) (node (node (lf 7969822190145161576596) (lf 3227913) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 270245118056103956) (lf 136354475212896) (lf 270245118056103956) (lf 270245118056103956)) (lf 6375989319) (lf 15369789635)) (node (node (lf 14966841503) (lf 3211601) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 8117540287063797563540) (lf 15638257833)))) (node (node (node (node (lf 286727) (lf 7181459499) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 3342703) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 118211661586583)) (node (node (lf 647199) (lf 1153052362061512880) (lf 647199) (lf 647199)) (node (lf 3837174991453258285064) (lf 15704580202) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 3615931174303144902723) (lf 68725987057749)) (node (node (lf 6641530511650192507012) (lf 141304358953151) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 123157382692916) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 140202699579551)) (node (node (lf 837756402579759250) (lf 3277079) (lf 837756402579759250) (lf 837756402579759250)) (lf 34088618868758) (lf 15101206735) (lf 128108474179749))) (node (node (node (lf 73733) (lf 7181475885) (lf 73733) (lf 73733)) (node (lf 29139809902627) (lf 12080021509) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 136904298930391)) (node (node (lf 401425) (lf 17114800375) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 14228267092) (lf 58827831894059) (lf 58827831894059)) (lf 13758931139) (lf 139103053766813)) (node (node (lf 118208171532435) (lf 17249067257) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879686313) (lf 139650460008506) (lf 11879686313) (lf 11879686313)) (lf 981897982156300482) (lf 141302345490653)) (node (node (lf 14832345243) (lf 3162411) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 14430150867) (lf 495453140528185382))) (node (node (node (lf 1630343) (lf 13503584176538449985582) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 15704342533) (lf 125906229436579) (lf 125906229436579)) (lf 12819308721) (lf 1794139)) (node (node (lf 3025491222364862709779) (lf 8523849851) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053937981860438178) (lf 16912621692) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027736546106338197510) (lf 53332690034767)) (node (node (lf 101715094462613) (lf 3162371) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170899) (lf 138552827412566) (lf 12148170899) (lf 12148170899)) (lf 14027432133) (lf 6913040483)) (node (node (lf 4228112407) (lf 3195205) (lf 4228112407) (lf 4228112407)) (lf 4501284809600976371738) (lf 50583239802900) (lf 1908841))) (node (node (node (lf 1417361) (lf 140203773452495) (lf 1417361) (lf 1417361)) (node (lf 3154436131) (lf 12080701492) (lf 3154436131) (lf 3154436131)) (lf 855787295642878112) (lf 999920078253867210)) (node (node (lf 46731190542357) (lf 17181941948) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 98967321215016) (lf 11879686309) (lf 11879686309)) (lf 14027382921) (lf 105785658228184424664121374)) (node (node (lf 1269787) (lf 3260685) (lf 1269787) (lf 1269787)) (node (lf 103916265447573) (lf 128658162139236) (lf 103916265447573) (lf 103916265447573)) (lf 14027448519) (lf 15504007331)) (node (node (lf 53328528777241) (lf 3277149) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 990910679573102740) (lf 16712016101)))) (node (node (node (node (lf 9518817198302440767492) (lf 4501501008774590709802) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3615787041520735256611) (lf 57349) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12685058205) (lf 135804116066455)) (node (node (lf 1433745) (lf 1007667) (lf 1433745) (lf 1433745)) (node (lf 101716168335525) (lf 16912539772) (lf 101716168335525) (lf 101716168335525)) (lf 15235326147) (lf 68725718556749)) (node (node (lf 1237015) (lf 140204310388927) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 136351522422836) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 9371954918371161129118)) (node (node (lf 1946378261) (lf 3277083) (lf 1946378261) (lf 1946378261)) (lf 3825639449) (lf 1843409) (lf 1044961022799544484))) (node (node (node (lf 1122437) (lf 8389435437) (lf 1122437) (lf 1122437)) (node (lf 29140078370853) (lf 14227767301) (lf 29140078370853) (lf 29140078370853)) (lf 12819325103) (lf 136903762043033)) (node (node (lf 1450129) (lf 17114783959) (lf 1450129) (lf 1450129)) (node (lf 10994736881380318609451) (lf 14630920282) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907840311491) (lf 139103322218701)) (node (node (lf 963857191810515078) (lf 2105599) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466419) (lf 125358553464916) (lf 1466419) (lf 1466419)) (lf 5436448843) (lf 141302345490593)) (node (node (lf 12684861589) (lf 3309867) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 14698602707) (lf 131407143526599))) (node (node (node (lf 11342651529) (lf 16040943823) (lf 11342651529) (lf 11342651529)) (node (lf 125906229502117) (lf 16912449541) (lf 125906229502117) (lf 125906229502117)) (lf 17248542897) (lf 3468402267056396386330)) (node (node (lf 10403111059) (lf 8523833451) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 14430101703) (lf 69825498701911)) (node (node (lf 119309428007063) (lf 3227907) (lf 119309428007063) (lf 119309428007063)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (lf 1695823) (lf 7181492323)) (node (node (lf 10805829783) (lf 3211591) (lf 10805829783) (lf 10805829783)) (lf 103916399648939) (lf 121510599237843) (lf 66527500738601))) (node (node (node (lf 1679493) (lf 16040927441) (lf 1679493) (lf 1679493)) (node (lf 96218610196643) (lf 14228185172) (lf 96218610196643) (lf 96218610196643)) (lf 1153025970560958624) (lf 999919527894007962)) (node (node (lf 83418980732527781374738436) (lf 140754468700348) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 119858042454056) (lf 1433647) (lf 1433647)) (lf 15638077637) (lf 123710025195679)) (node (node (lf 10404224882845128286226) (lf 3211535) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163571348) (lf 128658296356966) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972619) (lf 1876069)) (node (node (lf 10805829785) (lf 3342687) (lf 10805829785) (lf 10805829785)) (lf 68723570860077) (lf 47834326425623) (lf 136904835899561)))) (node (node (node (node (lf 1204359) (lf 129207851638955) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 139269) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 9076770979996205891734)) (node (node (lf 1695879) (lf 67076786634802) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 10201735192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235375299) (lf 123709890978005)) (node (node (lf 47830836387863) (lf 1153061708850118846) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 117660227125306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509478091) (lf 53332690051105)) (node (node (lf 4093911069) (lf 3277089) (lf 4093911069) (lf 4093911069)) (lf 8120639513) (lf 5704933443) (lf 57731273482279))) (node (node (node (lf 1105927) (lf 69826438324327) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 14630469637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17114325151) (lf 16711885013)) (node (node (lf 1812111379) (lf 136905775456473) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 15302008932) (lf 102815948431523) (lf 102815948431523)) (lf 15369674949) (lf 9298167940976811344076)) (node (node (lf 31338296188951) (lf 17249050873) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187603) (lf 138552693194836) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 123709890896033)) (node (node (lf 1302559) (lf 3178813) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 14698569875) (lf 131407143297191))) (node (node (node (lf 630801) (lf 16040911023) (lf 630801) (lf 630801)) (node (lf 8412526040113556504708) (lf 1187847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248526521) (lf 4501428942383386017818)) (node (node (lf 14161240211) (lf 8255266875) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 127008023044291) (lf 52232909938767)) (node (node (lf 119309428007061) (lf 3326211) (lf 119309428007061) (lf 119309428007061)) (node (lf 2213861519564692815892) (lf 139652607492186) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 7449747535) (lf 7181459491)) (node (node (lf 12819095707) (lf 3195211) (lf 12819095707) (lf 12819095707)) (lf 105015911276699) (lf 121510599237829) (lf 15638257893))) (node (node (node (lf 918828892453732484) (lf 16040730801) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 783718705347707014) (lf 14630838362) (lf 783718705347707014) (lf 783718705347707014)) (lf 5033730115) (lf 68725987057755)) (node (node (lf 117108257235091) (lf 69826438225983) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 128654135607336) (lf 3154468903) (lf 3154468903)) (lf 15638143185) (lf 140202833862863)) (node (node (lf 120407194837147) (lf 3326223) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228325415) (lf 136355146301546) (lf 4228325415) (lf 4228325415)) (lf 16040845519) (lf 55531981545509)) (node (node (lf 15100813469) (lf 3178861) (lf 15100813469) (lf 15100813469)) (lf 11658617006051033448476) (lf 47834259308566) (lf 1908905))))) (node (node (node (node (node (lf 286725) (lf 7449960523) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 3244399) (lf 2885984291) (lf 2885984291)) (lf 16980091067) (lf 122610110881943)) (node (node (lf 385031) (lf 140753462165680) (lf 385031) (lf 385031)) (node (lf 22542605918217) (lf 15435874311) (lf 22542605918217) (lf 22542605918217)) (lf 6644359235) (lf 68725718605901)) (node (node (lf 117108525703317) (lf 572024230268092478) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 116560312827956) (lf 7449600047) (lf 7449600047)) (lf 1044953874094915720) (lf 140202699612367)) (node (node (lf 120407194820755) (lf 3162391) (lf 120407194820755) (lf 120407194820755)) (node (lf 34088618967078) (lf 139654889193596) (lf 34088618967078) (lf 34088618967078)) (lf 14027448525) (lf 128108474425541))) (node (node (node (lf 1597603) (lf 1071985919098699946) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 10201636888) (lf 15235113123) (lf 15235113123)) (lf 4228341791) (lf 136903762043093)) (node (node (lf 1187857) (lf 1859763) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 12482723857) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 139103053766869)) (node (node (lf 87421443301523) (lf 17249067261) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702697) (lf 128655343566906) (lf 11879702697) (lf 11879702697)) (lf 129206509461699) (lf 53332488618016)) (node (node (lf 10805813403) (lf 3211559) (lf 10805813403) (lf 10805813403)) (lf 12416622761) (lf 6107586627) (lf 495453140528414790))) (node (node (node (lf 1122439) (lf 69826438291535) (lf 1122439) (lf 1122439)) (node (lf 125905424130211) (lf 15301910628) (lf 125905424130211) (lf 125905424130211)) (lf 12819341489) (lf 136904298930329)) (node (node (lf 5570224147) (lf 1153058410315055288) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 16643981329) (lf 129205167055019) (lf 129205167055019)) (lf 56630687883331) (lf 9298167940976408625308)) (node (node (lf 252219172996677640) (lf 2105593) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 3959840787) (lf 126458199326806) (lf 3959840787) (lf 3959840787)) (lf 14027432139) (lf 9445746397715736690848)) (node (node (lf 2080595991) (lf 3309887) (lf 2080595991) (lf 2080595991)) (lf 4501284810151336230938) (lf 46734814781461) (lf 9076843046387410583718))) (node (node (node (lf 630829) (lf 131407411994799) (lf 630829) (lf 630829)) (node (lf 3154452519) (lf 11274616839) (lf 3154452519) (lf 3154452519)) (lf 17248493745) (lf 122610245066907)) (node (node (lf 46731190509587) (lf 8389369917) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 15637995717) (lf 69825364418639)) (node (node (lf 7969822186296669536392) (lf 3178765) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 270246767524872212) (lf 138553498501216) (lf 270246767524872212) (lf 270246767524872212)) (lf 7449731143) (lf 15369789603)) (node (node (lf 8191210140627843104918) (lf 3342673) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 990910679573217428) (lf 16712016103)))) (node (node (node (node (lf 286739) (lf 61030076801099) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 3252619) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 135804653068487)) (node (node (lf 647215) (lf 140753059315888) (lf 647215) (lf 647215)) (node (lf 3837174995301750325256) (lf 16643981319) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 13356277955) (lf 53332555767837)) (node (node (lf 7822122132367603810436) (lf 141304358887647) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 125356405981236) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 9371954918371161194702)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (lf 34088216215574) (lf 15101206733) (lf 127558718603460))) (node (node (node (lf 172037) (lf 8389484621) (lf 172037) (lf 172037)) (node (lf 55528088969251) (lf 12080685108) (lf 55528088969251) (lf 55528088969251)) (lf 8523341871) (lf 123709622509721)) (node (node (lf 663569) (lf 16712130791) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 14362001425) (lf 58827831861283) (lf 58827831861283)) (lf 14295802051) (lf 123709890928845)) (node (node (lf 711652314142883974) (lf 141304358969569) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879686313) (lf 117661971955796) (lf 11879686313) (lf 11879686313)) (lf 1053955576194228418) (lf 123710025179345)) (node (node (lf 10805813397) (lf 3195179) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 14698586323) (lf 495452590436827174))) (node (node (node (lf 1122313) (lf 13503584176538181550126) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 15704563818) (lf 99517413531813) (lf 99517413531813)) (lf 12819308705) (lf 52233044189211)) (node (node (lf 10134659219) (lf 8389615723) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 17046683665) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13893165251) (lf 69825498701915)) (node (node (lf 119307280507029) (lf 3187075) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824099) (lf 139652339056726) (lf 12550824099) (lf 12550824099)) (lf 14832771277) (lf 7181475939)) (node (node (lf 6375596055) (lf 3227973) (lf 6375596055) (lf 6375596055)) (lf 105016045559987) (lf 46734747664404) (lf 66527500755045))) (node (node (node (lf 1679505) (lf 140203773452463) (lf 1679505) (lf 1679505)) (node (lf 6912532515) (lf 12482723847) (lf 6912532515) (lf 6912532515)) (lf 1153025970829459632) (lf 999920078253867162)) (node (node (lf 46732801155093) (lf 140754468700348) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 15638143175) (lf 123710025195735)) (node (node (lf 50031738724379) (lf 3293453) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973625493) (lf 136354743648356) (lf 101716973625493) (lf 101716973625493)) (lf 14966989007) (lf 15772442819)) (node (node (lf 10625473221738958618640) (lf 3342685) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504365) (lf 1761367) (lf 1908965)))) (node (node (node (node (lf 1204357) (lf 131407411962059) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1105925) (lf 11208532131) (lf 11208532131)) (lf 16980091061) (lf 9076798002144061571270)) (node (node (lf 1695889) (lf 811091) (lf 1695889) (lf 1695889)) (node (lf 92919941079177) (lf 17046683655) (lf 92919941079177) (lf 92919941079177)) (lf 13624729795) (lf 68725718556701)) (node (node (lf 1677910035) (lf 140204310257855) (lf 1677910035) (lf 1677910035)) (node (lf 12819226791) (lf 138550545711156) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 9371954918370892693662)) (node (node (lf 4093878299) (lf 3178785) (lf 4093878299) (lf 4093878299)) (lf 8120639541) (lf 1728595) (lf 125909249589412))) (node (node (node (lf 1220741) (lf 1639368545190641708) (lf 1220741) (lf 1220741)) (node (lf 55528357437477) (lf 14228168788) (lf 55528357437477) (lf 55528357437477)) (lf 12819325087) (lf 15101272277)) (node (node (lf 1712273) (lf 16577781975) (lf 1712273) (lf 1712273)) (node (lf 96218878664867) (lf 15033171985) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 139103322218653)) (node (node (lf 1253401) (lf 17249067233) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 126458065109076) (lf 434227) (lf 434227)) (lf 5167996997) (lf 123709890961617)) (node (node (lf 14832345237) (lf 3178801) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 14430134467) (lf 131407143526567))) (node (node (node (lf 6198790635083801870468) (lf 16040943791) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 16912523388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248542881) (lf 4501428942933745877018)) (node (node (lf 12013723795) (lf 8523833435) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 15503843527) (lf 53332690001951)) (node (node (lf 88520954912905) (lf 3252619) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661834773) (lf 128657491050586) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 6913024067)) (node (node (lf 12819112095) (lf 3227975) (lf 12819112095) (lf 12819112095)) (lf 103916399648923) (lf 119311307530437) (lf 1621353597059760168))) (node (node (node (lf 1417373) (lf 16040927409) (lf 1417373) (lf 1417373)) (node (lf 127004935774371) (lf 14362001415) (lf 127004935774371) (lf 127004935774371)) (lf 1153024871049330848) (lf 1810525)) (node (node (lf 83418980840616371454885892) (lf 2089087) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719399) (lf 123156577386536) (lf 3288719399) (lf 3288719399)) (lf 14027366537) (lf 123710025162959)) (node (node (lf 10404368998033204142098) (lf 3244303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 828761849185206420) (lf 136354877866086) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040714443) (lf 7047258211)) (node (node (lf 123705863954585) (lf 3228003) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 52232641372183) (lf 15638241449)))) (node (node (node (node (lf 1335431) (lf 130857656139978) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 1187845) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 9076798002144061472918)) (node (node (lf 1433759) (lf 2023651) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 11274616849) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8338874188302428700867) (lf 123709890977997)) (node (node (lf 5838675991) (lf 1153061708849987774) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 53332622934096)) (node (node (lf 6241394717) (lf 3178789) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 5704933395) (lf 61029942616103))) (node (node (node (lf 73735) (lf 61030076833871) (lf 73735) (lf 73735)) (node (lf 88255274378863047984037892) (lf 14630821978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 14564368537)) (node (node (lf 3422724115) (lf 141303956054201) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 15435874321) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 8265136760400524181660)) (node (node (lf 18143619751945) (lf 17249050849) (lf 18143619751945) (lf 18143619751945)) (node (lf 483379) (lf 139652204838996) (lf 483379) (lf 483379)) (lf 663629) (lf 9445746397716005191888)) (node (node (lf 2214846491) (lf 3195197) (lf 2214846491) (lf 2214846491)) (lf 33539064487963) (lf 8043744303020015894674) (lf 135805189808295))) (node (node (node (lf 237573) (lf 17114718415) (lf 237573) (lf 237573)) (node (lf 8412526040113757855876) (lf 1105937) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685025441) (lf 122610379350227)) (node (node (lf 7748434236364146507923) (lf 8255135803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 401453) (lf 123155503644696) (lf 401453) (lf 401453)) (lf 127008023109831) (lf 69825364451415)) (node (node (lf 119309428072601) (lf 3350935) (lf 119309428072601) (lf 119309428072601)) (node (lf 270246767524986916) (lf 125359358771296) (lf 270246767524986916) (lf 270246767524986916)) (lf 5302214727) (lf 106993846205060452603936802)) (node (node (lf 14966579355) (lf 3244363) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 121510599237781) (lf 128108608659625))) (node (node (node (lf 253969) (lf 17248886993) (lf 253969) (lf 253969)) (node (lf 1035920284480454790) (lf 15033171975) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5570601027) (lf 53332555816989)) (node (node (lf 99516339626131) (lf 69827176546398) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 136350717116456) (lf 4228243499) (lf 4228243499)) (lf 15638077577) (lf 140202833862815)) (node (node (lf 102814874558611) (lf 3178773) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228276263) (lf 138554169589866) (lf 4228276263) (lf 4228276263)) (lf 8781650092566125297862) (lf 7047258181)) (node (node (lf 15100813465) (lf 3309933) (lf 15100813465) (lf 15100813465)) (lf 11658900734477227884572) (lf 51682885550102) (lf 16712016041))))) (node (node (node (node (node (lf 548869) (lf 7449960491) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 3285391) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 135804250415303)) (node (node (lf 647175) (lf 130857454665904) (lf 647175) (lf 647175)) (node (lf 2066251531580122365960) (lf 15436144742) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5570650179) (lf 68725718605853)) (node (node (lf 117110136316053) (lf 141304358953199) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 117659824472116) (lf 11879702699) (lf 11879702699)) (lf 1044953874766020744) (lf 140202699612319)) (node (node (lf 120409073901723) (lf 3211543) (lf 120409073901723) (lf 120409073901723)) (lf 34088618967062) (lf 15101206735) (lf 128108474425509))) (node (node (node (lf 873787397950718084) (lf 8389484645) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 11274616837) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341883) (lf 119311441764505)) (node (node (lf 139273) (lf 1728691) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 12483436602) (lf 58827831877675) (lf 58827831877675)) (lf 11953868503918561476612) (lf 121510733455517)) (node (node (lf 118207768879251) (lf 141304359002337) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702697) (lf 136351925076026) (lf 11879702697) (lf 11879702697)) (lf 129207314800843) (lf 123710025212121)) (node (node (lf 10537361557) (lf 3227943) (lf 10537361557) (lf 10537361557)) (lf 12416622745) (lf 6107586579) (lf 495453140528414758))) (node (node (node (lf 1237127) (lf 69826438291503) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 15435874309) (lf 99517413499043) (lf 99517413499043)) (lf 12819341473) (lf 16711884953)) (node (node (lf 3422773267) (lf 1121531562716496056) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 16644186232) (lf 129205167022243) (lf 129205167022243)) (lf 56630687948871) (lf 1826911)) (node (node (lf 88520954929301) (lf 17249018081) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 128657222615126) (lf 12550840499) (lf 12550840499)) (lf 13758980293) (lf 9445746396616225063072)) (node (node (lf 4228112411) (lf 3350935) (lf 4228112411) (lf 4228112411)) (lf 4501284810151336165402) (lf 51132995510293) (lf 9076870068535266164902))) (node (node (node (lf 9887797121271134814212) (lf 140203773485263) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628003282983) (lf 11275395112) (lf 56628003282983) (lf 56628003282983)) (lf 17248493729) (lf 122610245001371)) (node (node (lf 46732801122323) (lf 68727664771132) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 14564335815) (lf 69825364418591)) (node (node (lf 7969822190145161576584) (lf 3195149) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996995733) (lf 139653010145376) (lf 103915996995733) (lf 103915996995733)) (lf 7449862223) (lf 15772475619)) (node (node (lf 1318945) (lf 3277139) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 972894631594852500) (lf 136904835915945)))) (node (node (node (node (lf 548883) (lf 61030076801067) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 3187075) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 122609976533143)) (node (node (lf 9961593105864873607174) (lf 1007715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3837174995301750308872) (lf 16644104312) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 13624713411) (lf 68725987057741)) (node (node (lf 7822230220957683957892) (lf 141304358756543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 126455917625396) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 8265145767599913156766)) (node (node (lf 981886983818403986) (lf 3195163) (lf 981886983818403986) (lf 981886983818403986)) (lf 1515577) (lf 1712333) (lf 127558718603428))) (node (node (node (lf 303109) (lf 8389484589) (lf 303109) (lf 303109)) (node (lf 29140078338083) (lf 12482723845) (lf 29140078338083) (lf 29140078338083)) (lf 8523341855) (lf 16711885015)) (node (node (lf 1187977) (lf 16712130775) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 14362484822) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15369543875) (lf 139103322218709)) (node (node (lf 963853893275631750) (lf 17249067257) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1450157) (lf 119860995244116) (lf 1450157) (lf 1450157)) (lf 1053962173398221003) (lf 141302345490649)) (node (node (lf 12684894365) (lf 3244331) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 14295916739) (lf 128108608643271))) (node (node (node (lf 9739988966106397196292) (lf 16040943847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692598437) (lf 16643981317) (lf 125905692598437) (lf 125905692598437)) (lf 17248542905) (lf 51133398278171)) (node (node (lf 10403094675) (lf 8389615707) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 17046839422) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14430036163) (lf 53332690034719)) (node (node (lf 88520954929289) (lf 3195139) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824083) (lf 123159932829786) (lf 12550824083) (lf 12550824083)) (lf 14832738501) (lf 6778806339)) (node (node (lf 6375858207) (lf 3342661) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 414377900465750036) (lf 57731273498665))) (node (node (node (lf 1286277) (lf 9372022478413690945710) (lf 1286277) (lf 1286277)) (node (lf 6912598055) (lf 12483354682) (lf 6912598055) (lf 6912598055)) (lf 1153025970829459616) (lf 999920078253801626)) (node (node (lf 46732801187861) (lf 140754468700348) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (lf 15637995657) (lf 123710025195727)) (node (node (lf 50031738740763) (lf 3326221) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996881045) (lf 138553766936676) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 15772442787)) (node (node (lf 10625756950164884652048) (lf 3162463) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 33539064504349) (lf 52232641470535) (lf 15638241449)))) (node (node (node (node (lf 1335429) (lf 131407411962027) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1089543) (lf 11476967587) (lf 11476967587)) (lf 16980091053) (lf 8191327264458147414166)) (node (node (lf 1302663) (lf 811059) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 17046757502) (lf 128104984289445) (lf 128104984289445)) (lf 15235342531) (lf 105180088500219139439820828)) (node (node (lf 47830433718291) (lf 140203773386943) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 139650057355316) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063703115) (lf 9371950412022486253726)) (node (node (lf 6241361947) (lf 3211553) (lf 6241361947) (lf 6241361947)) (lf 3825541145) (lf 5839167571) (lf 127558718357668))) (node (node (node (lf 1351813) (lf 1639378441197944876) (lf 1351813) (lf 1351813)) (node (lf 55528894308389) (lf 14362001413) (lf 55528894308389) (lf 55528894308389)) (lf 17114325179) (lf 136904298930389)) (node (node (lf 1204243) (lf 1144050661371723990) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 15033573472) (lf 102816082665643) (lf 102816082665643)) (lf 14295867589) (lf 139103053717709)) (node (node (lf 18143619768341) (lf 17249050873) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 128657088397396) (lf 3959857203) (lf 3959857203)) (lf 630859) (lf 141302345474265)) (node (node (lf 14832607389) (lf 3211569) (lf 14832607389) (lf 14832607389)) (lf 1116994424494424216) (lf 14430134419) (lf 135805726941383))) (node (node (node (lf 237585) (lf 17114718439) (lf 237585) (lf 237585)) (node (lf 8412490009117514285188) (lf 17046683653) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12685090993) (lf 4501428942933745811482)) (node (node (lf 14161207443) (lf 8523833403) (lf 14161207443) (lf 14161207443)) (node (lf 4094009387) (lf 116558433779736) (lf 4094009387) (lf 4094009387)) (lf 15503909063) (lf 69825498701903)) (node (node (lf 119307817394325) (lf 3260675) (lf 119307817394325) (lf 119307817394325)) (node (lf 29140480991253) (lf 136354072559706) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 6913024035)) (node (node (lf 14966595743) (lf 3342663) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 121510330785989) (lf 15638257893))) (node (node (node (lf 1679517) (lf 17248936145) (lf 1679517) (lf 1679517)) (node (lf 127005338443943) (lf 14362402902) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 53332555817045)) (node (node (lf 86321931657363) (lf 69827243663423) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 125355600674856) (lf 4228259887) (lf 4228259887)) (lf 15638143173) (lf 140202833862871)) (node (node (lf 87421711769747) (lf 3260687) (lf 87421711769747) (lf 87421711769747)) (node (lf 846776247694688404) (lf 138553901154406) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966972615) (lf 6778806341)) (node (node (lf 15100813471) (lf 3309923) (lf 15100813471) (lf 15100813471)) (lf 68723570810925) (lf 51682885648454) (lf 2040041)))) (node (node (node (node (lf 1597575) (lf 130857656139946) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 1089553) (lf 12013854883) (lf 12013854883)) (lf 9298010295745849426076) (lf 9076798001593970114710)) (node (node (lf 1695903) (lf 2023635) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 11275477032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 139103322218715)) (node (node (lf 5838659603) (lf 1153061708313116862) (lf 5838659603) (lf 5838659603)) (node (lf 1369121227842879504) (lf 123157785346106) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 129206375243971) (lf 53332622934048)) (node (node (lf 4093878293) (lf 3195173) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 6107619411) (lf 61029808365639))) (node (node (node (lf 188423) (lf 61030076833839) (lf 188423) (lf 188423)) (node (lf 88255274414894044227608580) (lf 15033171973) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 140200551866527) (lf 136903762026649)) (node (node (lf 5570207763) (lf 136904835801273) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 15436226662) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 9298167940976811344028)) (node (node (lf 252219172996694036) (lf 2105597) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 417827) (lf 119861129461846) (lf 417827) (lf 417827)) (lf 6241755205) (lf 8302034753247350751392)) (node (node (lf 2214846487) (lf 3277117) (lf 2214846487) (lf 2214846487)) (lf 33539064422427) (lf 1744981) (lf 9076870068535266394310))) (node (node (node (lf 368645) (lf 17114718383) (lf 368645) (lf 368645)) (node (lf 1368103) (lf 1187975) (lf 1368103) (lf 1368103)) (lf 17248526513) (lf 122610379350219)) (node (node (lf 1220629) (lf 2072701) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 8486466157489704943750) (lf 52232909938719)) (node (node (lf 6789122479188201341064) (lf 3178761) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 270246767524986900) (lf 126458870415456) (lf 270246767524986900) (lf 270246767524986900)) (lf 6375989323) (lf 15504023779)) (node (node (lf 12819095703) (lf 3342667) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 121510330671253) (lf 16712016103))) (node (node (node (lf 385041) (lf 17248886961) (lf 385041) (lf 385041)) (node (lf 1035923583082487942) (lf 15033491552) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6644342851) (lf 51133398294605)) (node (node (lf 117108525670547) (lf 69827176546366) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 138549740404776) (lf 7449468971) (lf 7449468971)) (lf 1044953874766020804) (lf 122610245099727)) (node (node (lf 120407060603027) (lf 3195157) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228276247) (lf 139653681234026) (lf 4228276247) (lf 4228276247)) (lf 1712209) (lf 57731139018789)) (node (node (lf 8264866511433774596240) (lf 3342701) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685107381) (lf 423386199232135190) (lf 1925227))))) (node (node (node (node (node (lf 155655) (lf 7181459531) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 3309935) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 135804250415255)) (node (node (lf 385055) (lf 140753461969072) (lf 385055) (lf 385055)) (node (lf 3837174995301750325284) (lf 15704342535) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 6644392003) (lf 53332555767885)) (node (node (lf 117110136348821) (lf 141304358953183) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 119858847760436) (lf 11879702695) (lf 11879702695)) (lf 1044953874766004360) (lf 140202699579599)) (node (node (lf 120409073868947) (lf 3227927) (lf 120409073868947) (lf 120409073868947)) (lf 30789681332246) (lf 1712335) (lf 125909316706469))) (node (node (node (lf 1089541) (lf 7181475917) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 11275378728) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 15101272279)) (node (node (lf 270353) (lf 135255098540210) (lf 270353) (lf 270353)) (node (lf 58827026554915) (lf 14227767313) (lf 58827026554915) (lf 58827026554915)) (lf 11953940561512599404548) (lf 139103053766861)) (node (node (lf 118208171548823) (lf 17249067261) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450159) (lf 138550948364346) (lf 1450159) (lf 1450159)) (lf 129207314768067) (lf 123710025212113)) (node (node (lf 12684861595) (lf 3309863) (lf 12684861595) (lf 12684861595)) (lf 16711622837) (lf 102157552558725185994768402) (lf 468430992672604198))) (node (node (node (lf 1368199) (lf 13503516619794991923246) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 15436128358) (lf 125905692565667) (lf 125905692565667)) (lf 17248542909) (lf 9150593986187843240088)) (node (node (lf 5570256915) (lf 1153058409375531192) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 16912449553) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027664488512300269574) (lf 53332690034775)) (node (node (lf 84122774184073) (lf 2105569) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 136353804124246) (lf 12148170915) (lf 12148170915)) (lf 14832738507) (lf 1859683)) (node (node (lf 6375596059) (lf 3178821) (lf 6375596059) (lf 6375596059)) (lf 4501275802401721630746) (lf 50583239802948) (lf 9076870067985174806694))) (node (node (node (lf 1286289) (lf 140203773485231) (lf 1286289) (lf 1286289)) (node (lf 6912548903) (lf 12080021511) (lf 6912548903) (lf 6912548903)) (lf 17248428193) (lf 120410684874907)) (node (node (lf 29139004497941) (lf 17181941980) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 15638077639) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161560200) (lf 3244301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 99517816152213) (lf 126459138850916) (lf 99517816152213) (lf 99517816152213)) (lf 14027448523) (lf 15504007363)) (node (node (lf 53328528793625) (lf 3342675) (lf 53328528793625) (lf 53328528793625)) (lf 855786745484361882) (lf 990909030104334484) (lf 15638257833)))) (node (node (node (node (lf 548899) (lf 58830516477995) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 3219847) (lf 6644129827) (lf 6644129827)) (lf 12685058221) (lf 135804653068439)) (node (node (lf 1302673) (lf 1007699) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 16912449543) (lf 97318121824421) (lf 97318121824421)) (lf 14161584323) (lf 68725987057693)) (node (node (lf 7822230220957885309060) (lf 140204310388959) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 128654940913716) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 9371954918371161194654)) (node (node (lf 1286173) (lf 3244315) (lf 1286173) (lf 1286173)) (lf 3825639465) (lf 15101206733) (lf 1044961022799544484))) (node (node (node (lf 565253) (lf 8389435469) (lf 565253) (lf 565253)) (node (lf 55528894275619) (lf 12483338298) (lf 55528894275619) (lf 55528894275619)) (lf 11732696719070832476190) (lf 14564384921)) (node (node (lf 1319057) (lf 17114783975) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 14630469649) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747289283) (lf 123709890928797)) (node (node (lf 963857191877664902) (lf 17249067233) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1450153) (lf 123159530176596) (lf 1450153) (lf 1450153)) (lf 1679437) (lf 123710025113761)) (node (node (lf 14832378013) (lf 3260715) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 14295916691) (lf 135805726957799))) (node (node (node (lf 9740061023700435124228) (lf 17114718443) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125906229469349) (lf 16644087928) (lf 125906229469349) (lf 125906229469349)) (lf 12819243169) (lf 4501428942933745877066)) (node (node (lf 14161191059) (lf 8389615675) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064422562) (lf 92369177608216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15503777987) (lf 53332690001999)) (node (node (lf 119307817394327) (lf 3219847) (lf 119307817394327) (lf 119307817394327)) (node (lf 837768498751226002) (lf 125358956118106) (lf 837768498751226002) (lf 837768498751226002)) (lf 990906280989769924) (lf 6778806307)) (node (node (lf 10805829787) (lf 3162439) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 50583239688212) (lf 66527500754985))) (node (node (node (lf 1417349) (lf 17248936169) (lf 1417349) (lf 1417349)) (node (lf 88859811084653856798556166) (lf 14227767303) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1153025970829394080) (lf 990912328639266970)) (node (node (lf 83417800140907063963435012) (lf 16980345020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846773498580123812) (lf 117659019165736) (lf 846773498580123812) (lf 846773498580123812)) (lf 14564335813) (lf 140202833862875)) (node (node (lf 50031738707987) (lf 3162383) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571364) (lf 139653278580836) (lf 846777897163571364) (lf 846777897163571364)) (lf 13893198023) (lf 8634112179769926238370)) (node (node (lf 10805829789) (lf 3318163) (lf 10805829789) (lf 10805829789)) (lf 68723570860085) (lf 52232641470487) (lf 16712016101)))) (node (node (node (node (lf 1597573) (lf 131407411765419) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1106053) (lf 12013838499) (lf 12013838499)) (lf 16980091037) (lf 9076798002144061571222)) (node (node (lf 1433735) (lf 679987) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 10200743953) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161633475) (lf 105181121531399715726917660)) (node (node (lf 2080579607) (lf 1153061708850118878) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 116560715481146) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 1843297)) (node (node (lf 2214830101) (lf 3244321) (lf 2214830101) (lf 2214830101)) (lf 8120639529) (lf 6107603027) (lf 1892455))) (node (node (node (lf 1613957) (lf 1957999) (lf 1613957) (lf 1613957)) (node (lf 55528894341157) (lf 14362386518) (lf 55528894341157) (lf 55528894341157)) (lf 17114325167) (lf 123709622493337)) (node (node (lf 1543675923) (lf 2039929) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 15301640209) (lf 129204361732267) (lf 129204361732267)) (lf 15369609413) (lf 139103053717661)) (node (node (lf 18143619768329) (lf 141304224751841) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 136353669906516) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 123709890961569)) (node (node (lf 8117414157133615939732) (lf 3309873) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 14698569923) (lf 135805726941351))) (node (node (node (lf 368657) (lf 16040911055) (lf 368657) (lf 368657)) (node (lf 8412526037914533249156) (lf 17046741118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12685090977) (lf 4501419935184131276826)) (node (node (lf 12013756563) (lf 8255266907) (lf 12013756563) (lf 12013756563)) (node (lf 368683) (lf 117657945423896) (lf 368683) (lf 368683)) (lf 127007486173379) (lf 69825498701855)) (node (node (lf 119307280490633) (lf 3285391) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661720085) (lf 138553095848026) (lf 33538661720085) (lf 33538661720085)) (lf 6376005711) (lf 7181459523)) (node (node (lf 10671579287) (lf 3162443) (lf 10671579287) (lf 10671579287)) (lf 105015911276715) (lf 117112149942421) (lf 136904835916005))) (node (node (node (lf 1679533) (lf 17248936113) (lf 1679533) (lf 1679533)) (node (lf 127005338427555) (lf 14630469639) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 53332555817037)) (node (node (lf 99516071190675) (lf 69827243532351) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 126455112319016) (lf 7449485359) (lf 7449485359)) (lf 15637979273) (lf 123710025162911)) (node (node (lf 102815008792731) (lf 3293455) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 139653412798566) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714439) (lf 6778806309)) (node (node (lf 10805813401) (lf 3178857) (lf 10805813401) (lf 10805813401)) (lf 68723570810909) (lf 51682885648406) (lf 16712016041)))) (node (node (node (node (lf 1335443) (lf 130857655943338) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 1187973) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 123709622509781)) (node (node (lf 1695919) (lf 2023603) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 12080021521) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412128323) (lf 123709890977949)) (node (node (lf 5838725143) (lf 1148553160883421374) (lf 5838725143) (lf 5838725143)) (node (lf 11879702701) (lf 125356808634426) (lf 11879702701) (lf 11879702701)) (lf 129207314784459) (lf 436900847076114464)) (node (node (lf 6241361941) (lf 3227941) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 5839151171) (lf 61029808365607))) (node (node (node (lf 319495) (lf 69826438324303) (lf 319495) (lf 319495)) (node (lf 95119098552483) (lf 15033475168) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196232862) (lf 16711950553)) (node (node (lf 1812127763) (lf 1153058410315186392) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 15704342545) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 9298167940976811278492)) (node (node (lf 252215324504653832) (lf 17249050849) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 417811) (lf 123159664394326) (lf 417811) (lf 417811)) (lf 630853) (lf 9445746397716005191840)) (node (node (lf 4228128799) (lf 3162431) (lf 4228128799) (lf 4228128799)) (lf 34638576115739) (lf 51132995625029) (lf 9076870068535266394278))) (node (node (node (lf 368669) (lf 140203773485287) (lf 368669) (lf 368669)) (node (lf 2751782947) (lf 10200743943) (lf 2751782947) (lf 2751782947)) (lf 17248526497) (lf 122610379350171)) (node (node (lf 29138736029715) (lf 8389615709) (lf 29138736029715) (lf 29138736029715)) (node (lf 368677) (lf 126454038577176) (lf 368677) (lf 368677)) (lf 14027382981) (lf 69825364451407)) (node (node (lf 7969714099905612644488) (lf 3211529) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 252230719546621972) (lf 128657893703776) (lf 252230719546621972) (lf 252230719546621972)) (lf 7449731147) (lf 15772459235)) (node (node (lf 14966579351) (lf 3178833) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 990910679573217476) (lf 1908967))) (node (node (node (lf 647185) (lf 15638077617) (lf 647185) (lf 647185)) (node (lf 1035923583015338118) (lf 15301640199) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5033746499) (lf 68725718605909)) (node (node (lf 117110136283283) (lf 69827176415294) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 972891882010476680) (lf 140202699612375)) (node (node (lf 120409073885339) (lf 3227925) (lf 120409073885339) (lf 120409073885339)) (node (lf 3422871575) (lf 138555109113976) (lf 3422871575) (lf 3422871575)) (lf 1513254010252525584) (lf 6778560549)) (node (node (lf 1335331) (lf 3162479) (lf 1335331) (lf 1335331)) (lf 12685107373) (lf 119311441748167) (lf 7449960547))))))
set_option maxRecDepth 524288 in
private def p2458048 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x255e017802d0f011b2617c825d00ba016c50c8003000226bc6188a45181e252c4c981ed0d92255a62dc6ff0c391b2636488ff14aa315e4938c5a935f0d6451482f900ba016c50c80030002315c607894b132607b462e8957947205cc2d8899112ae26bc157875110761e8c25f85610c3a240c37f8a5498bb308c62dca5118b319e44724c5784ba30c45224c4b98622914017802d0fe629043a48780981f017402d80030002262c4d48173055e20ec3a887a3097e30cc6078a30985f046c6174c4194162692617cc4b146a09746208a4d0222099c6174c418f9e31045224c4b8236312a62ac33518a700b4015835e98a313546194c4f8972141a626c7d7117d312e088825d04ce291451a8c31916600bc016802b09aa30cc51885cb11261e046184c498c7222fa623c4c50bea15943d14c45874e310e4a188c098831f2445987d114821d7461fc4d50f8530f64b98c3b9416274a61cc751113130de2ce86d9098a17d261ac5970b9530ce2d486210c3130c6520875d0fb21f0a1acc02d00560d62617cc21148930b6046896f129626cc18e4c2b882611ca614c941117d309e5288c25924e308e20988e8984322cc26a87e30c5a1f0c4508618983f28144d74c1d866a0fbc1ad4c1b8ea630662cf8898982f0ccc1c7835e982b153403c4c13915224ac32188c29823103c03c4c0f91ae30362cb88989817151c4734c098b52188c30b4c018aee3002603c2c51045301642b80a0980722ac4534c01862e02825ffc8a91252245a5fec76900492fee0bf8187030a2fec01282b9057e01e428b80a097f705fc0c2851b0a4201e415a80a097f3149c162802497d70afc1f34905920a2d7c4658b6311a22d945f58bf7924e239a5fac8a507a619aa5f9c43d087602825f8c49d0b8d2fae4828b5f11962d8c46b8b4d0d4e2ad451f86a900f2102c5f54bef8b8e12fc24e849a97db216c491891697d723445ed8b6497cb047c08e8b9c97c303742e44bc382ee0f82482c90517ca2d925e0c0d3114d2efe458843d0e12247a482cbe116c624145df82c3058a0af455a8a7d147e234c5e18b4d0a4e149428f8bc1004a028403c8187069a1aa45f14be597c22d8c2018be116c62f944774be981ba0d7a5f2c435177e24145f08b63057a2ad451f854700f206a45f2881717cf249c48c4be1920a2efc16182c5057a2ad453e8a3f119223345b28b4d0a4e149428f8bc1004a028403c8be1030e0d3421e81b507c12f9644f88e912120f825f1c3e103c219aa5f0c905177e0b0c1628ab514fa28fc46488cd16ca2d342938bd7004a2f7e0c3866a979710cc1f04bc782360e125cbc2670705241651f8a7d177e0b144828bc1169a23345b188d316ca2f2c5ed4905977e0b0c15e8ab514fa28fc5e3890516ca23244698b63169a06140c3817f01422ec403c881b0d4e15e43344905978e2ad453e8a3f120a2d8c4668b4d030a061c5de8bb1103524165e588ef177e2f1c1ee8bcb172e20544748905114d2e5e5df82bd156a28fc0d480790d6a2cbc1ed82c314fa206c44d8bb1123e06045cb80a0978f2f2c5e38671169a234c5b288cd16c62f6e49388e8978f2f2c5df82c3058a0af45e38b4d11a623345b28b6317b6206c5eec90b11d12f6e45188e9121a0f825ecc3e1113e24625e3cab514fa28fc3378bd716ca23245b18bc70d5201e25e5cbbf05860b1455a8a7d147e0f545e58b6508062d8c4668b4d178219c45ebc7050e0602825eac8af0eca229a5e9c89b10352f4607285c8975b004411b8bac97972efc1ea82c5057a2ad453e8a3f1192234c5b18b4d081a01e45e3c6a70cde2f062dc85b700492efe55a8a3f17822f1c45088a307ca2f2c5df8b651192234c5b18b4d081a102c3378bcf8d4e01e25dfcbcb17822f1c45183e7156a29f421e8bbe97972f045e388a307ca0f9c55a8a7d147e2f0c5b2843d0876028428c852517952f1e53e8ab5178e2d945e78bbd10392f3e5e38b65178229f451f843d07c60f9c1a5834d004a208455a8a3f0a4e14745e5cb4d119a2d8c206840b00f12f1e5e08a7d147e234c5a688210a4e2f0c1f28bc586960d340124bc391922d8c2068bc297832ad453e8a3f178e069c5e28185030e2ec440e8bbd16ca2f0c5e04bc5978a2f1e5e38187069a2d341ef88d3086a2d925e3ca7d147e2ec45e58bb5004a0d2c5e34bcd8c5e18625e5cb4d11a62d9451f8a7d17622f26427881c978f0f7c40e81d9156a29f418b80a10ae62f025e2cb4d119a100c5b14bc3956a28fc46488d316c62d34205851f00f12f0655a8a7d147e208440f876b0eda00940c38181169a234c5de8b64977f207c5dec86710ca02825ddc971177301944a78964976f25240084bb58ed6149c4104bb390462ec63b5876d00492ebe0088bad80ca25245068962975725bc50689de9753102c4774ba792b6278a5d2c5250e0619a25d1c34507fa0f825d0c42511f92e7e26a8612972f16f404f881b0eda207c44d87070e062cfc5a68b9716c6249c48c88e905ce0f341634b9d84d609b45cdc011011a25345078970973325c40464b97965e1654362881b0ed629f451f876d004a228c450867f119a17dc32985c9022205a406e80da972b1244246881a972716cc2da8024972309cc3e14b8f844e1e4a5c6c4b30f252e2e1208372971312e43c54b87820a17925c2c033019a06940c4808f00f1) (ReplayFast.packedGroup 6 0xe8c1b789a5049e253e4a98a4080bb017402d800311fa23fc6178845107225bc4b8894b129e251c4dc89ab147a0abc38c88e507f20cec1e44cfb99f6251c51e4cfb805200ac6558a4d0732050c0f28111005a33e447f88fb083e0e042128837145a0ff467e8a2519020a2467d8a450f921f443de875d148133f61d1832f08d133ee64084d5148933e6017802b0d8a1c6436585cf147228c467bc5b10c42185a666c9f112b702344ad897898f722c463d8ccd146132ae08d8caa99eb0fbc1e14cf391462072678c1870ce1332e2d88cca995728d46558943071a22b446087f7072a2892655ca35128632ac3148623147a28c4017802b0b9e19cc34488e714a132ee44b85ca9957250c51a8111195531be6378a38995722b445f8cbb195533be42188fa999b00bc0158ccc99db10244774ceb830e0f9a674c5a91926185a673c7c9111504e608d813899cb01e425d879299c7308c5284ce18e921e8a66fc7490f4d33764128a4099b721a448b4cd98eba335e26a87bc934b1f243e589a499ab0c4c0504cd38fba22fa09cc1391469334636a87210ab3156447d4cab805a00a43e487fb1955333e1d388c2999b172c61a85931472332e3758616997722b43168cba998b1644661c7f9111504e6662813919860e341ca8399144a29344568cc98fee2302663c41311e1331609c8cc30732250c5264cc3805600a40a14c09915a3022660c7f5117d32fe41c87aa997b12d42ef4cbb917e09746108cba931728344c54cbb948a1fec1338a24997323fc2b288fc996f1c1c0504cb5868a0f82659c08d02e625c44c6ca0f131904e608d813899631b4447f4caf8bea158c47d4cad850a2892655c289144932a6017802b17b91b2612786c8994f24ec4734ca5897601e25eec5950b952ef649288e686b32154441413986b228d409c81e502d2044450d8a1317ba2ef452a88d511a623445168a39149210cc21885b10142326e37e85250ce12ef650d8a13116210d421b8439145a028446788d90e0e29445248927177a245a5eecbdd14aa23545168ba3191628a25eec8b1193628e446d88cd145a2944201892712362f7448c4c71880623a2632c4af0bbd28464588c7a86b331c451a8a1106b204e41be8c64993f1a242e74c8f8fca31fe1d788c098cb107c0b4802d005631944968c7f144a00b40148c8f051131fe0f283af193128466388a3506b204e464f8a451166293420f81e5038605a40888a1b14260df45088a2518fe1f243e88a410eba13543de883710b2215c42a80a114aa078c651c6c511f528464598a109943215448c4c9f82720d645268c81144a04440e1841f02d200b4015837d142222c4632ca55084a28b45d18c64942300b40158a1118c9327635a88e69423107c0b483a31422327c52a84251939327e20f81e502d2326c51c8c57077232765d18a2c9937286c50985b10dfe19ac338861d03c6247c24985470ade2ef42954c578746079462b8c99865e11c2508c41f03ca05a450d8a1300b628640008a11147a07b44c9894b12de262c0b884250842295404686f5126615440f184710646028264ac8ad0c5230a2638ca3518e229341ac81391929325e31188c2986b00bc0158c34992b22b46458a2918be28941d38c7f0f92310a649c6c511fd32462d48618991f22b43e48929191b18b445f4c8b805a00ac644c33306bd321e21a8ba298e328d41ac8139038604446384c858d9623fa641c6c50c2d31ee2d4861f0dea185a638cc7b144a31c44598a4519031f3c63f4c7198f6289463f87c90f9e1f445228a410eba13543de883710aa31c263fc02d00520a2263ec7010c3931ee02d800118f622cc4588a4514aa0e0c19d8171131a253c4b88c2f9432284447f88fd0aca30ba63dc02f00560e0c1988895112e0ccc19d8a29145a31e452283a307fa31ac509802706de0dc412080ff004a13646194c7987460ff44ab8a41049e0dba4abc7cb12ad31de20488e898eb093c3c64c73865e11ca1acc11b06b131c647e8a5498db149c3384c67927223a2617c84501191b263f6878c86b30d6451a8c2f144a04e4088837f07021b246338a4c98d30ebc62e4c67915a1f241d78c428d93289436488b318ce2912364ca2504ba31a43648a4518da1d9452488d111b2235c52a8a2d147224c421a8c6f8dfe246a636c7c90f7e213442a8a4911a22952364c7c90d9131ae2e58a3098d31f24512825d18ce291426a87c30f8a228441b88550c3a2954362890298cf1f2412e86c9805a00ac3e58a41065e1b22632c35f1451318e20a807898c3251c4454359985e04e40e1811106fe0e041ac4c5f8fee0ebc6184c5d865e0a7a618c8ad18850d66512802f005a00ac1ac888d111e255c520835f0b9628a451887ed1861312e44d878c9863093c607c4b90f290d6651a8a2504ba00b40158359116629144a98a41065e1fb4364c35f14520ef61d1824f05310d6651a8a2504ba00b40158359145a0ef46188a4512a629041af8a2907460ff436443bd84ba312a1acca35144a0974016802b06b20ef46188a4507820d7c1f48a290746254c4d2c6c91481254e3a489568d93284c013824f06de228c1a483470f2212b401243bd8ff228921acca35144a097402e8a190006284417c83bd06b228a41d186c9011a25c44b9894f12a626ac4d282af04de1d444ab8a41049e1fb44d7c32f0531)) (q (ReplayFast.packedGroup 6 0x1df454e8233045608d455088bb0a5a209c45e882515922ad43398ca6917b2aa42ca85eb044e1c5c32388bd1b1b1dfc2e348bd8e9616546bd8a591436028c344868b159201944b1894b1292360c45e836f094210240088aa5068636226c1c1591b060dd2296c77d153a08d45508aad1b1a0e945608d6b044e1df454e8235046608ac45d8aad1b1a14b45548a9915422b04049806b00ce287c6cc80dd06d2042c01080b5019e03342958d9f0c4e2ad26cfc82714b2286c0518d9f094200444a4894b12c6019434581e90b92165c55886710d8a1c726cfcd8b0ce623ba6cccac111761df454e8227046a08cc1158aad0a5a2aa454c8aa10c4e2ad46cf8d99093a362c3398d9c9b3f08d45508227114a365a6ccc8bb0efa2a741138235155a14b45508d991b3b104c4774d998efa2a7411a8aa111762b143e887171582089c3a58093011e297403580670d76366432e852b0926104c1ba889f18c61872296caad153a2b145508ac11b3614b42ed88251592365649e88f08a5b2b041ba8d6b0fa22b043a5852d0bb223ba296c5a9012601ac2f38d950d4614b26cdc4131ad5366654e8d951b2f104c1ba4d9594ba287c45183470692009424d84bf09b22af46c9c2670f4d36365608d6b1b1a18bc54c4d918b32166c5d74d8d8efa2a7411a8aa1044e363420983770bb623ba6c6c133046a2a8411384131b19363e1a38349004936360338a1f06de0ddc1a4810a9b17173c2e388271b1922ee3be8a9d046a2a841158233044e2b043bf88bb1b162ab4318862315322aa441288271592361433985cf0b8e36362cc8d869b172b0445e8aa915821d2c4128ac91b0a1a8c2ed8ab106e616746bd48bd8e9616546bd85cb01ba0dca45dc8bb117a35726c4c8d91131361e52c8a1b014603840748bae9b0b24d44734d83881236065528d7f91b235f619d88989af70cc41a2889911b22a926bbc6a311cd1df63be8abd1aee2b026bcc837110935de3f080b301622094445893d1591359e1c683870666359a4a6ca0f12992eee5dd808c9aeb12fc2fc4d73823617e2079c97b01e535b608d838699870ccc1c2477d844e2b043a5877d198635b45668839016202b43d2825d1ae31fe414d4d6f902214d42884d6d924635ae4128ac8998702cc0588cc29ad3039c1ae477d844e02c405687c90f961df41508ac5075618e4316864515422aa45568a9917bb03ac5ee4d6787462a826b2ca591436028c08981171739358e14d883704ba1e926b0c96300c9357e36287409abb02cc058888a9ab702c4057893108dd356642a88849aaf352c5604d558c5a19145568a991aa716546a74d5186722ede4a58bb69a9f03ac2e44d4d81d60d726a5c8251571326e2d88c9a9a9323f447f85650dae351e046884712ee27bc50342a5854a0aac329864f02d605bc287850b175d275e50689d69a8b12342a284bc9a8716ac3354d41927a32764748c9d082d34fe2c7888a98c7034c0954417882e318a69ec5490f1534ee42c82770f7d34de69b86b111cd34e60fc86b30e7d34de47388e90d66318a69acc0b0a5134ce48b891b0872300267cc4db19f134c6459802309b21ef43e1885904f134be2a684bc9a5b21644444d2b8eba1e42694c8e711d210545e74d278c2e139430e4d2583a207742374bcf8d522f3a691c5730ace2222690c85b1a3f161c4444d1d875a07ec0b24d1b8c821d0a68cc41306e1345e26987bc992318946484d158de61cea689c8d111f5344642c8c049a1f1f7c3df4d0d865e11aa685c4ad0f21342618a829e9a0f222c18588809a0b090c681c7630f193406138829c99f7084c1b74cf990ae1ef2674c6c70e39338e0128cdd89661e2a656c2490f1932ae2128cb098f733745244c6f85da01e2635c6a711dd315e5188c2f995228d2613c3e911d128664278bfe93db1914463494f929e291202dc11b00b526ee4ba8a051381269650789ba8ab31d7c453405b995629341cc8a3500b604446558a4d0ab2223c017802b1162295446a88c911a628b45288a39080623bc3518c6a92af1a744764559946a2244447802f005a00ac1af85cb145228c42d4855914aa33a444689a512ae289452083a3049e320451688cf184d1566509802711aa234c4688a2d147229241a288a7176203fc0c380da80b7016c6558a4d073e322a09cc75f0f1901762ab855880b732ac5268a2900ba0e6451a802b005204e445988b1148a29540a18ce303ca32ac5268399134a289408b805b143232b447f8c2f12de252c639899307d207b438c88e4827304446558a4d1452017409c89ed14aa309c51a8c5718de28f263cc3a3193131be3138c7a98af00a40158399146a050c0f28c9f146233a44d28c79144a107c1d1846d07d2315c6374ce999f628d263cc1e50732269463c8a2518e60fa41fe83c3145927b6514805d13d931ce1d18c7293db00a40158cab149a0e6451a8111022e050c0f2805b143232b447e88ff0aca33e451e81ed1326252c4f686e7186a28c430f8ce8995b00b4014841f0702109451683fd08de11b418d83a3195933fe35688f080bb28d402e893d14a133ee6288a4480bb01744988a54993f00bc0158c9e99030d141fe836e98f30e644d28a250662225419d8c79145926961338c8080bb00a40158cab149a0e640a18117145204e467d889f1166291402e8381084a32045168a2507fa) (ReplayFast.packedGroup 6 0x381620f8435117a2a926c1c0b30162360c56480b1015e11bc1f48e049c0f099c1c34e05816602c447288cb1b6b36d45604e038ca622640b4833306762a846438aa49bef21544278abd0ea22b023bec7df0fd62af43a48ab88e4b1df43928093011e1a8c356870c9bdf1df43928093011e1c4c34c8714992f22b464b477d9bee1df46f78ac9159a1b144648e01816602c447d8dff906e221a6fec7491b2537ee1c388950f4937e60478a5d0292032c0954df78efa024c04787290e22197c32e8def15922b343628df7089a1164464809100d223ec47f8837084a2a941f083e311460d2c40d82c89bef1df46f78ac9159a1b1433988c9016202bc47f88e51beb107c1f484689be702bc056838d07260e645508a990c4a04140b34df1883e23fa6e3c0b3015a371a6f7c7250126023c35186ad0e21301e3b68c069bdb0ccc1ad4deb883e24626f4c4bf1b5d379606e8de49bcf03fc1ba4de5893a17926f1c0b30162221a400cbfd114d1df603586ff00ce1bd435f8923016602c444386ff00ce01ac37a86bf124636dc56080b3016220dc42a8abd0ea2222c3e487f91b022a72392c06b00ce1c943be86f50dfe1aea3bec8010d8a2b3405980b1127a221c41b877c9bc308d43c0477d816202bc48088fb083e23543be4ddf816602c44424ddd816602c46edc93d1115376641b88fa9bab30f40464dcb8c5a23126e2c0eb06bd36ee3a48d8184ce1e925f7c33311312f563b2881a929702c4057838d18552006392806b00ce1b0c37586c08e4b024c04788010e4a1c4a400c06b00ce200436186ef0d8120066dd8aa9155a165436286730126023c52e8a1f0e4a2ad43868dc50cba197c400889b113e22a43238bd517de17dc6d0811101ba252c06d81ff0049252e1a881330b2a296450d85f70bea171c6d080b708ee00444a4894b12f603bc0cb871c97ab04cc2ca86c50ce6297450f8bef0bee368408880dd01b600940ff8d809003023c04987250e1a19745548aad156a37146dd86c50ce6297450f880111462f543238dcb1baa0d245f780249bab04cc45186c50ce6297450f8bef178a37525f7c59517de17d26eac5950d8a19cc0488069154a0b1c6c08dd510422b026eac7591afd372e3928dc50c8e04cc5548aad156a1b1433981ff068e3606550859514b2286c05185f70bea171c6d080b7023e11dc07680111292252c4c981eb0e392f563398bd512421fd44604d5580d2287c10b825297ab2aa46aa8dca900336ec4538747011e024c392870d0cbe2aa45568dc50b2a1b1405880af14ba287c4938bd510021d843b1875f004a2b046ea86471b0205640a880da9bab2ab45548595011e29740338a1f1baa0ec41d3812f021e036a6eac927016202bc6c0c471086a3602400cdd510021fd4562480195522ab43928dd50f92249c6e28595116e191c6db8ab9157a1d1c05780ad158222e45fe8dd902ba0eb41d28a9d1542099c19987a5100222626ecc08f14ba04c25fec01f00421dba5eac8a715522ab42ca8bd50eba2ff455c88b901b604442fb4dd78f4e099c54e4dd5816602b46e78dd3892a12442804dcf816602b40498a5d00d6287c26e84bd0a012ff652e8a1f0ece2ff2392c7251b8b2aa45568dc50b2a1b143398dcf1ba336b454c4dcf815e02b46de815e9b9b0fa44724dcb874e2a826e4cc2706b9371655486c51b89371e3e485069b8b04445568dc38b2a17da6ddc65b00d6019c35d872515522ab436286731b76370654c8dbf8b2a36b26ddcaa9155a36ec6dec0dd1b4136ee05780ad011e29740af80d5026136e66a98aa09b6f02cc0588db5909e221a6d9c5950b8d36c610c88a69b5f20dc3d1496392c62b026d6c11b0bed258e4128ac9126a357245cc8b91532258c3208ab492c722e454c89630c5e2ab24b1cac111722a6431d80dd104a258c5644dab893a172a4b1caa90b2a296450d80a31b42172c41386730d161284414806512c62fdc4a58acd139e234436888fb0bea20fc41c84c89b5323ec41b8da7927a221a6d2c3e911dd368e1d588c09b4316542e44d9b83ce1c8245ccac1104a2b2449e88b89b1714ac33848b991722b0441288e9159122e656088251592104c45c4c5b9162316a45cc8b9158a0fa406e80f315420e7c1b14d85816202b43e487d105422a7245cc1330ee202cc0588067143e362c49a888b1b0a22e43ee85db021e042c1b2801f0042033c3b788a69af720e43d14d5b8da223ea45ec33b070922ee20f84250efb11bc2018aa48a5b20e43d240f395821df454e82351542366c3be8a9d117608d455080f3074a2a62079c52d0efa2a7445d838d117a16f411a8aa10456089c560874b14b2286c6d08375066235ec2cf85a102360e1c0088d5b050625240a0894b032e03ca6d0c52d0efa2a7445d88bd01ba046c6ad4d998b3e2eda6adc38d027e0a0c3198ab5070e0e2444b841f0bee1b446ad8acc917722f445d8ac50a5a17ac3be8a9d046a2a841138d9915320e846d0836f06ee0cc406e811b070e0a0c09f4da18efa2a745608d6b046a367e2098aa09b3302bc056808f14ba04141b9815d069204c26c5cd6b1581360e48a8886917b14b43be8a9d046a2a841138ac10e962aa42ca8d7b117a366c1b748bd95821df454e8233045608d4550852d15521d2c2ca8d7b044e20945648d83153222f44138d8b0b9212846c348bd9582))) (q (q (ReplayFast.packedGroup 6 0x398471787470ea2229c70b8ac09cc302440348a1f14ba20dc41c8ac10ebe36a272fc2e107d21094552842b085a107c52c80a314361d244178e2f108623e40468971141e25940328e5183321c72717c0b1015e11a43d287a304ce12fc54e861d075a38ba671c6d9157a02c405780ad012201a450f8a5d1136227c1f083df0cc2061c6718ab90e922094560881b058a20dc437827f0f4a099c54e8cfd04b20a6a671cabd159a024450f8a5d01263944436886f058a338a728c0b30162221440d87ed15822a746fbc751107236026efc06700d637cc6eb477d9bbe0444564806700d637dc3be8dd7928e1b0a3bec89b157a339c56688c90db216c439280b3016219cc72288e511fa0fa441b8839110a2b0440d881d0cc239442ed8615097e1fe43be8dd69ca3149c44f8a1f14ba036c5fc8025154a08546f78375154137de36c85b10e4a019c03586170e6a18843614ddf957a377c6738acd1592232436c85b1012201a40338a1f14ba01ac33989470d8637cc47288fd07120e141f488371072099c198833315822a7455083a31b520dc407f8bb09bbf251c44f889b19ce2b3456488c90db2019c50f8a5d00d619cc3618df311ca23f41c4838507d220dc41c826706660cec5608a9d15422a9440d881d07462fe407f83709ab32ab46738d59116622ee56686d90d3a2ad43518aa9157a29640518a1b0ce624f445d8d5d1ca2377c3e488fd1202223444786d70daa1e8c3d285c90b8e11dc05b8b9c9ab32ab46738acd0db216c43928d590c2618740888e61127a377e5668e511296390a6accd591bbe20dc6fb8ddc9c731d7c3c54df7957a12fc3e4877d0f45377e05980b11b4d36a6453881b103a149c1108e389ab31b642d88725012201a450f8a5d012601ac26c8d59114e2f1472f86710a56213440e8221058d35663d687b11bbd339e36c85b10e4a35644918ce71c4e36e455e8df71b7220dc45887a31b5212fc734c1110c3935666ac8725016602bc4978d9f8c4e1d0a6acc8b10db216c4392808f00ce2974049806b0d863564734883710aa37dc4278abd0f4612fc6cf861d0c4a04ac735c02101a2362a734c7251ccf24c46dc4d59816602c43e48e451ab22af2722c7cb157218847224e6591a223f2731c81907cd398620f80b1015e1094552840308d205447174e5f811e019c06b81889cbb03ac2e74e5b9b5e206a72cc8371039395e50f8a5d1b1e229a729c3ad08d139364128ac09c870e1444888fc9c5f023c52e8e058256318c6edc0d107c136a6493891b1296381236cc725016602bc033806b0db236a435d8e2f0d8136a636c87251bb636a45568e1b9166386a714c23506bd36a672186ad156a1c946ed8e27159a2ac446986c71b51389e4918e0390aa3892700c0b3015a297404985050a0e12ac26e4ddb957a376c55c87491c861ab455a8ab10ce638a47138e01155a22c47268acc9c0338045668db71582235c7014e018d8e234c7004e29927a390a713cabd1c861ab455a8ab10e4a38a47298acd122e20dc7134e55869e229a701c59d0d8e380a713ce27158a376c55c87490f96390c3568ab50db22ac439280b3015e02b43d184bf1b3e2ab47108a9909fe17740b34e5391a61b2c7004e299c861ab455a8ab11c9a38a45664e4d91a61b2c45d88fe9c53390c3928e289c4f390c36c87251c9a394c56688a91236389c4614e539c861ab455a8ab10d96234c7268e0099a722ac6694e51816602c46ff4e4f957a20e456048bb816202bc45d4e4d9272390a725cabd1c9302cc0588825110a21345604e4784e61efa721c7250db2019c0358e430d7d39163e48c4e9c8702cc0578de29c8325143a14e3f868a156271ec7ef189d376e39280b30db202bc033806b1bb61afc6f1c9470e85376e49e8ddb1bc5313e05980ad189d38ee284881a9c732f141634e379162184a6edc8370db22ac439280b3015e376c4278acd1c5e38ac55a4e358fd62e22717c93b0e8538ae3658e2391a623ea6edc0b30162388c3ea8dda9c4702cc0588091012621b44918e1e9b3f16a430946d99562019c0358e230db22ab430f86c10e6a19cc30f8aa90c56367c54c4dfb8eba093c3ed87909b3f165c4748d4f1b3d36e645889168db3388c36c8ac50c862a6403580670c6a1b0455487350ce636e4615c0b1015e0e9c6154dd1803e008c2dd46d99c461cd4392806700d619cc6e88e2f15521b0455886db159a1b7436c859d129636846fd8abd115e246c20f8e2b070a0ccc19d8aa118ee2a926fdc94b19ce38d420f891d106e37ec2f983810f5137ee52c80a3143617e42618641153203845ce8dfa9c6b29640518a1b1c5617e41c4838509860cfc5ce4e2b823638aa719cc1b070a2f941c14e3192e60232717c6331c4538b63ae87d50f1538ae3208a9892970e4c4a58aa09ba3388c558859d0c823742714c91b1c4f11044744e239562019c03586bb0c76388a712c8af122d339e05980b119cd388e54c8ab51c4218845564e218b3a1b1c6d64e1f8fd6222a6d4c0b3016236a270ec08d12ea28144cc81ea9c3716a45cf4e198042061c6c54e1787ba2f1270ac5291035384e088838487bb2294293867107ba2ed2708c8b10c2d383e451881a9c1b16746d64e0b911e17da704c7d70eba1e326f7c8cf07de2392487c90f10351c966f789310e49360e45183e08e4b19cc6f787251b05) (ReplayFast.packedGroup 6 0x119c1af822705413aae5548a331d560cbc3fc846b1dbf10041ff80791dbb16344454edb98e22ce276cceb307c13b4e4588919123615e438486f517e60c8c2358471080207f2755ceab1662372c59587f912622cec1978ed29daf20e447d4ed3928e2cbc49e8b39119229c45538a6f155228cc65b83e90802117c1ff88e5104a01e475186730cf22cd441b8853165a388c2d8851f0cd132de7628469114a227c5e281e5099a334430e86c511f623fc390871d108a10b429c8bab8afe2eac0464bbf977e32dc48f4e2394e22aa43628ed31c4602843808b2c9dab0b141ef4ed38d8a1bf47118b2c9d9b227430a4ec587c23acc2344eab9662372c5958a3300a23b34317805102ca119c7558b370ff20a7c150825d044e3b12765c34507bd3b163a48e8b097e3b12755c8ad1d55372e59581111b961fcc7218b03066630c459b8ecb07260e1c12e832f08d60a64768c3e91d9f089c1ad4ecb8fe6390c581833302223b2c56a8391070e097475e8a711466376c09581d707c2228c7644ecb9c862c0c3f9862f00a23b2c59b839306660e1c12e829f053a119c1138be902cd3b2e45688c49d932f14763c4ad0f153af61f4845d1d91390e1278c809b9704445548b310e92372c59b8ebd16763b2c7638ad507320cbc3fc8e4308d607442008e9f03f93b3619787f908d60a8414f83fd07fe084c12c4ecb9662372c59b8ebd16761d240888a71155228cc7638ad507320cbc3fc89471c8607940e8845f03fa05040958c6300e606ac025801f06e209641504e438ff20cbc7518469106e0fa41fe87a51c862c0c12e837b1d930d6c11382989c0b074422f8e049bb70d346ed4ec796621d245958a71146618bc0288125065e1fe4150829f044e084c01284cd1d8b140c24e87809d8729c45548a3311a2234c59a8b2d057a2f3c5fc86689d83086c13f4ebf899a184a75ecb2b116229c455489311d77246448d870710ba2fca75cc6ff123d3ade12e82969b972cac45687fb1b953ad622f888a9d67073c0d181fc9d6307943904ea79d4e1e8a757c7f111813ab619788829d571fec4624ea98b3a2cb2753c8930bf13a964a3859111113a8e5548a3308d210041ff80791d4316344424e9f8b22222a74ece0b11f53a6e0bd83e09d3312dc3c54e97871a0e4c581880187fa11a206cc0d91001273e50689ce9d2b0cec21283c29ca31a3c72888e49d2710b437288fe9d230c441644e8f91220d6a35bc6b70d6a01e2359c6b10d6601e2746c6cf0e4215542fa4e8b8f961e9a744c37306de06c40854e87806e1e42742c8a10f161e3401b82431725368e3fb8da299ab011c66a4e8390ba10ec48c4e81864a21744444e7f925239ea73ec033006e179273dc8ad0c5a330273cc7e90f2939de18488869ceb16a431185e29ce7152c4734bf381422fcc384891a9ce32a340504e6f83ba1872736c7490e962dc2730ca0d12dd38f6246852a9b6f00cc01b85e69ae72af445d8ac9157227fe3ef8e48932f28344ff48bb957222ec5d886d90d3a1df43518aa90b2a17ac05980ad0ce6171c4cb849d1532191c27f84bf1ae5265e55e877d0db21a8c55485950d3a2ad433985c7094217244cb86d11b6e2b324cbc13314b2028c2fa85f70e361c742aa81bd032e13244e98a0b132e07aa6dbc7251c4d252e41b8d8091771b643518bb10efa19cc5628e3d0f2e22ec55c8ac51296249c6db80f317b60fa4209840315422a94722c33506b5252e493894a9c7b2ae455487490f96165452c80a31436171c24e84a11cb6311c72287a69243248471e4e5f915224a445f4d5b9192356a72dc0b3015a12fc27f4e4597ca17e2720c2670f5138f645489169c5f0e0447e4e17858a20826c7ca1f14ba363a6fcc84d0f79377e42688849abb149c40d4d4b90be245a5d8c7f5128635723becaad0efa2b143168bb09857204c3384bb18e4a1b64556877d158a2ec42d888ad0c2e1a8c554808f14ba024c03589391856230c55083b1075e2a640958c63153a03ac73588a70ebe2ae460bc235182d2ec65d8877d158a2ab4033806b0c4618a43614bb1959219cc6ef8e2f15422ec46a58def1549352e36c877d158a1c9455688ad0b62185c30980b1015e287c52e8bc50926122c33885e507a60f646fc846897631b643be8ac515921c9455688ad0b62185c6ef8e2f143e297470b8125114e2ec45608e3d1a95385e5508333115a16c430b8111011e2974049806b153204ac1c880d11c822b341c2809300d6385a720c8ad0b62185c06888a71cd619c4409892d1b7138be3be8ac51c5e2ab270bc41f084a385c5524e2f915a386e4a18cce9c2f38641f388a7103219c26efc7250efa2b1405980af00ce01ac72086c29baf225c2e44d598e921f346f0477d955a35643be4da98c42386a6a4c4bf1cb5339e437881a8efb339c5668ac90ce61df4671c8c9016602c405788e507d2221c41b88fd083e11ba3becac900ce01ac6ef877d1bae339c56686d90d322ad46a48ce3154935263cb88c914b202cc05880a3084a0cec5d08383106e0c044428d490faa352a671c8b30db216c40488069143e29746718ab9104a3924560886f0eca36a2709c41f1c25338e50f8a5d0eba1f54453878b09662f123becce7159a2b2446486d90b621c940338a1f14ba01ac3398abd0efa107c2128aa5128e2ad43618e4511ca0fa46718e5f1572)) (q (ReplayFast.packedGroup 6 0x38ba5dfc7491661274e4b9883713770cbc3fc888292930ccc1db8aa7146229bc47989d3177e046c1c3838505fe25244578b331da63a9c26284c317e606fc4dd4bf3828204f402780df12be25364a6801097af3b642374949823629c45538a3114de2aa448c891b0d8a36b42fd859f0b4216745968bd710d62ccc76984c500222e744a481bf141a05044ae804e977f29c45548b2b11623aea4e9c8371232247445888af0d8a2cac599811b070e1e842fd497380960e8c5818333075e0eb456a838d12e62cc43f98bbf02360e1c1c2893116762fcc12e88371b06274a5dfc97316621fcc025845908c629c45548a33165633645df889b113a227c45883e107be2cec7118b39119223ec4a386c5165e38ac596817f17f619a475bc78b096e1b0a711ca71155228cc49f8b2f1c562cb40c38bfb1c4623ec3628669179e0b943c64e2391a23b0c59a82c31c452efe02583ad15aa0e8c581846308b20e344b98b310fe62cac66c833305022a9c5188a6f177e2ccc4988b3b127a251c59c8b2f119238ac47d88fd165a1b5c36a842b0b62023474b896f070228344ae804f027e037c5ce87530f46120444c4e97870e1e943d48111111a12fc47d86c50c392efe3f98a71146613543ae8b930f86097413a8bbe99b3336445988b1166630f459d4cd9906e24c459d8c3d19b22cca61ec83714e22aa45198839166a1d7c40e82bd110a0b0c2c6858700f202840bb8ec907c125ce025838d075e0e8c5818333075a2b544b98c3d02360e1c1c28e971b0709742f5889b12622cec45a87e71de530f64b9804b07462c0c1998aa714de2cac45988b116662cec3a48d830f4a09b449e894716722cbc46488fb0dae1b540468c3d1df9360e4b988b1167622cc599804b08b2118c3fc893d1d6e2ce24b9c04b071a0e8c5818333075a2b543fc897302360e1c1c28d831d2f24c459d8bf3928e2fca6c1c25d023620dc4988b3b13a723e42fd84bf0f423a5a4b9c7f900960e341d18b0308b2118c19983ad14e22a9c5378b2b126224f44a38b3b16722cbc4648ef711fa23ec715842b085a1b1436a8b2d011a16c44b98a0b13a63bf459984d50c3a04446ed8387025609740c28d830f853bf63a487a3113212042634ef7906e3adc59984d50f7a3b963b28eaa9d6f20dc5388aa7146229bc5548a331086211441c8b35105e20c4442858d0b0e3abc16182bd014201e40dc818f17753abe67983de93970194252896712f3282c4e5446785860f7a025c32f1d6e390c5818ef715aa0e4423387f312f22aa4519846b08e20fa420083ff03ca01e425b8ee500962cdc757889b0f153bee1f48ec181ba0d7275bc97908ce3bdc56a811b1d822cdc1cc832f1d6d3b864f089c9941e272275bc46b08e20fa41fe81e51606012c199835b1d6e0e1a760cef71dc2227c4bc8a71155228cc45587fb118e18fc197846b08e20ff420083ff1d6607f41f3809b1de23b0414c4ef7865e25e477c8b3700a211ac1f483fd16060ccc77b4ef98ff627b2770c32f08ce3b8456a811b12f211ac23883e907fa079458183330722332459b835b070e012c75bc2271d6d3b86197805112f211ac1f483fd16060ccc7708b371def0e4c1ad82270ff20a82770c7fb1dc13bce41b88f91de53bd606681a502193bce2fd84bf0f813bc610a82589ddf01440ae4979865e25e2776c21d04360f7a775c8a30ebe1d8c774c2c907bd3b9e270878a9dcb0ccc76782a09d7b19cc38e4e978f8a2cca4bcc4670ff225e41f483fd08be2c0c1998943166e3a5c1ad8ebd044e0974150838700a22e9e08d8ad492f3119c5538a6f08d207944988b3b127a251c59c8b2f1192356c3688cd11d2632c418187210e3a02343468979174e15fa025c04b00a22b5408d839902813b8e44f83e09dc319144624e0585ca0f7a684c837123d2fce59786d11d39119e5388aa914662cac2338b3309aa1f9c4598b931a121d747218c310f861ef45818b3704ba09d441b833307262efc5f98b3b1b970e1c0888e230c392efe5388aa9070e044430e8bbf1c462cea684ca3314e22cac2338b3309aa1f9c5c988b31552372c68486190c3a18bc313832f08d611c420081d503f934265958dcb155229c42338b3314660cbc26a87e7172622cc23584711a120ff420083ff03a204ac0fe801f0c4e096430982990de609d40504dcb865e372a5dfc90b177d2e4e45988a117222e4a6e5cb311656119c59987e709aa29c45548a3312622cec6848dcb1c0a2ce44a38ee308be3b82771c7e709aa11a476288b3114622943e18cf90c3a09d40ea80a09c0b22cc5548403127e3b1445188a50f861ef430e8275106e388a6e5ca33155229c45958467166634243f38dcb16723814770cea3109a3aae4128b349b97100c70284689a1322cc3f384d50c5e0144150829f0a0a084c13a8b930c32184c093856b0141119e5958dcb1d561fcc7218c3116062cdc199839308ce34246864ed384d61d543d24d09955228cc1f4840107fe0d6c03c8227196f12dc3ca4bf39162246448d8ed30e0e01445f983231a11119e19784668f1f090c3c74bbf91622efa233c7f31c862c0c1998c31166e0e4c2338a71154e29bc5548a3312622cec49e894716722cbc4648cb707d2100422f83ff1d7a0d6c751807904ba089c41b84b70f4a1d1c3c749bb811a26ec21744678c5e01440b1816501ba) (q (ReplayFast.packedGroup 6 0x114095412f808a04ba096c045025909f6023827c84f3011c13c4131808a04c2087c033021d096e01a825a84f7011c13d427f808e09fa25ec0370979096601a825884ab00d412a4257806a095a129c03504a539a60578eb29c7b00cc77a4d458a8a38f2688c0371a892ece3f888c49727090412582c88097012c59c8957927a31c2025c32f009629c4554843312ae2ccc68887e111062ecc4ab8b3311662cac02584351676232420f894719622cba4abc04b086a2cec5388aa9086210cc0508e6912ae2e4a742c05102c939a60258435167629c45548431086602844a38b93965e232420f8b9311f9360e29286689a3f14944104bb3809629c45548431086602845d98d83065e34443f08d1e9bff136c3e34d839766360c597895794e22aa40258431086602842c4832f086a2cec20f8dff11fa232459c840312ad360e5d98d831db5376e292881a9b07012c21a8b3b083e232447e8b33009610d459d8a71155210c421980a1172720dc41c8b35083e29c45198cb111fe2cac3658b9299f315e42b58888980b220c2b6888a92af23f4469895716592ece5d98c0516612ece0258435167624f459c88c9128e2cbc5d987e114e22aa421884330142107c3ae8cf919622caa602c04b127a2ce45d987e1155229c42198d11086202847728d16978b14943b2886110352ece0258b33086a2cec5388aa9086210cc050841f146624f44a38b39165e232447e8cb111fe20dc41c8b2b0d962cd45c9cb2d0a4a326c1ed8187176525be0288504929314942bd47d387222f1a025c32f12921f4c02587c91b0525261978949178a1f4c237804b0f9225bc6ed838d075a2b541d18b0314e22aa45198855109a344459d8b351a4a07544688c05116613545c9861c9bb734343e9cbc50f2e25244b7804b126224f44a3884d16762ce45978b35119223f447d842b0daa1f4a602c281154e28c45378b2b02363a743728c0517f710ac47e4bf980a2059a5e2c04b0f922aa45198bf9178a10041ff807917af0cbc76e4bc597f22ccc02587c914e22aa45198bfb166e1f2c1978b311d3e11ac1d68bd711462f125fdc3af1a192fe6599804b0f922aa45198943166e1f2c5988bf917f60fa41fe840107fe2c0c767807897f72ccc0258943166e1f2c59887c914e22aa45198bfb11362f125fdc96f0096250c59b893d1672251c4988b3b16661f2c5988bfb12921f245388aa914663a145e288a30ec61d7c3b083df004a0c446ed886d0af215dc30e4bc58f161e345e284b7049a01e266bc8b319f130f64598cd697f72cbc6ad8b2a92930cbc4a48c3d009525261978948978b1e2c3c684ad04862f1474d802497f30e341c98e689293012c3e4894908b2117c751494992622cec4a4893d128e2ce44648b2f0f2e25bc02587c914e22aa451988fd11f6356c21586d516561f4c4598b350eca1efc13a8ea692e322cc4534965849a1e324a4c9311676250c59b896f009629c45538a3114de2aa45198b330f9624f44a38b3116722cbc4648949071a0e8c58183331e0623f447d8efd08561b54365808d165a25c450789651e0e23941fa806510562cd43af8eaf10362fe45fd834d07c125260258b330f962cc423487c914e22aa451988850b1a3c844a4824d114601e40fb8ec4929311a44428f21049a01e40fb894909e61e2a790c2a109e61e52767c333096e3b3a4b7c32f12dd3b8e0d1846c991f22ac647496f809625bc7714f1f915e246278ec8a912313b8e41b8c3d8f92220a4b7c04b0f920cbc4b7845908be20dc75149f791923c0c41f808d12e2283c4b2882d105601924b7c947165e24f459c89311676012c61e8b351072210441f87d391920a045538a6f1dfa02344b78a0d13ee20943e94c3d865e20dc02587c914e22aa45198c3d16661d944428eaf0b1a161c15e82c300f2028475381771dc530f64988b3b12862cdc197804b0f921f2c61e8b309d4f1efc3de8eed09a6133c7534f1b903615143c54f1983b60f8278bc59d16553c5615e83de9e27067c4724e619cc20232788c51910353c3e2018bda9e1b22c437a891a9e171e841c14f0983ca1c8a783c68d11c60194782c2df06b53c0e3478f0187ee239277fc30306020e0a77ec42d1def1b5c47f4edf81ce0fdc1ae4ecf9d9e1e5276cc19f06b93b266d68ec3912e0e1a753c0a1178a3a9c1f0496b80ca27bc4b54ebb8db616742fa4ea78302009274bc679165939a67218b029b9722a44604cc983aa11c25f9c9431991274e258878a92e704441c349499d8a11a414f834b1d6609fc18683e280970a045538a3114de012c1c683ad07462b54581833312e6252459d8bf302360e14215842d180a274c74e4c058da21b8c046897512de2814506899912ba013c09f814101ce07b25f9c28100960e341d68ad507462c0c4b9894916760ccc5388a331656274c5f98b3309aa1f9c5c9832f09aa29c45548d8308de372c2c88ea503ea34b46024dcb91662aa42378bd71d66228c1f187bd0f860c4412e8dca9c5f39a41c34bf380960eb44b98bf3113e0cbc3fc8aa91b063a7c5eb4bf39656274c140804b071a0eb41d18b0312e60cbc3fc8bf29c4712043d14bf39b063a7c7698ad512922cec1998aa9165e2f5c71588a5165a2fcc74b4d83955228cc76f4bf395aa29c45538a3114de2aa4519846f17ae07945e28d2908ea2ce45f98cd99192) (ReplayFast.packedGroup 6 0x2edc6b08f9b8d0e3e6625185c69f2f3e5c7cc8b3716d62d545928b1111b6165c19a891b115e3eac5b94f999f2e247441b8f9b1f322bac58f87d1123622bc6dd8b209f33247441b8fa51f322cc45968b2b1606167419a891b115e22643a48b329f333e645748b0b160a1f4448d88af1f1a2c3419d8d309f330cd47cc85971f4e3ea45ad891b115e3eac5ae4fa98b2e0cd433a8fa9148229fc48d88af16ce22643aa87510ea636842e3864f186e1c6c07285371f5b144c4a889da9f530cd47d4891b115e2bdc7d5c74911313ea619a839d046a32a42e384a3094222646d0835b0e9e17d438d80ed01ca0fac02080ab175d3e9e5a0891b115e22643a48b429f373e5c7cf8f9b163a2c6c3638b189f373e8c48e88371f363e9644688db12362d3c57888af0fa236045a84fa396123e8658386c716093e6e19a8f9a9f3f2cbc59686c716553e6e48e8f990b2e22647cd8b5b0d8e2d027cdc7490e963e6c3638f9d96ba217c5af4f9b968a217c5a14f99969e2cf42ca891b113222bc3a48b509f2f3e647c58f871f362c7458b8a6b15462c0458d8b190cea165c7158da10ca6193c2fb88ff0e3603b40728f969f373e647c58f871e853e667c38b8116de2d9452a8a9315962bfc5948b4b16762d6458a82350b3a236c33a839d066a171c44c84a3094217241ad86530e9e02e40c883eb175d3e5e0e181710aa60c0c7cac98d17313e4e5318a25153623fc21484271f2319d444c85c90ca6193c3a6874f0e3602e42a98b9a9f1f1c74668868717753e361cb839315d13e2e46a88d316353e1e7c38f89169a1b6c59f4f898d961b4459e4f8796ca2d2c3638b589f0b0cec1c14f83856e207a7c0cb610cf22d527bfc56b0aea14127becf51092a18627bdc4ef09ea22127bcc9f5104a283a7bbc1071eeb10441b84f73823617ea7b8c399072e2b3a7b7c48d0cdd3db60ed818a9ed72d9433c8b589ed3024c04787109ecf2dbc3e88afe9ecb07540fe4f6386220c541124f6184ee1f1a7afc82516f13d76162881c9eb71fac3c54f598ae2206a7abc7df0f793d5646788cb16453d4e038806d0d7e36da7a8c049008a18627a7c1df025d3d362ba84dc9e9723344658b528a5b1d442964f4996be19e45a94f4783b6062245cc8b915713d165be882516dd3a1e01a8e869e87109447f4dfd96de2bfc6fe8b769e83026c3894f3f806a00cc1b9470f8eda0d1c453470b8e1e02743854f3d813202543894f3b919e23245944f398b5a1dac4534f37896a13fa79ac4ab09fd3cce0ef81309e631d9c3de4f2f868e229c10c836e9e5b0dc41bb834704a93cae0098015069d3ca65ad8679169d3c9e08d8ad89e4b19e459f4f238bca06cc2ef4f21869216bc4534f1b919a233c58d4f0785c6207277cc9e70cf2296a542c01f06922a1277ac07503113a8e01a803306ed34de02480470f8d34c63a48267152b22643d385f18be20e1a538c21514e12a463af881d0f1a08845384a8d846a3072544c65d10352a1607f8a8186e60dc4176825494fb1f8c4624a798a4e126a53ac6390fde2312538c2e504a529b65ca875f09763852534c7671a61299649f8d3694c31f2c4a94025946e009252eca3314c9294e5298a6094b728fc52e4a1f949e296a509ca571425283e5258a0e941b28ac5064a0b9446282a502ca47140927d652189f493e7289c4f949ef945e27ba4f3ca3b13cd028650f80a093cb287c4f249d9943a2762021c031008500e650a8038938b009c4e24a17806a3a8a029c03100a50136052804c809f0294027404d80760132027c03b009d028650b80a0803b0074050401b8036028200cc0190141009653a802494cb29c40124a619522009252eca7d0049296e546802494272a540124a0f95120092506ca690049282e5308024940b2a1401249f5950200924f9ca65004927be536802493cf29e401249e594ba00924ecca5b0049025e04b8024812b0254012404980920092023c0470049010e0218024807300e401249c59426009204cc09900490116022802480cb27140324011938a0042046c9ef011925a6502896892b328144ac4955940a25523adca0b0eb525465058950933f282c4cf49879416261a4bfca0b12fd25865058960937f283c4ec49ab941e26aa4ceca0f133925f6507897c935328344df4983941a26a24bbca0d13051d6e4f9875a92eb27d43ad45a793ca169a4b6c9e70b4d02364bb808c92d325d4046406592da01924b3c96700c925664b4806480232564008495592aa00424a8c95100210a9646c82a49a6300746984be5807a2f925cec03f1739036606b80d89cd716e47354e198b723862699c0491a653bc649e8d289d171d247454ee58ebe3c6a76dc8d5195532fe3a88cbe9d9f0ecc77c4ca1915e328263fc7f118fd34ee3b48d3a9a7324fc69c4c8b8726322a090c03d02410c76054831c83d7029c0f541ed814e07b2078c02b01e13b1646a8ba0847300b411c423d805a08f211dc02d047509be01f826e898f010426344c980821322253c02f094d129601784a4809b00a4026457f815615fa027c029009d03be01580ee9d67232447e4ea78fde30c2751c2e51de13a7649c8c709d370e9c6404e438746390a697c0371a5d318e0228c6298a322cc62844dd80921372084c0330211042e019810a821b00cc08640538086014a0fec0af03f930060248c008257))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3a7cbcfa31f2d3f262d289509f473f247d150078f022e6429f8bb8a00b20d403289fc9f9319dc3658fc8a007188c45688bea0032aec5418bba9bcb08d46f24fa39f462e0a6f2c7811bca0d7a7ffc8391d893ff63ab8ffb8b4622627fcc1eb0e453fde132826117353fd63ae87d517113fce6d48c51187a15e40ef87109fe312743c54fef87d608c41ad4fb58fd222fa2adc51313ae3582241c55b09061dc47c38fc50eb62d9452a8a9316962cec5ac8fb516293fb62be871a9fc31d7c40d88e711d2302c7f04feb8c8a2b9a7f4cd5315cd0a9615283c09fcf201c3274fe5884a3e127f1c75f11ce23a43c5854d1fc306d435d4fdf8f860c5413c8fdd84261e32558c6750b91120e2ad8f871f8a120c5588f4317053f1e113878c95632ac47e34fcf8fd21e327ddc3b1118d2ac67e78fc51f762ac27eac42507093eee7ea87470fd22e227d3c4b91cf1120e2de855b0ee23e1c7e28fa716ae2d8c5898b7f16922bf45c1859d066a120c44c4fa79f461d6e7c386779f8a3d0a241c39d18aa23fc213842911f6224c2fa85f71f3a0104241879d0ac619dc71882290eb625444058fa68ab71c2c1db8fbb0ab53f3e51b8fce9fb72e644138bb89fb310a42138bba9fab0cd47e9c59d11312ac651d8ab119393eee7c38fbb146e2d247e7caad19393f2651d8ab1193a2d5a7ddcfbb1f2d3f1e5508a2b19393f0e0b78bae9f773f147dd8fc311fe3e8a7e1ccb117053ec631e8fcc933325fc4b3467783923e74020842711f6158c4b48e611302266433b86530e3a05ac7d84677866a19ec33b8d6107d60d8472280b7073603c27ddcfbb084a2e0a7ddc4251f453ec61dc81eb073639127d3c0bf0cb13e8e52b8acd19393e7605580a70e413e5e5b18a3f156a32722adcf97083e3eec2ad8b1d162e28b45358aa315d62c7c5808b1b16322c9c33a82350b2e1b1c7ce8b25073a1f442e38d4f094612842e485f50e3603b407285551f463a3c170896712c230ec4a8804d099209841444fa38ca63f1c3274f9d96363e7446b8a1916453e764908f9d162e2c6c2cb8bee9f3b1d243a58b2110be2c8a2adc41f0ab63e7c7d183351f623e9c7ce888d11b62d3451c8a77155e2bc459e8b550d9e08d4369839d0fa23a3c1f683eb0f02128c6b0838304c639827cecfa31f3a2d3459e85951fad3e762cb8f9d0d8e2d1c5778a35155629cc7e74fa79f4e236c46c8b571f862d4a7d8cb5b16821b1c5a74fa79f463e9c5778fb116793e9e19a85951f4e1b1c7e98b568ab7107c2ad888d111e224446d88d9165a2d3c51c8a77155e2bc45838b57167a2d4c11a8fc316aa0e743e88e8f07da0fac3c085f7087210dc2518e251ac2047c1c182630aa239827e1c921062e219421c8e259562007400c801b13cd156e2ad8e251662290453f8b5b16162d045a78fb5866a3f0a712cfb5165a2cac581859d066a22643a48fd51c4a2cca7dacfb5168e2bbc51a8aab14e62cf45828b3f073a08d42cb8fa49f6b16547ce8fb5160e17d47e485f69f6b16547da8fd7947229dc5578af116aa3f3e11a839d1f493e76584833511321d247ce8e2516b9156e7e78b3116da2d6c5858b41169e248433a83350b2a2264327855b0be93eb625380111399156e33a85c70a661724072848714fe29042ad8fad16ce217c4038b689f5b1d543a88fac9f83120c2aa85c90b8e039429b8fc09f9f3f3c5968b2b16062ce42ce8335124222647eac7490e962ccc42f8b349f9f3f3c5778b3d1f622c127e7c5951f9e2c1c5ab83351fa7248444c87490e962d4442f8b529f9f16547e78fb5162624846be87490e962c3442f8b0e9f9f16547d38b089f3b1d243a58f9c9f773eec7e74fc9986a19d42e4864f0b8e1c6c38e8197016e11fc29980ab00823f227e8c33511313f3e7c38b291f1623fa7ddcf871f8a3eec47f8b3a9f773f147c38fbb11fe2d2a7e6c3b111853eee7e28fbb11fe2d627ddcfbb11fe2dba7ddcfbb11fe2c527ddc8ff1f6a2d927d3cb6315e608d47dd4f979f2e3e9c7e5c8a912353e9e7c38fa7163a2c5c5948a2d14d62c7c5808b1b163219d47c585970b8e3684329864f094203b40728fc69f2b3e540b84fc78bea17dc7e381c3113205c419b8951131d3e9e7e28f871f4e2c0c5848b0b1452299c54f8b07160a19d42cb85c70ca6193c25184a102d605bc2fa8fc98ab63f1c44c834112a2276c4b388290a253f1e3a4874f1f653f1646a88db16b13e9e19a8f871f4e2cc45958b39165a16745378a3111321d343a7874b11ce19cc329864f02de25444ed85f50ab614d42894fa7866a3e1c7d38a4114fe2d6c5a08b4f1f8719d42ce88990b8e3684327847d01ca14cc2fa855b1f83129c4e389cf176e1d542644fbf930e38c27d3c3351f4e165c7df8af31536289453186751132171c3a4877915ee3e947d4c8ab1f513efe11a85971f0e3ec47da8b631f772acc51e8a7b066a22643a4874d0e9e2d744558fbb1f530e347d44fbd8ce6239a7ddc33506be391407680e507d20fac4a888eb12ce19cc7cc4fb983d63ede4ac89989f6b19d42cb8335113230d46d0864f0e921d343a780e50bea3ece020855b099200444ea4fb1846a165c59f8a73155628d419a88991f4a1d241c68b431f5f22ac7d4c7e311813e9e5a68af1167a0e3c2ca8235155e29dc51c8fa5866a22641af8e450e9a1d3c07680e507d6) (ReplayFast.packedGroup 6 0x192459b839d20e30cd41f78def1e060f0c47f868d0dae41c2845c0b70b4217da02ecbb900ba2e62844c0dd0bc5421e196888aa10b20e45b9405d8daa40bc02e868d1f721c82841c809055d016e015802900b604fa840c33507de2a9c7de85ab156e41fe1ae80dd20fb12e42f3507b9bde1a34781842708520cd41f78e450a6241c41148bb912d60f1c5cc89b10daa0abc4fb88faa0f312e42ef50779c8a14c483ac229175d41ce25985dea0e30cd4298835d12b202e44c88172a0df002c00785a6a0d30fac834906716c941b60df871ca0d30fac1db8f3b084a419c83488ff066a0fbc0e383c2a0d341a4835c8fd066a0fbc17e83c0a0d32bcc53d8a3d15660e3c65c8e611bde1a4434985311ac1413e579833507de2d841ce8fbd16b60f0447e8805054620dc827881d16bd419e3448dee901b2034157506581da0d82657c6e3195d418e2b185f4a0af1b8c6775051873a0cd41f78def1fc639147cb835d0a8208a407285c11ac2259c4a888991316260c3ab8173055e0f1a817c6d5205d3026730905717310fae1f58c0920a141863a58b0ea0bf0c047c240e39cc22e647f7904d0b92171c25184a11ac2038c4a6505d8fbe30f282dd04d0b8d22f63178617022222f2828d051162541667308b991fde416482685c8a0b303a407090579ac2127c4a65055937e2e62829c74f0e9a2532828caa1145634a2613c6d11b8530261f58c09184e2d8a827c75d0ebe2d74825c83916bd40d63f58882984f2ad451f8d2898130fac6048c2715fa2e0c81a904b15c941362cc859b1299412e075839b11aa2b1c54783350c920d7c2129038a093086c163503595fa0e3c324903515f9411e0888c82a06b294456388d5151e04cc7c8842505ed3e462988f9711aa08a481c90350852109c47c8f8e984f30241f58f91184d40fe07680e51ac2259c5db896104c240ee02682889f2323547c84c27984e3e427dac6451f6940ae2ca8b4a9f232b3452b8d28984f3e44613902b073a40ea818c62f09aa1862613cf91207e309a7c7d03103d63e3a17bc33506be03ac07285311f2e314c47e88ff0dae1b5417b90331cc22e644ae89b3131a05cc1e48209009a0c7414242f785ee0bf41808285079205cc4c789610099411605280a90519410e17b8301050d410617e8bbaa07f0cd4324802d046a08a41188f97207e410481a903911f210a42138f8f206207ac075903300ba33bc41f871b0d0e40544b589759132172c23e8974a083285452c8d28a07323fc36a86d711fa3e5c114802d066a40e41188229046a00b419a86871fde40544b58b991132210442282fd12ea11f41e083570b9540fe50e80a31a5140e65e890390b32171c81ec47d113140e64aa8951132238c40b99038a077293c5628d28a0730bf41e450378b92173c80684a31ac140d67cb88fb11fa1b5c36a8427206739847188b991ac23fbc24f895117a3166c5e8449f8b32127c2e34fbf870a3bfc7df8120a063264c4ca8e611fde40be02e871aa0573e441c78f912056309a816c62d19a540ae113823511d2239c20a8bb1179e00dc73c8a42a053070c1c250278fd22302810c76d057620727cbc33507da03b41ae4f91944e2a746944c0987d6302446a8f97170530261f58c091f2240845c1502583aa11ba811c01d0032011a810cf431fc31b4436283351d8a23e45a48afd16fe0e7459c838304ce3f8280fc13b0515406629a8810a02f1d7c3c950078eba1f543c64fe19b522dd27edc2350e9221148034fd790823f6a7e6c41511d13ef611a8e4498130fac7c88b3915fa2e0c7a186c50da22d246048111071e0cd47ea4f979aee2cea7c8cd771f2132ce17e8cb29f2328cc5548d28901715c46a243eb9f8a3e5c1f58b1516062c245148a67153e2c4c5838f9116162c0c5848b070cea165c36586530c9e23fc47d83bf106e22647f0880b161d3e4633a85970d96194c47f816d084e0efc7c84f93961240645834ed1893a120e3f4878a87d73e5c1f58b6309062d847e28fbd169a2cbc5798f9316b60e742cb8ed09f4b1d4c3aa8b9a9da30cd444c85c70e8e12744748ed10f253e4e1ce8597156628f453d8335046a22647f1835f0e9a1d3c07680e5176e3584318c67d1f31120e7cb83eb165e2bcc5b184830c6219dc56d80eb1b9119de45686769b930cd46e44631915a0e341cd88c30c622b6a1f5c3351f2e120c7e283eb14aa2a4c5658aff17062cec5ac85970cea3e4c5c0839d1132171c3a38fa516de309c24e8b8e9f4b08d47d24f93967619d42cb88ad1a9e2b9c33bc6311f990fae7cb84831f8a3e4c33b8f430d961b5c36a8b2d147229dc5578b571fae2d3c80b8b991c6239844c989b307d63f8c7f78d4f0b8e17240768bb90a6e3fe27f7c68b0d0e2ee27f1c39d0a630cd47f743eb92c22cb45578a7714720e7419a88930b32166c4a8822906be391407680eb0b820fac0f58bb90e4615f4298804d063a1fac1428fe3110208245a9883710213f5e1ce88b7066a08d43e88fd7203b0d7c80dc8930b861e0280cc6cb1e8519de33b86cb1cf62d5280bc42711fa20dc4208fe116a5405611482311b21404e33a85971a9d40464568c8ca01f22b43168fb4a01b16642cd8bb6984f309c7224f93866a2bf45768af10b2e1b2c47d88371f262bd47f08af918722bdc805c75d20131f5461e4f938d96165c7c94fa381d6)) (q (ReplayFast.packedGroup 6 0x16ac35185e2a107108c5cc420f841e420a85bc5450cdd42a61cd8d4ca11b16a42d58f86a103167c2fa507b91261e0253ec3b1115629f2838c4bf20a316542fa4a7d8c8a29f2827c6cb05f914c61cd8d690a622ee2041c08312860f127f0cf470cdd39d62b7852a992f3f8433440838106325c57d838f1ce941068038b729ceb2d8473a9067166d39d65b08afb210241a45aa4c97810623548208a7b147a2acc579839d192e192473a8b2f209e10a42139050992f235464b90a89ceb16f41ce86491ce941067c6808320e2298c5128a9b11aa109447f8cb90dae23547819040a0e3020c83388d520e21094834908d165941c604188d505fa1b2c840907b20e142062de88d5084a420285ac79314e22082859c68b01da3682858c1bd07093fbe33d8feea15f2de43a58b6a81070f14041893d16c53fbe0b58652810723540418f429faf20fc7eb4fe183b619ba7c9c7210a721c727c8c1a5019a0422041c0830b7a0fac7f04f8f884a32ce1338f848e330cd438c408381062d8c1f5c93d0789021619a835d07860f0407281c71965020e1e280831f1e021449e8afc810b0fac85990131f262d54345868701090fae85990af1f3a0faa7c7c6cb127a2d5a041c3c52162020c17e4975906e3e3a042c0eb0736235447f8427085223ec19a8fe318aa0d7c7ce823504523e444b5808519de20fc80a89748e330fb476c42fd91aa3d0a041c673066a1b14368808315da2bbc2d8866b02d2298c5128a9b0daa1b5c46a842511fa0bde1e483c305aa0bf47f78b9881070bdc859839b0e3203ac04180a50285020e324808285ef42cc32482f7127a2b1a858c8d5078a3d0c19a86d70daa1b448588a9b144a298c57d8aed1f1a10947628bd11f7e3e1477f80eb1a9e2e641af8201209942c685890b30c9227a4041d0af0daa1b5c7c88427010542c685890b3927a2ce2858c9e90c920bde8578335084a0bdc01e803f07150bde1ce8c5505ed3e4e46a88ff084e10a47c990af927a2dfa81cc22906bd3e4e4f488d5205e3e426b4c33507da35a2041c0eb07361b5436b88d5066a3e44041903906bd3e46075839b066a3f8c62a835f0452416401e803b027d3e3e151881c87d7235447f842708520e747f183eb18aa3e3c49e8a8e93d302ac053872285ef0e7446a8f9105ed0fae1ce8f96878b0edc1f58f3b13d22c541e28f92a15b0fc416b83c09fab10a42138b989f6f1c7438d81eb0a763eda4d9c33b1fa90f164f483eb076e3cec58a89b316062c241e28f42a01323fc213842911ca1c6c81783f10a762eea1e2c649153e299c51486c50dae1b543688b05215a1a34347842511fa40245cc898d17720fc416b83c1078a0d0c0b950ad8da22c1436a86d70d8a2a7c5338a2911ca0fc41f9842511fa20dc8048b99177220bc4158b0b161e1d7c40e8a71203f1fac3c65009908a36a458649b39f262ba44d98395161240242128ad1162232c433b8b04a0133e344d9c425136623fa548caa10032007400d8a0c93672c2457489b316221a2447283f307e2109447e8b090da22c1445685b10daa1b5c54f8a67145220dc8048b99177220bc4158b0b161e1fa43af8a91114d402641b884510822c3458787650fba30f24d9cb090d122a7c5338a2911ca40bc1f483f107e642b465888fd11fe2c1441b86d7215e42c44d9884510822c345878765201126ce3448b991cc2023482c8bb91366281c005800f105614ec29f831d108e1c8c2e787cf1fee407a858c837153e299c5148b0b105e20945dc8b0f17322114586876520b942be344902f11ca0fa41f883f3215a23fc36b88fd153e299c514905f1ff340bc730805d132614ec7fc50ad8d122a7c5338a29076e107c214842717322ee424f882f105614ec29f8b0b161e1c6c39185c70ebe23e40f288930b36413423781ff065a0c9c163881d109a2c343e78ff70f4927a61f589e9215a3dac6f750ad93d20fac856838f21493a5e3448e96a14b27a41f590a5215b2bcc8348af0a14b27a41f590a5084a42a2855cf8711fd42a65a683b71e760fbc19a8def0c970f0c32588fe992f0fbc7228229066a0d742988fbd169a2acc51e8a7b1bde1504342896b136227ec64b90771ffa20ca853c67f1bdd42964f483b707d63cec212906920e328e45579070a14316a42f2507b955e29dc51c907aa0d319e46f749e993d22bfc1c790688387070c05f8172a0d341a44f490a107d5428e25c85e4a1432cec57f90958b56425284fc1c9037e050284ec1cd0d9e2e6284dc7490f9a1e0284acdef0ce60fbc59d8fbd16de0cd483f4c97817202f41e3889905f6420a4f4d0690c920edc1f58f3b192e2bcc212838f156628f419a83ef1bde15042988695032a0f0a34ac69512b227a273ac3ef156628f419a8def1db2150434a89eb0a62019264bd06907d60edc79d84251cea2bb484a8c9711fd42661c88acea12f006c4f94c97871a1b445778f8d192e2bea84ac8ff0daa1b5c7818a63144a2a6c820c3ef1bde1a3419a8e45078223f416f90409ceb0edc79d838f1ce94246112809b04f941ae00d8a1e9ceb424484088ff1bde19cc19a83ef0da2314c8358aab1d8239d2835cf03066a41ac01e8384a10319246f78673210241c46458a4ca12715fc3905091871e3c0c47f8a6f154e28c4835c6d50dae37bc3468531177241ac5cc508f933203c2846caa71462) (ReplayFast.packedGroup 6 0x4c8b38a1f230a28341c980150026005c8cb88a3006200d40f98e870fda0cbc3f08a43052e281412e87490a5a1e945078837103a0c3413f4e87802a004c00b9185141a0cc44518037006a27cc74383e906b608d48b44e87802a004c00b9185141a465c0f989f31d0e11ac20f83310706099c3ef8a469d0f005c00a80130662228c50a8037004e00d418d8793148608d41ad835f051a0fa407580e5203623a452988c91132414c4af804c83e700540098017230a28348cb8331114600cc0188e87148645dc4f9823506b60d7c1f480eb1446467418d8327050e42940fd846d02ce05740f9862b0261429612e8017002a004c4f988f30b7a283444f88a5114601bc0368071147e42944f78267148e460c3df8837109a15dc71582c9014214ac47489e723321b0c334519d802e0054009917713e623cc8c28a0d113e0cc4451846b08e6107c0fd81f1214a27bc21880a104f20e0c1338a472337215c3df5177806200d48bb5197802e00540099167143e228c01880350f923a1c52187d1232d46660f081db07c507ce019803103e607740ae5195883e0e128c9c8a5006e00cc00b80150026179c35186ad13ce1b2c51f5185a30a295c8c98017002a004c75183e9068a28bc209919514a5465e8bb8a26a32b005c00a801311aa22944728e950ce605a46db866b146619fc4f35193868a28bc8c4c8d50d8a3d0a8c2c89f230a462438387090142464642e918f886e24628c4c89f2311461644f91852313246c48b885d10b610e40505185946e4614751889f006600c40098f332312462c511815d088a24648c6c85d10b602828c5c017002a004c8b38a1f0662046c1cc8384a3131b1451b8017002a004c01980310e0a07544f3815d0b3a461e6d68a0aa30b0d145178017002a004c44f841f084a295c48c891b10aa217442d884f140a028452587090e0a1d4451b89e70b3a35fa8b3c9431cf6459a667c945199d460e44f88a323031ef43e1885904f145fe3a6874f176d45f613382869a67227c45286f51a6545ee48c87090e0e10dc050517990621d343a78baea2ef0cbc1505167913e459c8bac94122e145ce31f88bea2e318fc66051678026005c00a916714a624e48b0d16111d145be13389f2a2cf459c036807111ba229436186391cf9438645190e0a2db128c8b5c4a1175d459e4a19166a2d31e4c5215167914a36dc5198013002a005c8b38a53147e1a248b583e922d228ac1a28a2f119e23928b4ca3f114a36dc5198013002a005c8b3916914a545ae00b8015002645ac8b48a0ca2d70e9c7515169946e1a246a98a23113e0ec432288c2a2cf24e48b088eaa2cb15c43375161802a004c8b051638d76239a8b0c41308060d3a874c61f21d1430e133875321860e1a8afc10506e145763fa8506a2b7130c2628b9a8837106420d8078982b23a4473841908363052637c8e911ce1e340da8c6ea2b30ccc4558b77115a2d2c1c683b115ce046c1d78e0715fd455e2c88504a2ab122c26e51538d9e3dca8a8c3e105ce0f9a8a7c2f904120ab28a6c89506b5452e29984a4a293241446d8b1ca28f241458e455b956a006c00c8a5a890f22643298657090e201c36f85350ab52eb61178bac9bf31d946fc51458e9e0cdc44c514380822ee489b4d339a66184a8a0c899070a0e0c3a98113022e2e7289fc3ef06b944f61d28c80a277075c09551398ece1da450751378ac207345cc5135870a0bfc1c3513381be0ce41ae4ca58bc617940da8ca498233ddc60851318fe644be0288502a25b12d4860512b80360074022512983f6059a893c7eb181d449636f8cee9f7b0e747de5123909a1efa890c033006e17a268ac5891a29447e24e85dea23b0ba43c6511b8b1e1d1288cc32d08dd445e2cb8652a22b032c0845113865a221a67fc93b19fd422611a908906bd444649d90e6a21f0c74143510d84060b4c157510b899217e2884c2070475441e075813ea20b23541e0880511f9440e3398deea20307ec39f50ff8b2a2bb287cd0f9173143f62d586990bc543ee66686e6a1f3414c44c4c4d9156313287bc75912a143d65d890eaa1e7127406e85caa1e3411411a8ab6a1df43ac5a98a4b1a5143ae532875f21c134e68758d38a1db00cc01b8a330d5a17a2875c0af01661c943a250e98b52178a873c69d11cd438601a80370f2534e605780b30e8528ee69c801314761a742d890e10cd607d40c450e5808200f42fc50e392ba0132179c28d05120bcc18e50e18d3a1bac39f50df80ca278a86ec6590c9e05bc0b5867d175d419619a83ed20c9436e31986990b5641e25cfc627173d22f61e28943117943663d188930be9434e347905987e6239245ed0d307d62c54584842505fa1b1436b86d50da22c1458888d5153e299c5148b0915d223f47c6833b1f0a3bfc45e90ad04ce097c5688b0d20b236a458150d791aa23fa86ac75f17110bde19d83851f7e166c05b80bf05ee172245ec8d511fe32c436286cb160a2c1c2d888bd116632cc58650d387d60f1449e8b12a1a31d5413087a4a12b19ac7c885e687d70f1404183eb212a2bfa867c7571065425684a8943170142566f78b65073a419c59d90951ed543364b08966a1971274864c5970b8d431e3ab895087d7020c1f58b82a18b12e486050c3823a2542860c5a90c42177a85fc6250bc542f62f288a10f2542ee17a828aa173))) (q (q (ReplayFast.packedGroup 6 0x1c14511891b03e222bc5028ed32392470c0f151c99da607c40dc8a1d142a00cc0188017002a009c00981d7030a057451783ad13e6099c3d48f851f6f10848ad4ea3802a005c0098fb71d45471e38286689f6f28fc0dc8017002a004c34490671a9e27bc7db8705030a19aa7dbc015002e004c51f89e70d8e3eda8dac439002e004c44e85bb0e0a46e2525c017002a004c8df8a3f0372026c0198031149616ac4f386c71b5a17dc7db8a230222294c0f8815f124e17444734a4b802a0ccc41b81f300de39f48e38a47115e217c4538a4b05921d1c8da8898a38f3b4c8e3863b1445471e00a80170026287c51f83930666287450a8027023636b489a83870bf21b3c133915b1cc2037c4ae804f027d47168c691b7002e005400991bf143e10e441b89330df6246c44d889d115e28142e191c514ba18cc73e51c587263b4c0fa85eb066606e450e8a15002e00540138013238a1904505812d023603ac0f191350bf205a4064915aa38b0e4c1998a1d142a00cc01880270e7e19cc6a78bd11446057c8e1c111226a456c2fc45c3806e00d42e151c18df6246a7dbc013002e00544f38a3f143a009c77c88cd1ca223941708fb6a37f10e400b8015002622a4496891b0d8a1c240ef81d5146e461c8dec03300620ec40ae51bb81d644fa8d7c1f3006600d48d751b7906e46340dc91b7235a10e48dcc931123546de4498a1d006e005c00a8027002600d444d88a9115e22c450f8a05146e16842cf879314861f2c3d187a5098a2e728d6c017002a004c3828709235946d60f98017002a004c46588d914a627bc21a840307bd46ce0f98033006a365a79fc1f3071a0e4c79f51b183e60e341c78f3f9e7e28aa8d7c3a706e546b64f3859d146d46ae1fe83de9def23542148ef6a35324fc47451a7806600c40fd864102bd14e629b85391b65462e0d0819d1b4146163178616a2cf10b45cc51619872292a870c93f11d53a8e4738a5283e7005c00a801303e63a8c49e8a529d4707cc7518947147d3a8e8b0918b14ae23241988a1d142a009c47290e107d20b84521882f205e461436b9167145e0fbc8698a2b17723f645cc8ea311fa0e3477f5167a316295c8b088c911ca0b848708a43105e461436b902f002e00540099167143e0cc450e8a15004e0d1450683931e06468e5dc8b99233b10ac77f88fca30b232481788fb11fe232450e8a15004e23e41818e51230a1c728c5c93103e545a6161881ca2c3229481bc017002a004c33986891b6e2972795c59d0b2a3a1e4f38a5d1cb31a8c2f345c38f9645a20f9c1f3002e0054009889f0662170c52b8e5910aa217442d884f140a0284525875108723cac48d4e59913e005c00a8013122e24640f0841f1d0e10dc1d280a114161c1c8c58a368b8707cc1c68017002a004c19888a51146287450a8037004e00d48b08e591b6e28cc8ce8a530f26290c2e18a2707460eb45068a0b106203ac76f835f234608bc34890368b87290c1c683310b8622648c986930d221d3c3a6838d0662287450a802711c620c43bb87751ac20d6c2e58bb7145603841d28a228b87005c00a801322ce287c3e88331143a285401391a911ca20c441791a70efe170c1af8a2b068a28bc1f98425206e097c7c251a79126287450a80270b9e1e040ce91a6a353224c50e8a15004e1a4434985bf0f0220c48d3c22b1b2146962df8898a3470e3450e8a15002e0054013801307460eb45068a0b106203ac6b0835f045e403444c91a18ef2172a8cfc5c506bd46764738e599cb2458600b80150026232446a8a5318e227ba72cc673002e005400981f30662287450a806d004e01c472c8a3321c2290c8b08a530d821b0c47282e1104a20bc50791930b2a0094375919d233e1dfc2e7819d06ae3584515900d074608ac4f9519f8026005c00a8595004a07cc1c6889f0662229480d835f0b22189c51587430c2e0e940fa8c62a33b005c00a801322ce287c45187cb148e465e426905ca32722643ba85c6a3070d7c3bf85cea14b15fc0f487229cb3005c00a80131cb245845294e59914a39f43398017002a004c4518037006a23941708793148620944178a0f214a460c72c88faa307229473e86731146287450a8027106e23e4181881b0a12460c51f871d205e39448c2c1bf1775460e3398017002a004c30f8699146e279c2ce864ea14b229473e8017002a004c47f8e599cb2187c34c8a370db6279a72cc8a51cfa005c00a8013147e1b44310802483e7005c00a801322ce287c45288a3143a00dc0198027006a461450681f314ba39f42f38673214a295c8cb918314a623244728def05c20fa41fb89ef0f26290c412882f0726283c5dc9193083e0f5c72c8eb2a32719cc50e8a15002e0054009846b08da0c6c197873713e628fc11a902f1dfa0a1c1318b98a307005400b8013230a07cc52e90a514ae00dc01988a50bce19cc35191930d5a279c51f88d311fe1c7420f81e508e211b41978403078a28ba852d1851d0e004c00b8015113e0cc448c891b10aa217442d884f140a028452587511e571c243828a3713ce167446b88989d0f10d479541f383e6228c01b80350f26290c00a8013002e46145069167143e0e4c198835b046a289c3fc917683e707cc52b80150026005c8c28a0d113e0fa44748a5307de27bc21a8e831232246c236885b03aa02820f9c017002a) (ReplayFast.packedGroup 6 0xd411a8a27065e35c21e2ca570e2e235401b8033002e00540098f430d96423472c40a18026005400b808514a601bc52b91b3141a028451f83c508820e444e080252026297431185a91cf911060378a570026005400b808514a602841e28649127201b40388a230cee18f48b143c58026005400b808514a646cc5068939078a0e441c78a231d9e289a1e2c013002a005c0428a531272279c6bb8a332366283451783c5088203ac3228a22878b00540098017010a294c8d9893900de295c0508a2f0cee282c4e08025115a230c1d783c4938328bc490c42506762f1a33bc0330062004c1d8867702ce23ae0b181f10261110649c80150026005c8d98dc91419028600a8013002e46cc5068a2f11aa109419d8441014223ac44c80150026005c49c8921141e43d4521874919a6291a490c74b0ea2290c6268a468143028449c8017002a004c2ca8597004a279c31486eb1475028600b80150026297431a90ec810b28bc03780a1010a28ac49091af149d248603780851456295c79f88d5084a0cec50e8a151d663d0c65c838507063bfc0e5808d1362235419d8425215a07cc0198017002a004c01a837306ea0e8c1f489f30782097c88282ae810b1c5c52b844107de2354212833b143a28540138def215a3acc7a18cb90c961c642a080850d2923ae3148643146e2f1c50545c3978e28da2ddc7f5118d11060198031071a0e441c98a23149e0a963219128814328bc00b8015002628fc8db806f14ae28bc46a8425067607cc50e8a150066009c01a837306ea0e341f488e521a642b41e08efd19720e0c3468d6105f23982037c1f300de00cc00b8015002600d452589210b76294c2e1841f086a10dc21c82c701420a94515837308820dd2152c013002e005438189e70e0e28dc2ce86f91df215c451788cf0d8a0fbc152881f141d0a9619d8a1d142a009c15245d188f214422e1c9310026005400b85bb14a6292c49085d1143e1b140f980370066246444e88b1146e3ccc4758a3f206e473438d8a0d066636dc4f78e330e0a1c0c05082f10b86223c2ca88e514ba0fa42f3865f07c1170e00a8013002e22c451b88af140a170c79f91cd141a0ccc36288f31b5a288c4e08c129c67004c00a801714a628fc81b8a15004e279c7a988cd0b3a28cc44c91931f8217d2475c6c5002e005400986ef13ce16746d691a714451746454892d123116ee52589270b763cfc5278f1d1242004c5258f2b1e6616ec79f8a4f002a005c8d98a0d0722288c8de89272362289c647838d006200d421b827f089e0a5a2ddca4b12423cac51b80131e66249c3628017002a3a1c50f8e330b26227448c84370872028438185bb230e00cc0188fb711d617440b1844b02bd3ede0198031088a11040ae4e87802a004c00b91b3141a0ccc7958a37124e01b403888a91232107c21b843901421c0c37c8bc714463ec48de86bb088a23aa719c0150026005c52589211e5628dc3628e331d0e282a795c927116245ea743c11b006e00cc00b8015002636b46e18e869c670054009801723662834199892712421b1452588f3006e00cc719841f1232226c45788b10b8628147a68a371e6645847db80a105e23cac4e04e878b3a3a1a72cce5913cd27061998a1d142a009c2fb85f5023e0474262915b12d2023476987551382281c44c842f11b221227dbc0150026005c8d98a0d0666249c3628a1d142a01b40198031004e01c40dc81f10df61c148d6815f02ba17dc2fa83ad023a27cc31d86bb11d60fa4201835b145e08a47db5161924e01b401b8031002e005403880130ad61c0c37c89e70b3a13fc31d86bb11d6100c5178f5911b64582719c0150026005c8d98a0d0666249c0f98c13114e24643a38435086e10e451780a10e0e1c0c51b89e711b63f4a609c6c5143a28540188017002a009c0098035115e22c45028a3707060e1412e826d04ce09ac08f811d22b6289c2fa83ad052e46b42cf8323014215445ce4921949600cc0188017002a004c01a918d141a0ccc498891d083e10dc21c8c1314a6248448b8db9143e22bc51b81311e7e281413f8383070a099c08d8a2714460eb414b844f02b9304e00a8013002e463450691bf147e38cc1c98391149e304c5114e339262247421a8a2f119e00540098017231a283421b84390142154420f8333143a285401391c9115e22c45028e33146d4726498891698270ec460951c5913a245a8dfc931123a10d451780150026005c8c691b7941a1c5c6db506d8da641b28dac11f0bed36de51f8017002a004c8338def14ba19cc77c85ab1b6d46360f98033006a0dcc1ba91b508822472525d18d236e292c5158017002a004c8df8a1f0872471451b91c9239a246c36281f30066005c00a8013006a0dcc1d29186a39b07cc0198017002a004c01a88af1e7e0dcc1ba8a0507460e941fe89f3141628bc133811b23970cec1c351c9a36a28aa8e2ca2b087222c438491b51235470e4ac89bd07f146d60f98033006a0dcc22c83749497005c00a8013231a10e4525802511621c248dc4a4b802e0054009918d236e46fc50f809b006200d48e28a4b0f922154502827f0f9e289c197829a9d4734ac52345c3802e0054009889b115e170c5024a4b802a005c00991bf143e17ac1c98333087206e441b8a1d142a01b40138071149628cc8da89311d4619cc35d8d4f17a2)) (q (ReplayFast.packedGroup 6 0x16540e485f50ac6351a908c6d111f617d42b184c8a41f233433c86cb0ca9483644d881ca417227c1f083e7036a0b9c03c520985be0d540328d61113227f43bb820710661d5c5db520780a614027e4c5a31f9148161a2915ea407239c3599201881623a27cac6590c9e07140ca8f94a3ff1644319873aa3fb1f848fdc2750f7d47e64a191f908da07bc03c51f992860cb423551f78e1247d621c891aa31f249c435918ea3e724b464751f1927a47be197888aa3db1a6487451eb8b22251c3a251e9949e0cf44a851e785be2eb429f91e580ca27f441951e38eee45328f0c0ff020e062a8b2c5ab22ca350a8efca990036007400c8a0aa3bb0ccc7d551db836204228ecd1d707060e14133811b15bd475e5a18cb3163147561b980cf1d11474e06e90f4a10311dc8404c158122023c04985930b5617d43638e248027004c60a4c118026304220dc013083544ae009912a993b004c64e4c6f802631ba652c0131949408e009902299cb004c67240978026025a79ec0131e7902560098094808b004c022409980260262023c013008d3d460098f508093004c0244d37802634da7bec0131ef91ade00986b68d67004c3594e8980263a226a0c0131a8134a60098d28882f004c20b4ef180263bc25e7c013179d01e60098078a3a306d40d483e2a39f234c36d88faa39b18ec08451bf8c76057a8dec5450a5146de0d381888d5b1ab465351b385ca0b1a8d8c1ab08dd46be0d781fca35b104c2e151a7872637b28d1c765115e1f1a8c6c345087d461e45987c694cb004c532517b8792082413751778da21c6a5d6c4a309422eb228ac765109a1f02244cc470986145424451638e9244a48b09162a2df17e42b085f6a2c73fdc5cc828705b62ee28b0c26520861e920e0c1190bee070409e4a478bee291c09e5129846608ac5d75121845e0cdc1af50f5823604f2876c63f19a5428631f8486a0eb1fdc46350378eca218c8b4501790be24627fcc59d0d8e17d2784c57d1e113ede08c86dd1b853d4e37088fe9e7f0fdc07383629e6707d42384f2b88da21f42344ef98b3a3be278ec8391cc93be636d85f69d47162444048df911e237c2e34e87912e353a73ec8d30db623fa72cc59d0d8e17da719c6891b65372649c88c09b6f16542fc4d718cd2357e2bc881a9a1b2194381891e989b06fc0e088fe982f247c437891a98270ce444c4a5791962392105c20b04020d6a527c33f0b3622622abc7230aae15fa525c1db07cd291e0f28d5e948712842e34a3f8ce61cea51dc8cb187128de33f88cd11c926664cc80ee945722c44534a278b2e19fc2e44a239282334a50ec7a10be907ce07280c8810b1894850407199723efa036c99f047500de2b087a2806b0b0c21d83e6806708c483a40278fca231200bc8ff197243ea00ac93711cd004e00b8015002602140138a4f00663a745294033802a004c00b8027149e00d452e88dd03e618e40368037006601c42f291210b561afa0f9c037006618d44a285e5113a330201ac027149e07cc5218037006a39e20f9c027149e07cc51185bb87621914243c9430b7507ce00a8013002e00d40428027149e3a6c506806f144e0ebc3fb917680df03ac60b4027810a07cc0198035004e28ac1fe8374806309e43df402780de295c0428017002a004c01889f3004e121c5214a1587d2270633988e48cef20fc7304487806e00d42438a470eba1e4a243c487006e005c00a8013006a099c29689c0890f00dc01a87c90f9e3a8a013c017002a004c0138a530806004c00a80170b86294a013c2350fa20e4c19983b7143a009c464883106be0d6c1fb882f1ac2259c4c589791186121c07580df02e219dc449878108f61292461c42d070a072c47f4487872608d419987d106b60fdc1af83b71316230c24385e1817205c2243c8c9072620c4013833306b60fdc50e882f12ce25fc1af8a15090e28fc2f080f1016e44d47fc4487890e178680d9192890f288c50e80370066005c00a8027002629740788637017a121c4f386990b561782461c393046a0ccc471835a8cef0ccc50a8027113245143a68bb70226037c06440318cee00c44614a33885a045c1c24a2f870e097477940318ce60e4c1998037006600c400b8015002600d419787f922ee0a6c1d6825d14160e1c08d8025145e28fc77c86890b62297431085e0945f00dc01885910c4e141a461c67700de295c01b8031002a00d419788c3147e1fe42c8829b1d4a140418a87b904fd230e46483930666287450a802711ca3c0c77e902f07ea230c521882f2345270680b8a0e918700dc01a87ed0f2919de0428017002a004c4ab8a528b8724f447444418b56179a1e2c6cb11a623fc329841f02d20f8217bc3fb12b226f2050c93d1a1902160378a2f010a02841e28a2314ae005c00a8013143e294c8d98a0d0726110417b8a3f002a004c00b91b3141a0e4c212833b070a04448d342f791aa109450e8a15004e32c477b88fd19720bda220c0150026005c8d98a0d0726295c46a8425067600cc0188a5d088228fc04183ad070a04440b18625196228da220c013002e005452e863721d90f1600b80150026287c5298a57084a0cec1cc844114ba0f1451f90ed0c3e170a220ca570026005400b8a53143e0e648d98a0d084a0cec01b803501d60e0c2208a43200e1e5450287ed22dd11061af825d0062) (q (ReplayFast.packedGroup 6 0x38949168aa5066a44fa46fc83122d603ac418916b01da165452c80a31436237c2508bad1c0240fc54e48df81da1d1c52c80a314361e0446f9208a2d7165452c80a3143644846d085cb0d261a448b5410f82b2043a91bc0930122023c9128a9100d2355c3b682591ac61dac4f285531142179c0668d431c4a188455688cd0e8e16745f74d639572355c3b28abd0f661d1c05980b1015a12743c084f5046a2a746b18884a44b355c3b5876d13ca1ecc45080b30162489491785e709ea18cc3108ab5155a221441b884f1ab62b32917c76b0eda27943b28abd244a22e42a988a3114202cc0588091011e01a4049806b155248c4700825506ea0fa451b8e250cd2204c22c8886a45b22845ef4e018e8e02cc05880ad245922e655c8765157a1dac3b689e511461d1c05980b1015a22e4700922506e6089c3c0849d245b1fe42808de9110948962a988a10122023c04980dd019a03fc3358aa91ed3289c7124e018aa6228c4508091011e024c5428a81155203740668a271c0122e655c8963158a1d9455e876b0eda279405a87fd0e8e0244047806901262a4412c882f106222e454e839d151a08d43c091611e26393c23b8d929c9f286c051896714b2393c13089509e270fdc1b18e8f1e25393e52c80a31436259c6b0895113060cdc6e7c2b1042122e605880ad012209fc14b47b39572258c56280b3016202b403487c90f961f4455e8a9d0ed222143d9829f05360e8c12c45538aa62b344648dcf157222e43b28e4c9173154c56688c911721b1445188a1016602c455e88fb11fe20dc41c841f15821db43b589e5110e1cb47b48f43245e2a926e7cacd0d8a23ec3ae875f1c9d22e645c8553016602c404880931b9e2ae43ae87eb2459373e45c8e4c9217258c56280b3016202b43e487cb110a14143d88abc917302bc8f58553159a1dac3b689e512c62b141028aad0d8a228444d80b301622ad47b488b90bbe178c06680cb0cde30cc40984e3110922e63b28abd0ebe2ae43b5876d13ca02d44b18ac50f9623243a38a59016602b40518a1b00d62aa4918868909fe141c25f87f91ca21e8c3d38a9d19de23fc38e884504c220c40df8c088aa7373c48588a1016602c43f58553244a22e22a9cdcf12161f7c55e87eb15721f2445080b3016248dc55a855311732aa42ef85e71172213c4988886a46f24bc6da45538d8a1d1c0518091011e286c04988310e361c742a98e250dfe2ab42ca8da10a72311c91ac19721bf437c2bf45538e36028c50d88cd0b2e39442e3864f0a7e2ee42a9923393c215fa912c091011e024c344867f156a1bbc7124dcf89221274450874700d6373c55c923112161f243fc84f5153a178c3c08825046a2b04550876d01fe27926e7c783121702cc05888851216222a4b1c96315721d7c3ae87e9016602c40488093110a222c494886c92c7489431c89630ee2489405980ad00d648c431687f51b9e12542805225928648924b1c7650fba258a918c491097948be0c38e630cdd48b64368884a453061c3375225913633026dac0b3016220946da511f9176239a81cc67f1a9d2f06776827881ab03545e04e5b8bd602bc0568091011e024c2ca86890b9203740af8111026217dc72c80d501a21b14700c66b1c49313e19b9038982b3bb472182788f8b09742f8448f91361f12102c205157a1f7c102848f1ae6313c55c85eb016602b403585050a0e12fc24584bd182a17d42fd8897022238047b98a989c0302bc0568091011e024c0af816501ba0414548835f046a0eb454e4c4f816602bc36286d10e7a2ad260ac0af015a023c1c68399153205940b380cb0261123e1028abd016602b43ec8c4f0a0a141c55484bf093a165405980af0bea1b143688ab50e7a19cc2e34205816602b42478205182a2aa42ca85f5097e1fac282420595720814204867311762ad48368ac8982b1e5c2f587eb1c01123e2f5848f0f2e02cc05680930f92487a247c6d1156a023c04880930db6389405786c501661cf434c8aa90b2a1a7456488c90ce61b8c3728a590146286c2e3849d1cb61724472819d0a7e0b845dc8b99108a1ea417f8eb2840b102455a86d11572102455a85eb11e6024c04787130f96081454c848f223e02bc0568593182a17dc72d81110bae46fa88fc749223e1e0491287970bd6489e11a8a9d0ff23802204c9471a71081655c88f30bd6023c0498ab50e26123c9139229223e04cc3e5874914b2028c048808f1436024c3c082df040a38942048ac91192356c728882f20ae21145c2c0651772278c5cc8c4d21251026034806b11de350c5c284091f2108163a48a590146286c469859d1cfa3be471588990bea0c0c08c8115040a456a247c091011e024c0358aa90b2a17d472d849d097a34442e3848f0cea48ae3348e24a453178c913ca59014602440478a1b0126164c2d785ab0b5a30542fb89e51c4a046408a81ff1cfa38ac181915aa0db1b444648a590146286c7288d5b20ae32c4418882f108a41b45dd52259542488e08285e2a4431e0444a835ea43f14148aa8506a43b127472d4801816202bc4005017915e405a2f8c8970be140ee4488387023a046c1c181c9111a1e9477f915b1cc208ac4ae903a91ef23dc374521b911a364a8f3c8cb111e1a242e38bd101da479a90ccb291bee2c8a90bc34506de4856202840700f1484e18186d1184e) (ReplayFast.packedGroup 6 0xccc05880af015a469c1af83e901ba11a4709815c954318ec0498091011e20045488bb1158a0814556877d0b5237cc1998aa1075a422454e4aa1816202bc056816502ce04445508df50709338e4008bb1158a1dc403487c90fa22a741d68e011b0920069048ac91c9a48245648bb1158a20043e487cb1c9520069048ac91192338c41b8dbb11fa3b1454e841f154a0e8c4004ce388122ad49078aa9011e024404992091592338c33c8e250b5619cc4648553103620746e0906311fe3d0c20f8ba31549338e5d88ac524122b244648409156a154c4728825105e20c41f48ac119c640bc8c6838d089a0e8c54e87d1243a2a945d18dbb068a0f7c6e0881aa43b23242048ab51dfa29640518a1b21a63b1419d8d611dfe39828c6d20f1552482456488c908122ad447980b1015e02440478067012611a420f918d196223fc1b8877d0d8a1b2c84680ff244a38940c4866aa41f2ec4562840924122b2403580670b7a1b0c2a980af243a0ff41a2922519fa2a743e8882515820f7c5d18dc1103636ee41b884d1b762af26e0c16908122ad4048808f012614249078dc11c4948962048ab5119202440478093083e3acc65888ff106e2ab436286cb1c4a16c433583db0aa6209440e8ac0a43b48245648409156a2a9477b88c90d1223cc05880af0122023c7628f43087e1b5490e838d1b9a11a290ec4250676102455a88c914b2028c50d90d3215a3bfc4178bbaa413104c8b5518d8122023c8c6516b8ee222ec477513f86661f4a836c0210211418e2048ab50122023c04986c50d9638946e0866aa07f150429d87229c03380412c4f6984aa0dba6e0c5271b81396e3a487a49c7b19d438e4e3b8b7216dc4f24e01816202b41508213053d371e150829f042609626e0c08f00ce370400f82c503113706048806913ca061c1634aa181ba0d740828aa09a73061c6a14409928e102455486331a711b6647f81c90bed102636c86410811361e1c98a909ac720dc20f8eb292c71a4c47248f79c76193a46fc7d711811b665d888df1592251c6b186c5016602bc3a086730db2258c2ca8a990b8e046c2fc84770b9203a432487170146286c562839911ee239429f82e100ca361c4e6833d1ae7464c2534d639b82258a6abca711f9d33362158eb28dd3256c4f886e8997715948314bdf8b722f7a615c24906e923de4488a590146046c6d69135178e45bc0e68ccd11ed26664228eb292c7251c55686271a71237e49f88de9217149c33448df91ce1a7436c472591fe22445e345538e4a154c56488bb117324f44734785873e35340758cba892b125426e476f8d461b62392c75d0ebe154c56487eb016602c40488093110a222c491886c8aa7237c3b1876113ca154c39286d9114201ac049875f0a5619c40668e19154a2b04465806711ba22e43b786c30ce6228c05980b111ca37bc1f48aa106ea251c3c2888a91bf154c3be88b90ede01ac03388dd0d8617ac36c87251142226c05980ad01262ae49188d57104a2b043b584dd13ca13fc39a88df1192233c5668aa5122e061c61548df92c62b142a9877d11721dbc55486730b2a2af455c87cb00d6019c46e86c3246202cc05685eb01262094560876b09ba13fc3208a991a9e2a842e480dd1aae228c03488e507d20dd4700825491731e5c3ae8d728edf154c3be85eb01261b6434c8ab5157a1dbc55c876109ba02cc05684b90fd614023b7c5530efa19cc836876f15991ece0c383e48edf24c46da45538f6622e455488df1572242c45087b311722aa42ef855311be2ae4248849d0ede226c3a38091011e024c3c0882515821d943b689e5019603fc30b92271521237e450907891731dbc06e855311420244047809300d622e43af87610a5619a47b448b98aa602bc05987b30e7a2ad4344876f01ba17243b785530f6601ac2de92311572371c4508091011e024c2cb8e25104a19ac560922f1c791dbe46f8a990aa602bc05987b30e7a2ad445085e315521a24048808f012601ac4cc8aad0b2a17240758aa10b8e355c6b1876f0ebe22e4295922a8edf1ecc6b1849d016602b46e3922f0ede1f7c2834d63893a02cc056849509fd266644d85530f66228430984950c2e237c54c80af01661cf455a85e315521a24048808f0126355c4f280d10cd638942cb88b90b8e353c55c88250ef62a849178ac091bf154c05780b30f661cf455a88a10bc62aa4344889b015a057c08888df13322ab4309849513ca355e3b1876d1aad26662ca85f9243a36ca46fc553015e02cc3d9873d156a049472d8aac8f67154c4508091011e024c03587b30ebe1d843b1852b13ca19a471288df155a358c54c8999155203e483e49998b3a1d843b189e5016a1d7c560875d157a028c50d867f0b9228ec6d98a370a7e462c1a9882d1331358e0478091012622842a9806b0f661d7c3b0852b0cd2389446f8aad0b3a1d7455e876313ca2b0445c8aa9147612e42f380ff06662a4246fc08f0122024c450855300d61ecc3af87610a5619a4712862f153222e43108aa89173165c33f8963158a1d7455e88a30e8e02cc05885c901ba03ac55085c7146e14fc1f482e106ea1e141278885153a20dc3e790d10f4611dc6c347b38aa60244047806901262ae43d98d570eca1db43b58abd13ca02d445c838d244a2a4412c8d63246e2aa441788df155a18bc54c80eb144e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c00d8019003a2812057cd17015b019c00c801d003634da051c06719a9024e00d9022811f1a24047409196722e0c6138b48811f239444785c680cf019c5d88ac480d7100c47640698d12353a033c0e71572019c54e87f300d2489c554406981260244047806b15220e4c0738ab900ce2a743f980a31592154c03486731f8e024c048808f00d62a441998da480d3039c55c87f301260244047806b1522154c05880ad00d2089c1508791075a127472e8a9880d3024c048808f00d62a4419980b1015e01a41af835b153203741f483ad1dde384c23440a388122ad40738ab90fe6024c048808f00d62a4405880af015a1a24051833301662a641d682a1053e089c12e835f01ba25cc77740b381260244047806b1522039c55c80eb1b8a173c113849d0f29028e0498091011e01ac6c34067840a18140338ac880d3024c048808f00d62a447438dc480cf102455a922715521a240498091011e01ac548839d0502039c55c8553016602bc056806900ce1e343c58d5504a6127400f810d014648942e380eb155a164c54c862f0a0a057c30888a68c0b08146ee45ff8eae41da102c0e70fd62ae2051c0930122023c0358a9108122ad452c80a31436172c2e788970d0e1a2c80a835e80d72ec40738ab90fd62b140738ab9081217fc556806b159a081488f84b9095a2aa430286471b1e16544f283a5049243ca035cac501ce2ae42a9878b0bfe2ab40358aa5244a2b22035c0e7157212e424e840900ce01ac3b786c28c0b2b145548aad08122ad405780ad040a191c1d280f71c9a05722ffc0e71572102455a8553016602c43be8aa90bfe12742568d8f0c0a229c4598abd18ea2a743e78267110a46b441b8ac90f4a1a2444985c68c0b039c55c85530c0917fe2a980b3015a17fa3bec5eb0efa039c8628ab8995b0cec51d49ff81ba0dc2302ccad13fd17fe28385010c0a17fc2668e56a44f039c55c8553171148960738ab90aa61e2c91284b9155143ce0738ab90aa61e448798372a44b039c55c8409156a154c90ec6891fe236ca909c0dd0b9d36966d2835aa41f0d2c4535209916246362d488a6a2f71b2c33c871a8edf19cc3be876f1b662aa28b5c39306b9454e06f835ea23f039c55c85530f1542262f38367114d418e00f81089e870fa48d34efb80420622727c7e9188939360888c269c9703ac1c8835c9c931b546774e3b820a0ea41b94e01915e229a6fac2dd05b20a1a10ec21d04f136d63eb88ab1189359e4a18fba9583085412a40e79582039c4988acc95832b046b34c5b8b62316a6c2c01f021935ae1d4863b020a2fe26b3cac901ce36d45664d65898a454a687c84f1262338e21a891895831dc488f4aa5924e331a4ffc5b50b66279245dc02309792006199838681e722bc42a8d0e81cf1dc405880ad0122023c034809317622b144008a9101ce1f243e887cb19c62a7455e8a9907320ccc079835b1b8a0fa455488bb070a0e1c20f842504ba2a9414d8259142e0d2c1ef48bb8222046c6288aac81e7039c6718a9917622b143e58abd0fa22a743e48553016602c405682271b0a0a6c12e8d6702362ab461e84d5109a03cc28243eb939a1292073c0e7157a0fac4ff8ac887d7024c048808f10022a4420488f31aca0fac5608aa481cf024c048808f10022a4420488f31aca0fac552877101ce2b2445d8aa1880623ba073c0e70126024404788011522359454e8235213614fc3a48aa11532102455a8a590146286c4648f031062451444c8d6100ca0ce45db89e308ee1e8c4218fdb0afe079c36b872081cf024c048808f10022a446b28a9d046a2ec4562909b0a7e2a8454c839f0e92458420488f307d6225c23d835b06be0fa417080e701be393c8b58d6a9b7737cc7304d6597622b146dd88d501260244047880115220cd470087491132102455a8df515422a641cf8d691dee296405184251e863b141c28f850d963bfc41c8d65173211ec4c689ab0f02070c88683c89c03102455a8bb1158a36ec6fa8aa11532024c048808f10022a441cf8d691dee0cd446a828114b2028c2128f431d8a0e147c286cb1dfe2e64718898d1882070c8bd4df591aa102455a86d51e8536ee2048ab5154a2b0456488c91b761b546778abd0fc239226ddcbb1158a024c048808f10022a442048ab515422a645608ac91062232478180a3143620bc5dc8dba9be7211475982ff1cb536ee1cf8a5901460ccc5198b991dfe3332560c40322d52a865508a9d075a36ea550c0930122023c4008a9117622b1456088d511920e4c4468aa106662aa40518a1b046a0d6c1af878105c203b46e0c53f05ed2b060498091011e20045488aa115820ccc554813317622b142048ab514b2028c50d83931dfa36ec1d68a9d046a0d7c07680e5203622648298985132a04840f5913519a22e626ddcbb1158a024c048808f10022a441c98333016202bc0568dbb044e08d454e829704ba0e0c1c3841f022211a477d815c95832aa42048ab50da2370c5608cb106fa37ca560caa908122ad43688dc3022223cc049808f0bd61c4c4008771015e02b403388c911aa23446e08ac9154a2b0400f834b058a22ec201810d07be057422688f09be716542048ab50da229640518cb111f622643a4874b24253706048808f0126232446a88d311a22b245528e25158222ec71d866b0cd2061c29389e49b77) (ReplayFast.packedGroup 6 0x229444e85931e8634249548079086a0f7c1f082bf058a05a40d48177168a2fdc00d88d71692216c48f86c50df23c9432952a5a45e2d0a684c43507d216a46dd8b411e8616bc2d680250b562cf4452889d1142342420681b5034e06b45a483e7119a239410a86790f261e3459f85d3125e246443887449a13009403c92a5048e0b9c5a2878d200e08941f387c9168609747b687511a121e927a1c5a90b5e16b401285ab114a228403a807719ca089c10a8249254e3d0c58252a980e60ae4953c3df07ca10f40c552a5858a20743be88650a514a8e20083ff00f11756450879309761754950c8ef2537103420580789b7716a49518b4b0b562cf4469929b114a22846a08b491b760fa41ef841f11fa20dc9504dbb91a62aac5398a35104a23945a28831105e1a1440e8d61106e213447e88fb1686073436f87cb1b754a8e2d492a31692248c5fb88e908161ada951d29b0b523774950c8a1104a20745a2529b8b5216bc2d68025058a2d1494d929f904a2d2294dc5a925362d2c2d785ad004a0ae435b8bf6a53716a42d785ad004a0b145a2874b0b562cf446b82b9076e2aac539859311e6226494d883f10824a7c5a486b725322cfc7c38ced190a2c1419c88031f294a7e2d485af0b5a0094162929d904a2d128f0d1e106e94a6e47985a90b5e16b401282c5168a16ac59e88d711f620948468b49253324ec90152058b520e4c582838d07322b5c1fe92049a8f23f465c8d46a52f4a5c3b5876d13e54a5e40d88210622214484b52958c923c6c62c52939142226c5cf5291a51e2bd43e78b66a51f1f2c3e88af6a3f32db43e88afc80cf019c8fc520b80ce482a90bc067242d481e0339206a407019c901401380ce004a20dc067083543be03390ee993b019c64e50eb80ce43aa699c0671a6531be0338c6e994b019c6524ce580ce339200dc067003500660338018803b019c00e46b780ce1ada359c0670d6535060338d409a53019c6944a6580ce299220bc067082d3bc60338ef0979f019c5e7405380ce014a600c067180101e60338078a51b0b848e1528b8b32166c5ce528986b60d7c3c0819d0a7e259a943c23705c20d6a942c7df10ae134c247528396ae39f45c1528180ce024c00c801d00360124247527f80ce1a943508078a4fb0bb412c506b80ce00748354e7180ce1c0c3828e70a4f718347a75279912a0e1a93bc26716b949d644d8b88a4e7019c37a8f0d1b7210f46008e370c3616d40955215928239ea845c067242930460338c1122bd065e2ca85c90e3a422c0cb813503d603bc4be8994a4e3309c36885950d12356c46485c70b921c7472888ff11ca14fc09a830305c20172937c6130c3a18bc095509780ce007484b526d80ce3a6420d526b8ae616c43388c5b0cd249a60d48ffca4cf499c30b85a90b6a042a933c0cb02553c660f08f18a4cb227c45187c31e620c5413c52638042007c25e807704b148463c0888d11261d24829874d13a24842930c6330bc5497e03386ab0d5e01e26c3c8911b0d4976350866ea4b749642dc85b714a623245095259a4ae2e0c4668b58a4af23244698b56a4ab208440d8311058d494e09681e2a4a3019c00d8019003a27ba926c81b249a207a488c89b1222206a927c84f1036207c48c924d8eda492e18782c6a493019c353841b11d1491e0d98370a48b019c49c8d28a487019c74c8c6e804f22ac0135241875e250c83a523f8ade124c294523d8046148c164523b80ce147c03c869f02f219aa61fc7e7187d48e61a6834b14193ff60eb8ffca46f06745dc522f8fb21efa916c17f07c948ae15e881ca44f1f2c586522589a2184a8fec839161d385e3fc8e16a3d3251c75651e783f61d0a8ddc9831ac1178632b864f038e17828d9c85b122d468e3a58898a2bb10e421b8a90a2b70cb423951598b2a35f28a5c06722261aca89dc129012944e60ee80daa26f0ecc5fc512b884a0cec1c55129917a2c02892c72f110d03160628170a23f09cc14e50f38aea028a86ec2ed07bd17f637288ff039217f2869c8ff11f6193c181855f1a8d431603387f50b2218fc243873b07620ebc029915d0a0a122c69750ad904a2c3a824c33b160140c62a3852aa0472c7c11a8aeaa02b19c433481a90311400603986c29ffb03440c44ff780ce00648954fef9d2e2cbc33f8b4c9f8f3444338866903523f062a686c29f67165444c4f7d861e20727b0c70710ca245a74ac86712313a1e033801b003a00645294e5789ba393628185050a9212f270ec0510541385e028829e9c270c54049c06701253776412884f1689363e46d8d8e9a631f346984d4d91263f0254cc39f1a99020e1a880828f83226c54c46bd80ce069403c448f891e1f0235cc6b900ea1af202ec8c900b9369601591e69b1f165c86e4d87912a47a2325c8d50c9535ee0169128975b00b45d64d558082456a68bc8cf215933560169014810723cc0414bb191a230e2566c03f1fed2b2619a91ba958b029c70e4abd948a400255cc8cf21a52ad646d8fee955b11fc7d94aa991ae3ff2552c5791eb12a763a88d7a953322847be4a5990b247f250dc8d322492796020913692e722cc81848ed8ed23d823c8c8d51d291df63b68e168edf217c8d1461188f2452a302c8a922b1083e16b820e8aa70c348244409842a46ca102c0d12275039e3b291388167140c2b485068163)) (q (ReplayFast.packedGroup 6 0x1b1437e870326cd4db63c08b6ca6d71e045b7536995fe37845b753678696007c20f88ef26ca22d46d89362a6cb4d849ab88ff1e894d8e1ba913d02154d865b68b7515fa3564589535f97062d243688b62a69f4d3c5a0535d96ba1b445a14c038ed2300a9adc34b079a4d62736ce6d16d21d445b3535984fa08929aad35516954d5e46488cb16f94d565b28e3316754d4e34485c6a6a32d1c3688b60a69f1b445ad534d916a229a9a5c68916b54d263a58780a68f4d1428b92a0a68b19b41e788eea6870ccc5cb4cdb915e336a9a0c6690b5612f42a484e30af54cfe2068078a677174c83c5141916618627d2c699128e47fa4d2d141113210ac7d2449f836606d43398019003a227c24f933b13de0cec6f78a0d06e20e941d191df13e6269421292e5115e22c4058802504ce35b24d2c019003a2e5c5e389a4893f06a403a920b093e10d4972449f80e6227c0da81a907ca0b2403a920b083e006400e889b11923acc47f88370d8a206c294849f0d3e296a24fc073031e01d400e8019007227644e2889d076e05fc3358673179e1a9490581b3036a3a1c52e841f11924ce436a86d726763acc47282e1093e1b444d2ca0511664b4a24fc845173226945dc83f9093e0ccc5e8933d973a0e0a99dc89f071a0e4c1b88a0ca673232447f533785c22eea99ac89b26614cce03c93318a3e206a916d08b24594cbe0eb80d102614cb65ba867f16a14cae03a807708394ca64a391e6a64f1f2c72d490b8b6e242a841c42121054c9612783a306ed4c8e132883d0f494c86130910ea63f1bdc37992e580364b9288dc94722354c762a4854d0e8940ee19787e1053d37561338e5b0ac6224481d838707063bfc26381c91ba94c6e2d591651a8a19ba98cd2bd06e93b0676085e6a62f36cc2e3859716794c5625485010a86126a989c07925663b32988c241223d4c3e15d8820a61b15349594d1b8b22346a985c34311314c2642f891ea60f228c1b953058eba1ef43e387db04f14c0e3b2885f18794c0612787db0f194bfe1258376810b04140424fc382d63f0a97ec4d5258d4bee1898278a5f31c2497c4f4392463d0a97cc70701253c967928b44a5ef262c0b84be790ba2f9a97ac4b30ec21e2a912c621244904262f28f2302114bce59c8eab9d562cc2978c323052d4bbe26c8048a5cf4b8c97352ed9c261f0a975c7690f8e215c42c801aa5d313643e3472d882e23a2395c72d0e56221a973c1e10af20c5c972c019003a284a971c57903c20c5c00d52e181c235ea96fc85710b23fda96ec99f12cd4b6e4128b66a5b32154498891ca5af149c92a52d589b2136c00c8048a5a7007400c801b00491eb694080ad0f5a228430e52d192ba013a967c0530a094b3603c84bb0bbd4b2e3b4876700893a26744810b00e60952964c82515f94b1e3f3848ea58b09241b952c384a21e4a960c4d10c3548ee378923aa57f214c1928884a57b0d241a38a12a577207c40d8223058d19de4208676a57310e448c4ecd82020dc230dcecd0c354ade33f8656a56b21f417752b38822103c03c52b18b2e2ac2956d2ad0cd54abe2d58d43255b19a40bf851f00f14aae4a18e7aa54b102c78a520591b2235c58d51c58c7247063fa8e5e9e8723a447386b508350b2e17382ca9b9322ac3f18dc89bbb09041b74b8b84921e4a2e9cb8b0b5237745a585d3163210942d485d316323d0c12e8f849e8716a46ee8b4b0b562cf42e98b1911b62aac539889d0b2622847a188370676109446183831dfe22643cf8b431a8e1efc3a587d516813d0e7628b4a9e4b20945a04b8b871a16a42d785ad004a22941c98399072e2c1456b8aef020a2e2a6eec5a91a822d242d58b3d0ba62c6446d85af0b5a009444e8593114224c46848b3f0cf24a546f783e9160a377421b843900360cec42d91c511321b142b8864f1036201c5a24ddd9262246c48c857910ba377400d8b4103aa092423788730f193426498889d1a12217442d801b087247026ddc2c10035342644e91c51232078437c8437003521ae4938c9c8bab21ac48c45d38b5216ac59e8aab14e628d44508dbb168234245a588d30baa0fa42e9841f079a23f465c88ff1a8220dc3708b4911ca1504342881d168a20b44208bba8ba716a46dd8b411a122d2c2ea83e90b562cf446985af0b5a00945558a35114a22842e9818f081a069c5a483e711ca0b1410a8541168a1e34803882d0f921fb45a18bb915de20e42968a9d1e3a23ec13289e48ba716a46dd8b411a122d2c2ea83e90b562cf446992050b5e16b401288a51e4a0f9c6a0818b1eda2d240e788e50ce619e459f85d3044e09246f68b048ba722843c687931e86174c846c87b0e7d3c96450908c8bab16a45a585af0b5a00942d588a5113a22842ea8f2507be423610a82b919c93c9659e88d3083e23f441b8f2507ca07640c545d58b5216ac59e8b4b11a616bc2d68025114a227445080730baa107c47e88ff106e1b14846925f1e4a0f940ec81a3254a4aa6218801aa54b16244a387409e4b0b1410d8b451e3a4a922eac5a90b562cf446985af0b5a0094452889d11420f7c1f08eed057e0b1410a81a902ee068c5a2801b0baa2d247928b3f255615e495452ab8b123d0a954c6c50aea23ec3e392a790722d0a7a1c8a10e7a174c3c94f25914a164c33c83c49a1316a46dd8b410b5e16b401285ab167a) (ReplayFast.packedGroup 6 0x329c20f8d11273a48a49f093e527de24549738579003a4f749d48821079a23ba9eec6c514a623249ee53ef9036207c45083db0cdd4f9618b8b95012d4f86334866d11420f6c4105385a7c24e149d792a90f063df421f9385275e4aa49f087831efa329c9f2890d122a207427882c705c6221a9f2cf7d1a86360c0c4807324962074427843ea70b4aa49f087831efa329c24e93e503c22a9425b93ef270a3a1a9f7c1e10032007492886c5083e233c9ee8019003a297437f86ef004a38cc2ad53e5a5524f843c18f7d194e127448584f509c613c425b93ed1b06011430d938527c9360e2dc8d8300314fb60ec80950b7219aa9f2ca5d14a6026401285950b8e1a242ad873d08a61cea9f0d3e5194e4aa49f093af087e329c95493e1275e4f942d58ba5003a00644fa80a300921dbc0588749093a4f9c48a890d09e213d425a93eb8bc64fa600e80190f921e043fc89f3046a2a4408393d4a7cf16ac33593b127194f9665392a927c24ebc2d5809f062e3df45ca889b012e13d427184f10bc64ec40658d43186610dc3898309062e4e8a9f1c781163e0bf45b753e19a224e749ef8ef5277619a45528579246201dc9264ef59a223bd400e866f097a228403b9254a7bf0c5c7c1924ca7bb23fc50953db97be4f2433453d9803215c4914c5b92451379e95983491bcd4f5e5bd8b751bee2bf290ccb2124322baa9b3cb2906764d9a954c7eb25514f568898078a3af475c57753d3a5660dd29e8cb2516220cd41e153cf80b628829e6cdad15a54e3e45e8b2898ab315451652a9994e107c95485ab271e4c6c0c383cf11de4f24334843527494f2e41c8902a79335142468098a047408c58051fda3fa2c329e3cb13169244fc57253c587262c529e1c74b16454f0696d8b70a77f2dec41c8b74a7730ea41b8538fa5524c6c0ec93b10b564e32954c8b925514dee12b82eea553329c954937b271e107c7f093591a222f7c33485b727673de4529538f9a224e749de93b8a6f74aa46888ca7083e10ec9c7866f0cd20f3c47793a4a55334449ce8ca725524dec21f8d11273a4ef477a93b30cd94dee688939d087e34449de8ef526f54ef63818669277716dc2dc8098a6f74dec9dcc01d00323de474353b7904a27d277ac01d00323bd425e52a9a55234a422388eea36f46dc47753b5a76a23544688b22a76b2ca446c8b7ca767243447352a99a22329c9c7866f255219a29d8c0cd26f93d567aa8b2711b22dea954c09b09ee13d49c78309062e027c27884e3110e24343ef87f927464da422984470e264ec430c889f25524e5e9b888bd272e2c029d8c0d1040a4df40b3538f8b6e16e404b52a99cda107c24e87c909e24da41b78227273e1e049d04db1848a0bba653d38f194e36c49d792a8a71f36c465393af271e006a9d7c1e103b2350a9d6c1f900f14e3e9c7876d1ef94e3e04d8ca70b56007c9c7931a994f1fac65353a7857e08929a2c43b087a006a653cca71b62008c24e84bd1a2201dc271934503c2006c21d82bf01460d2c9d38ced275208943fc825aa75739b43c0936512014ea645088ef079e19ba9d3c41f0efa4e967f09358a73f2dbc9a48b7ca68b1df41a5841f268a19b4334818507b6228444e801b01460c5c21d822511da089c9cf53a196ce3c745b4539fa7423f869ab93a4994f008c00f8ca711421e0c25e8d1100ea3f843344ca78fd6329a9cdcf3b11aa2c9a7bec3171ef94d9e57f8b81162a0e7457f8b9716ed329e6d884f109c6008c24e84bd1a224e7403a939b003e006c0c483170cda206c9cf866f113a16c44768713194e089c20f87c926ce3cec9d2d36f17054d9e7369366a747251c44353a19cda1f249b3c78126ce2dba9cfc01f031219b400d8309062e2434443539ba7364e760f081d90cd94e6e00f801b01460624187866f114a08929ccc09d013e10fa9cbc083272b2c9c9c9cb1f104a2c8a9c8c24500f14df60d28188a2cb22f45934db1a6fa16ac6d8809d003e45949c7c189034a4e3627a85e299eb0cd467a537d8fd64df29c5c7510f494e2659a8751166549de93b8af2a70f16c471b5385882e23ba9c1cb190b2a2c5a9c0c4f509c6184a9bfcb8316f614b45ba537d9b62027c04e8023003e12f4688807503124dec21f534ba6962cc29bdc7030cd94d66362934191fe4dc26d8c09f06964d048b283db1b621d8c3c487ed0faa4d626d8c7f51b614de673693778f022094587823515f136c69a09165079e23bc20f84351b621b142b8877d26e74dc447f936f919223445bd5369889a1124443515f874a457a6d8d34122ca0f3c21a817f07b616ac3e486690a2e15bc29284f50fbe1fe403c88ef069612749b4834b065a22d46d882eea6db2de45b5882516fd4da604f809d003e107c912861b0bc6226c095827d020a08949b09371044e39b43c093651d654d9e73688fd0f024d92842d08516f14d965b4883916cd4d063fa87eb26814d6e5c18b3b26a62d929a0c34b0046127425e8d1100ea01dc3be87df0ff24d9c450936f2682198c9ad825b042a0ff41f2535b8d8a0d2c04f801f083e4d6c477936326c94d1e9b48b14a683008c688936f0f92127425e80750fbe1fe49b388a10efa39b420f93470cda4d041ed883726ee089c9b5937326d94dde1a59375813e4d629b9d35711f94dc67a28b82a6df1c0c42d9340a6cf1df43378669079e))) (q (q (ReplayFast.packedGroup 6 0x46fc3fc80d904f64d340ed86fd282a239c437887ca1734c6c85c942b83b64ec2a14c5f10f4d30469b893b51821509e19393a291d746fc9b988eaa83b14b45b94c11a83a304447f5373a6e21b149b98c11281b10945934c11884a4e4a475d1bf0fbe1fe44758947281e5092475c4f709ea1f247e3940d0bba4dc49b68c11272e508c1d28167150a23aaa11d36d1cda4ed4a114c118f924dc425a84e309ea4e0430d889f0222509c1c68f7118223e32a13c9b32431509627a84f10e75508e7b892190676109417e89b3113217bc8eb5421867610943c88ec51366230c68b8cb907e63bfc01e8bbaa83f19a4a068d10a83b2c9c5ba8fff16f546fe06c91bf113a16ac60b8d2f17ee4cbca0dc85d12622462a0cc235162546fe8df8bf7282f1a8c69751bf89ea13c4a0880d9126246fc997885d28270c9c443532f8e061c149cf51bf926213d427193870ff213dc7e38c17123a12d444f885d10b621cca068d450d4a1774338932f282650540e78471237e0ed2a0ac0190311504e959915f1cd211baa08c6ef125e1ceca07c6991a5d503633493e7013a351243ec87d0631502e5988b41269636caa04cb35011e2d7aa03c23526914ff61d3837087970f6c1e540d98fea03621edc34527f90f3e187830905dd036606c84ad079d057e248848d0b6e20847be8b9507b619c40f0815ea80322cc30940d9879e12ac06c53a587262c2a1ecc2bd1041036677887df01b20f3c246848b09e2500427a84910b6e4e947e383d90ce1500e59d8db316954ffe2bd801c87b30f64453932927fe22d29d2c0d9079e123424584f1280212440f093a51efa2e54428801ca74b107c9d25401887610f400e870310b615ea1e7c7f9079d42de0f090b6a7f322cc453834d06963d429fbcb7126862be21e7d3f709720f3c9fb86a327f249fc2ee85ab09ea03642a6841f093a1f2427187df086210cc1ff832d28060d142069401044e0b9412288b507ca229c0c38747280b1e044fa5403a6c2500c15e872526f5500e9b893792741500693f83ff068a10348af82e507ca197c9ffc2050c354ff61a58256a7cb228c3b693e4a7f71bfc9c38c011b714fe621a80d8a70f1bfc9c3440d868a10329fbc3cf27eb1fac697520183ba3fda1ebd201179d0f2e1eb83cb05dd4fa645a93e8a7e72c946f78b10a67316dc99c53f19b6629729f7ce8720ce29729f5c397172d4fa6453870f0692025299cc0210a4e4ce29f0c69f00f14ebe59c859516914e1644f834706923d429b3d1fd1d894c964728b2716722dfc5898ae5066a2a62908c1b3036a0dd28f3cb1902362b4a694d2b32649347e18b891681b31fac06c4aa5917a2c5c9c185c68897112c2268742921b249c69448139266479a0afc5790039036606c83cf02be19749ef81e1102649fc27881e1087e243448a9112902715346979231154a00720afd3af01b20f3c24e84f509ee13c49c285dd09564f840af47258576006c3b68d1e82bf1a642d5841f0f921fd43ef87f9116a4844429843f03ba074c0ec815f0ce2204c9f488bd26ce2c6458e8ad3164a1b441cc8724a4231a6493f85ab083e4084889936908a6059c9f58095016a2a1445e9367145a29ac58f8b19163a408c90853eb887e3df49ef8097025e228c33080daa7d33c843878094a7cb036c04a53e1879e0364278854d109e2e5425e927f27bb24c48894cb3964e2dd46598afca75f138c2d893af11621bfc27a8612a75f03641e793af03c219749ef843ea75f16c406c84e309ea184c30d889b03ba39567be843e888f4acc1b840d9888e1b1406c83cf1caa1a8c7aa841f268139de18b8e76888f395406c85ab088e42dc21f53a9a6d20dc2223c3cf1caa13c406c927f0d4612741878317088e1f7c73644478f924dc420f87df22264e8422393a8a757186c7fe867081b30f3c72a86a301b213c43818915121a078473b939f9d0e3de600e801b00323de29cec7470f8e39b206cce550b560f3c93f84f101b24e74498885b22254e7685b8d4500324ce285bc09d03b2351433840d9879e395427886a50b56027c04d8317061235143388189216e1f7c06c50b79212221a72ac3cf0a9a127468884e309e234bc91880210b6e358c85b86711caa07845e7939d003a15e41968da6a73b1a745e787c90d8a0c5c18981e1013e1c4c8c38309061e107c20b82ef044e4eac9cf4e558b6e008c010890d122623a420d8e54a6b336cc59850b7879e34bc2788d11083e3d5485b9359079e4e1669785b71a22008499ccd630ce14aa659c8db3169142de0108d630b6e19c40f0890d122a1c0c73b801c9ac706a40ec8188994f21cc17743cf8fd60f3a206d08b06e90f3e9c2939d0b56329c477840b081a0f3c85b8078994f4aa49ce93af270a358c99c93d9194e107c2558a1314a6232464952a9a73a4ebc9c28d6326724f642d592a9194e127448689150e062e549f784e3014613c428f876f09ea02c44fa874927d627d299ccd630d8a4e742d593852552329c20f849d062e10ec1878f7d206e4f949f787471146061c28f83e509ea422c2f180fd00f2102c3e487f926c24ce49a34d63a73a4ebc2d593852552329c24e890b17be4abc6a1809713ea026403b82bd079e23bc27a84f127c2358c40e87470bc64f749f44d639426025c04c8d631d0d4f8621a9384a7bb1f249d4c781044e4ad29ced3852552) (ReplayFast.packedGroup 6 0x2fac06b93db0d8a202c9148a05141e522406b8beb0fd64f6c4059229012e2fdc997460187d21b147f0834b116a5174300860f0dfa51f422f845902ca4dd4a0488faa6eb2c5459d8ae706662a628e3c0d717d60d2c45391c726ea1c0c48384f128f94dd61a586692916351415c9374a91719a4335854502fe01e2a44d3531425521e5d48078a8f7232447d5349a6922094a0c53f596f22da458793f515f151962ba85790f8d501e13b801a97d7035c5508beaa6a720e46894d7b941a27d44f99407141d2fae3ef85ab0fd613d425e852f1a2213c42dc88a101ae036424e87c90ff22fac9a9877d1036339c6bd8a1324b620dca08cca30e754d4e06b87eb0fbe16ac25e80771c0a1fe412d85b109ea3444278849d0f9239b4a08935328f651929a9ce6d26a6502c9bc9419a8322bf2a32c8a51142251ca32947ca8231fe42dc849d0f9228344fa8de113e52fae2d587f909ea12f4297807700ea13c42dc88a5113a228424e87c92822305ca3c8d7b0cc62fac997548593ea4fd611a91a6a7670b141f34e0581ae03641a293f5276615342ee927f2116381420653b389ea4ecaa41c34507fa457aa3bc4bb08194ece9fa85ab0bc603fc08380d719da036425c84b5068a422c03c83df05720af49d953f5a7ea51daa40cdb3004918062d886010cd151fe3448b34a8fb006c9d38f63060e221aa05c78126a7502c5b64d7b94ba27cc502809713ea00e44ec8a530132025452d87490d124d4c3c0888f0b32166c6bd85cf033a2392a3bc7eb097a01dc03a80d701b251dc91487f926c60d1412a8215235551ee0c286f10cd94e9e9d3801aa6c70d141fe9362a8f3213c9995477868a1514688908b0f120f7c65a840d030e1af415e82b9279151d619d92189e83027c7a054738b5641242f153a1884a4e82a38cd8115d151be2d590492636351404e93b0a8db190c66740d78fea035aa35d405166550c6a188b48a80b50145ba54699e762392300c601114d519e56687a6a8cb1bb439d54638c6e488aa30c8fb28be20e45ba8b43166638cc5ae545f96f62d145af8e3316695026a04883916ea2ccc0478b5ca81350245bd545d8b621bac334545b86e611541ba545981a20112a2bc8bd163931f62d88c7ca8ab2c9c58e8689162d4d6e815935aa6a34d445c0502ba0562ceaa29c72f08dd35c62928d70a8a30adca27c31f05dd513619d839727b9357e2928d5ea8972c743688b18a843508458e54498a4a1bb43345447878e0f04a22c1c502e5510e1e383c305f60aba7a3c8cf1e8d510658c94311bdd471e382809d01b2305c44e91c70cd615146a2884f269950fe427891ca87b314c5144ee3834e3b8a9a9c01b0ab63a1c9a98a5ca36306c48d8543b9666381c576543981f64f4aa1bc07302fa025c163543581d6172aa19cf9d156550c659f86891655243e4878668a85f11ac23783ad1cd150b66a281290e06247206bc7eb01ad34de05688ed1a6d50ae08e8d54a8472d2c59d8dbf15cd503e0658044a80b1a245ae53e987460dca9f3c81b062220829f2cec5163d4f8e17e8b20a703219c7c1530996922ce45898bdd15c942e61d681629c1f219c15b881c9bcf060c04a4bfd915e4c22542c91f025219a2475c24b06dd04a62b98d4481af3bc406b849d025222842c985ab1a5e12f468880770fbe1fe440d882119ce495442788511b7623ac378942491d74d6c41b887d164a2c7c57591bf164121f641b8ec48253035c06c849d0f922ff443e854d09ea34bc2ee927f281e138c3fc832d0fbe23ac9598e0f025221bc2378d2503aa073c9f2861b27d104a6475934d204202541a480db150a379c094838d044e0b9440e874727c64dac9ae8781163e1e047c78af49c1f153495987df1a5e49fc19687f9281e035c06c8e0f10de3bd6237846b074a46ba707c54d256634bc93f85dd093a1f248108e0f0a4a19743308ef5103a0bbc3a3889b1146089c9c0915f025e036ca024ef5a5660adc172801925ca02c492893d306ee27cc198838d27b9383e7c1881f1c1e10249e9487d97fa035c24e8ef5192e147c68887f909ea1f7c43e8873102e4eb447590b90bc54eb60fa91eaa173041c07f92b300f236c404a487d81ae3bd464b87df09ea147c3fc8d1117fa12749a68d430bc61bc4475810701fe21f277ac7f91de93d1e1f783c69deb2ff406b8f47106e214c428801b25ca3bd49cd8ca327cd3d1e06b87df09e2138c27a8bfd1e8e12d49f385e3209214949cb90b9103a226ca0f8713128e47ac88993aca83f18640658f50a173178c8248525272e42e415b82e300324b940589251274627cc50f88bd24463dc47c753dd884a2e5a9cbc76d1b7620727a3c4bd1a2201d403b86690cde206c40f8f4701a2226c3b682c70c32027c19393a30e254c3e3b6930ea69b05e40c1887d90fa01e28dfc267264d23ae45e88eaa17301e416380fd012d4126334942b0cdd30464268bd497fb035c4278bfd1a5e49fc27893dc97fb035c42780d9174a13c4498891d1232444c443870511360c9c40e801b058d23ae58f8aeb2046426c590487da0420252166c3332091035e3e491bf01ae16ac2d885b91a5e12f42788d1109ea13dc3ef87f91de201d416686c518210b3633681891ffa073c39e9371272e508c1d2816481af23aca0b941f09ea42e425e80771a2219bc03a8f47003e0b343ef8bfd01ae)) (q (ReplayFast.packedGroup 6 0x87c2a6825b1bc613d4271867301b20b3c9c384bd093a1f249bc89230ff22474009883725510b3e06b87eb1a22087c2a684bd0b6e096c6f1867100421aa4278818901361a7427184f527562f3c9188673059e2ed41738ce6859f1fe425e8023093a1f2473682cf154a004c20d92b5044e1e04a4344f181ae1fac688821f0a9a12f42db825b1bc619c40c28bcf081613c427180d90ff2381447452a99cda51ec9ac8db326ea1e02702c86f1c0a4f626f1c7f5043e153406b87eb097a16dc12d8fc70d3e3444338802109ea13c49548189039e378a954d481043e153406b87eb2462344425e85b704b63f1c34f807907b213c4339849d0ff20cb49d18837255252245a38aef168646fc5a05489a6b220949ff5487a6b22d02a40c21f0a9a035c3f58d11097a16dc12d8fc709ea13c4271861b0b6e19c49948204a233446403c547b95de2d0c5a2946184ce4e2aa27c73908dd50761338aeca7ff36cc59a53f1881a0d14172941ca74f52245ad5379909e2e529b9c11b15c14d863a887a69c0b0ad49ff4d7b8092011430d40d7895612e410f86a324fe1a942a680d9093a1f2406b8e050ff24a8c9ad936107c20f7c0c382b91af54d861ed834b069a4e9c04c9361012a3de29add2a3057a378412b932f865a4a8c177472985ce2082393c26715f1196e95183e284b73bc410f854d0cb61c9c36181b5265e197c36280d9093a1f2412d86ff1fc24fc49b887df0ff24dcc65a936111f64de49b2425b8cb61c9c997825b0d8a1ca4381870509e2513a394c49d1fc24d6c3ef94608e4f087c2a6869f00f21c9c394825b290a4cbc1908887106e4fc43778fe1282f1b1447d9370a7e312b412d532f84b61244011821f0cba153424e8b95176a357c9f38837290a521c00e865b265e495403982e70d86339e67388e8a65f1c143628673057a2f3c9ad947b2551196e255825b843e197c32d854d0ce6036424e80d709ea482c9f8825b282e2f3c3518783265e0d3452e8f512901096e2a6825b0fd612f212dc54d0cbe482c27a865b24fe1a649979151069a12e412d532f86960ae41f3425b812e4cbc12d53f1843e153406c865f01ae482c27a865d0cb619cc24e8e63291e228c1a688211ea20af4012927f27e1523e2a6865f2416196c1f38783057a49fc697548da69e52264128b5ea90f1bf4380801ca90b1bb4378801ca8ff0d14453547da8fe2d7aa2ec34507fa0e9ca05c3df060a11aa9d3d2a3274e01e28dbc32708dd0f4e4128b1e843f087c24685b707a619a2846c825269d1cf6846873c87a7087c24685b700420f4ca05866f192e46da2eac8af0ba935b66b68ad4a817502c38184f1043e16dc2468c97289f471c00e540b843e0f4c24684911daa12b49b943d3843e12a41e95375960608d457643d3843e12342db866f02fe521c10f85b7091a19bc0bf84911daa4dd437f86ef192e1c0c00e84f10fbe0f4a9ecd3d925690f4ea278491093a1f2473684ab2816089c254885d00f20ad4190888705de241c1e988a6a89f12c403c82b50f122174190888705de241c1e98782a83b422c1ef53d987b60f7a9bac21f091a124476a85b7192e19bc9ba87df02fe4f6425492a2a81309ec18c53d981b212b49ec9371068a0f7c2548fe10d8a127403c82b5003a1bf437684ab28c14f663fc93d8a15b2c2c8568b12a7b312b47f086c50046127412b9371095212ac03c92b5056a007437e86ed28c14ece11a8afaa6eb087c24685b70cde325c0bf80d926ea0d14254807921160f7c15a82e31dda00729bac21f091a16dc3378c97095a05fc27884a90ff201e4951802304ae4dd400e93a7856a513a9bac57922254a5e412934a9ddb15ac2bc88869dab16dc64b8d7117d74f9c00e47838f06229a300c8a912523a0a27bd0ad1615096e7a88f3c843f1fd43fc860101b2035c10f825b1cc61fac3ef8beb1c0a13da731c77d0cca183a27bc3e909ee329c9148a1f141a52144f94ca79146199473144f7893a329c2a2929b09ee329c33286c526ea0f9c15e840100f1180610f80d701b237843fc86009bc30d2c76a46018fd6096c10f80d71c0a036424e87c90c021d1c45183df07c23c6440c8187252e28346f089f48c031f7c3f5825b043e035c70280d911de127477684f78c0213da776c6c5093a3bb433283e1069a13da776d2291036284c7768a52a6eb0d341e88a1314a62074776c8c91bb1329e3378a8587aa2082307c34b27651806382834d030e00d49ec425b8ff2096c702821f01ae2fac95682bd0cd6061433485250fbe036424e860107be3abc1ed8ca68c032f7c5fa82ed09ee1db47ae8f63003513de50689f5140a35644f9425b81ae087c5f592ad057a1e0c40e8789194e087c06b8beb07fe4ab210fc21f1542035a111caf710722be210fc7f9150a3f843f58e0501ae2fac9ba880b0cde05fc64b86c50fbe183c1a580d9093a1f249b884f509ee13c410f83df1dda29c415c8223274e01e437e86ed096a518210fc80b0cde0f541f493711fc205fc64b834b093a0ffc12d8079096a087c44d822504ba1804a0e93f4843f1b14453821f2812518437e801b064e376418c54098d8a446c22d8dd927454dd606b860f06962fac06c948b05720ffc1ef4a858ff2183c3f587df09e22a145fb932f238f21744989412950b035c1a58beb01b22a14a45889b057243748e3460f8fbe) (q (ReplayFast.packedGroup 6 0x2dd446492db16ba501436a86d711ca20bc41894cb1b220e5c17ad0431d660bd417f82869b2308ac3bf85cf0b8e06746c854cb95062aec73085f315794b6e362910f8b2235444648947292e20dc439885110a63acc058841f03ea11bc50aca150e81354606b92da8467018c80c87c9046628945318a9b15da2bf46a88af30daa1b5c344882f1be620c45cc8e61221e2ee4852c9df2149354657685910e2e2a6c36287c90c92004c96d8947292e509441b82d11aa23aca119d4df00c60e5c119510f91921b5436b86891cc2017447285f393be066416dc57f0e4508ce3e485f3158e2ce45b1910f04660b6c8be45f3a9c220c441788c90f9209943a4923712a617cc59786d50dae2e647308bb913be1a3c2bf88e503321c8a2f9c83111921f241328749246e254c324910f0be529e63b58a78a21f09943a4923712a61b4436a86d72996443c71854e18156029c5538ab30d121c8a2f9cd51197217caa6fc59100c61d24362901900264b6ca69c7c91296525a132c265108a396aa66c2670515525e2c889472226509603c81f9292d4fde15e8078a6b30af48108bb500494b6e28f869b0a9d48de020803f0f4d304e3a4882f1062254c11a89630f022ee46b08967094227449fb900d182625426a8c749105e37cc4a988f9039a396c3d1803f0ac2354282dca9f073a43c26a8c8c929a643ea031c7eb20322d9c57a8ef100c527963b6834b1bc24f647be83e503b2006a4e4cbcf2559018e5b688c9166229fc55b8a410f9227244498e4100c62d6c9a586d50dae23942e385c917320b8429f923680c7232472087550ea6224c32489e51aa2018a720c84517f535462b28e4093cb225446481cd039623f43cf838a80c7164438b8b3114fe2adc52086c521f638c44f2897912a2018c25385cb01c235424e4c8c9166229fc55b8a410ffa1f244e48b5b26961b4436a86d711ca0b846c08845011a38c45cc89fb187620cc9fb853f20b52726362859113920e846a8cadd0c824ca24e4c8c90c921f245208ab714fe2cc438b89c911fa211465c85910d8a35444f282d127c2251ca4b942503f201e428f854e9aa31b145a0862729b927964648b3114fe2adc52094d30d2214fc9ac49c9919223e40e690d10f4a1e8c132856113ca43ec4e4904d1aaa130c44c80bb1b4235442e5496387ee258a720c5611c81443e61d93f6a0331fac3e492db20322da488794cd1a823f845bd8b7111f621146778a49150e2afc418801327562d7c728882f17094eae2d586332755533657c8b7116d239b477894cc95830b9456054cd966a3f845bd8a49150e2afc1a8882f26f22d7c55f8a87149223fc47d8845299a2d14a6dcdc306fa3eca9bcc6891ca240249bc510fa0322dc43f58b691cda3bc47f08b7b15f21f2488783970d8a3e945af86d1168a2be4a6d8af90f921884a6ec2670f4e0e2425f81110c35536e3e492c991f23602887c397166a20bc6f9883114922a1c55f8649259232e4a698b45299a2d7c36b94cb011a08ac13089b7221d534e3728b9927fe2ee2a66c8312999532e36b80e28be72e5c133833d0be54b2659a883114922a1c55f88f92592532c9ffc693231623929fbc00f04c2131c3d345f38f4e0e242f981cb27ed4b2659a8a49150e2afc47c87a32996450c251869127fd40663f5901916ce20947788b74a0331f24a698df71de24b22288d01908fe131c28889bf13a153662b085ed29af120426354d5904a2b1aa69c7eb15ea1f246fb54d1928e458e0fd8d1a9aa31a4425349f9873a20d44fc89fb12d603b46278d5106bd017e1ce8e6113f220d402f92870672458a9fac5910c4e1cea96dcef10fd64b6c5ba8b6d15fa4efc8df52db8fd61f2496d93f4a99f1a648ff509393c6424aa66c6490bd6533441b94caa0031a247818bd112d6259c4d8895105624002a66c9470b22189c375911327c21ceaa65c8fb0f4643447598561039a4fde07190faa7eb2be4587839d16d239b44188b7114922a1c55f93f527ee0fdc6c0842d1fb7210c7ed52dba5b639b441c88252993360457a54c782220502a62c4cd0091530e59088391645530607f8440a97f0944a5ecbcf11dd52ee1cc8ad08c2b16c437586270c292e1e31d8b86a9731d4c3d14b878b562e1aa5bc61d09d6185aa5ac393160552ce19d93eaa93f16ac083949ea96304444d954af971e3072a56c3ef066a0f02a55ce3121871d5486150bb84ca42eaa54c39715d5529e93f8d42a94b21741938318a3671c0c8d954a390b6221aa50c85b1239160e2c1888687af0f5c47347b3869a1ecaa4fd27f0bcd5276266849aa93716dc335866902fe146c03c5499830e2f7c8a883e10ce249fc9f081b50a8e1b0aa4bd3e1292b1d0427c873ea9271e4c278ca7109e2094a989c3a5262552461a68a1ea0d70064835548f903a522615e9487a7c24ab27bec85322d1119e7be8466a7c31a6c9f054818c564ca286ed0dd04a54f662928851103546de21891b6a7571a642ef538787422b929bcd28d11c94d0e1fa88e4a553454493f52318452400619b826104211486290801c9c0b01dc8004de38ec21d8c04b8eea99cf1b4452d4aa5996a0f9418782c893e7081430e46a9995e2af227aca0d140a287c4f98397268513c617683e289c71d843b18044859f0e9c540421f8ce206149cf40d98b6e00740c2867081af1f7c009c0d70fd6) (ReplayFast.packedGroup 6 0x2dfc3a4841b16c220c406b8c13164a1f244178ac31516293436a86d704ca2e6455c8bb898270d141fe8c131be2451c5d183df0a3e0f2c0c282c30ed64f6400e4df196fe23246f84c138d8a4d442d88b850be625248a38ba30a3e0f2a4a4c431086641aa2f9c8510b0e13444a4441b8b22251c96d86f10dda41ac429941287971df40c38a1e80bf17cc3f5901900be3f6c1e586a32222106c950933e8797035c3f585f300be40645b68fd91192304c45e8b1f00c61fac2f98c132032017c7ec88bd163e2db406b8fdb0d8a0f2c41b8eb3083e4d6c82dd27f255d304e2f987eb2032017c7ec8b6d1192035c7ed8c1311fe107c8a382fd163d304e7ed92b30b561b149a786212182179493f80ff065a2e146bd8be9857636c25c2c76b0a4e52722f9c05f1a8217ca4a9d27f0b56527c083938c8be717cc3f5901900be3f6c06b8fd912a62dd44648b85117a018c5904b8596ea232447f841f228e4f8a4a9d01900be035c7ed895311224e6c46a88c914a22b1c57e8b85162650641ce909b250e0d7c1ad853f033a0bda5c2cb87270e304a4a9c7c90fd6406402f8fdb0be6035c7ec895315fa2bcc5c288bd15d6018e47d88ff106e107c0314b859536298c5128e51105e37cc6778b8505a2527c03c49538f921fac80c805f1fb617cc06b8fd9221e22f47ed905b11f623fc41b841f17d2018c8b282650e9248dc4a9916680c73f6c951904300c64d6c6f088a3069a4304957881b0a4e3cf25f4cb09163a08d41ce92a32086018c1988be90881443e3a487c912a648dc13288ff083e451ca0688ff221e50cc8b3c831105e33bc7288b84a21f107c8a3905f85fa2c727ecc0d7275517ce3f5901900be3f6c2f98af70d8a3e949ae862116ba1b5c36a8b75119229145418abb0b56035c8878b21117a2ae45c38f2315be01e41d082d1105e2af47ec905f11f9443e06b86c51f4a4d743108fdb0b560f2c951883710de21cc42888531d6602c420f8d25030a185c90585de9fb7147c2c684b50d42153a2f9c7eb2032017c3628fa501ae17cc9cd88c9079621444298e87086606148a3935b294d17ce06b87eb2032017c3628fa50f9217cc57e8af30da22bbc31086d70daa2a6c5318a250b5620bc6f98b991c6230ec7ed8aeb15722ee479182d100f13f6e3a483cb106e396c47e87a319cf53641bdc37b113117ce06b87490fd6406402f86c51f4a1f2467392c90e9248dc4a988fd0be622f48b2905b16022c744188f030dae3f6a2f9c8fd106e09943a4923712a61b145c38d390ce649fc168910f0be602ac05387231565443e5c386c526be2b9431083a129b917ce65c882f11ca17cc56d83a1221d17ce36b8b991cc217cc5dc510f963a0fcc5dc8b99038e5082673c94b07974a8c3628ce700c64abc19682bd20424dea031d2a324fe018c9ad832d079534e66a1890b298211049a6937c99cf1b14845834500c6242c69c92af21824084673935880c7459c93f405fa0321fac031805f16ce3bc45ba88c9166629145418abb221e2d74a0293799ca223ec47f902f105e20c41818b84a21f251c2c888c9221e1bc437688fb016220dca09405f9de2017a99fc8bd163d486e00c9096a2cf0af440f866107c9416628f858d0a9d287682192a5267d106e20d88ee80bf018c3f5901900be290455b8a7f16622db44648a1d16b64d2c72888e511f633bc38d82e1108a14ec5c24a1d919216446a888fb11fe20dca4b86eb16821654a6d879d0be9017e03190190f92017c5128a6315362bf44648a1d15e639444178df319de20c45c24a1d91922bb43a485911aa223ec41b949711fe1baca6d8aee80bf018c50e9433143a018c3e4805f14de2ce45188b2f119220bc728883104ca33bc5c249f995723f6202fca1d20321f2402f888f2736232411980131f360e5c5478a511122223c3fe89f91826147c2c6854f0ce6171c2508dd5243527e65478a5116265064943909b094227e2609d147083e2e5a5d5c72113be15fa02fca1d0e92018c80c87c911f620dc4218845002648dc47f94db00be416403a80770a5e147c2c693330a9e228c339865f18262d8c38e871b189a2eaa609c8ff083e1d2491b89531062304c472937907d20f8458e83f31fb1416647f841f0f9241645a486fd0e023a1c8b391652546532e1618eae80bf1f243f58063143a23fc20f801311f620dc80c805f00ea01dc297851f0b1a4ccc2a788a111461db43b586730ce20954a658a5329325032a65c74912a648dc47d884311fe536c60988e526f20fa45848a5b1d7b03341ba405f8f921fac0318a1d0e92254c91b88fb108a210c47f94db083e40643fe905916c62d242d8916716264594a0c909b0a7e12849ad805f255a06fc75e5167883e451ca06505991fe107c3a4923712a620bc4188c1326f22c248a38b1d1fb21a4c82c4a1d872e40642c88d510e92018c3e48953246e0994a6586eb0de21bb450e94e111f633bc47f94d3106e2ce44178831128e4f540c78bb922cd53869cd88c91d0e251c95194df90a60c9c218912508dd534e3a4923711f633bc47f8837083e536c9698947064e44942378b4918264acc5824a1d814a02a45638aa715560a2c4648595143a23eaa65d0190e924b6e2c88d5129a5451e845834520870f841ef817f27ed018e7788062846723548a3406380c640643e4823315762a0c5228af71666))))) (q (q (q (ReplayFast.packedGroup 6 0x17c5c1823f0fd62dbc5bb874917021f2457f81971e762ca41a188bd07b616ac6c88fa515ce0e8400985bf218211049b881071fb6352495980791e7a0cb45f443db96ca2ca479d8b3b0d1233c4a3441978fd6017c57f8b83047e1b145b78b770e922e0452a8acb0f920f6c5b281970b7a198c58a9371046a0e747ed882f10624a8c06b878125b628145a590811e26272a502c6fd0e025092331cb6f16ee1d243e4834507fa3c64a4c80132982430438985710af23d1496d8c071425065e1db823f0d8a1fac02f8b6f16ee1d245c087c916761a2400988250e3a2df40cb8b15073a40020cbc34507fa3c640cb8663030e35248ed8a12832f0d141fe8f1906a21b1465a841f08620e5c13392e507121bf40de819716950f6e02f87eb170608fc1a1c6ed0de216449728327270e3d1211fcef10fd6017c5b78b83047e3cec59483430b560f6c0098d39162a37bc7a28673248e281489c866a9a731fac02f8b6f16ee1f241ed8013068608fc5c19223104a2df469c840f248d488e1d185ab0e9249fc412840f11d62df46a492bc87b7017c1ed8343047e2ca45c18f3b0fd622f46c893711fb64acc69c4fa58c76488a6c8c7eb00be22f457f85ab17062dbc5bb874917021f2493f832d081e004c4128b8716fa2b9c6a483a10b7e2fa450945bf95fe2dbc07f85e50c420cec6988b4a87b73e941a1c05f047e2ca45c18f3b0fd62cec1a18b650d1236421a1c3db00be08fc5948b831e761fac324894716762dbc5bb87491526295456587c9292a16440fd873b15ce189c5a5902b113220bc41883410686500c6d084a101d212264f28d6086871d2444c8341068620bc3498d6113ae16fc5db8825091136c66f78b1487b719cc02f823f16522e0c79d87eb07b63646a3487f919e32d9459d87c915722dbc5bb8749105e295456583f11ac2273c5498aff1b224dac25089e504c20d048688cdf2326158c2ca84c693cb40349858bb687b71fe49f0832d128e017c11f8b2917063cec3f58b6f16ee1d243e4859107b607ec39b8053002613fc25f87a3106e4e8a1edc7430c4e40ac6be423f80be2e0c3f5823f1e8a2f7c4f2890b25463f64509423f80be2e0c3f58cf1167649fc3508f4507fe0af44f187b3265e36c4509823f07b60f92678c05f19e22c541db8b830fd62e045bb930f07fe4f845b29001073a504a987c05f19e20edc5c187eb16ee2e049878b65278a40065b787c9104a1d244178b151526295456588310ff22bfc9a382350942458480088e11d1d33c602f8b830fd62dbc1a283fd19e25244a4ccb770e921f2493f8013104a2df496d82bd1b620f92678c3fd00be2e0c3f5949100be2cec1fe8b830fd62e049878b651c0a33c41cb94138ff22bfa678c7f90fd6017c3e48b7716de2bfc4188673104a2df44178351152629545658cf111ca023c2508dd51bf933c61db8a551596470c4f18673031e067403c85c90a8e3f642c98cf0a61f2e0ca098f448b7f12842df889906860d045db52b58572091495a4db18cc2061c9878a1299e333c45094d398b5619a428f8d431216035c69c8873102e1104a6086bd1b62284aa48cf4513cb2f7c4858a13058a2792a12d1db25ca284c16187b2a8274f84a0982bd13c6214442987b325ca284c0c2942186960f92a09c2bd13c640843d98a12a04b07848125397861e0f829c3c85327454496193885322494df620a88f0a6b700742ad4f8390a63e0a9acd2a3086211ba80ed01d11314cfe00f810aa64b1e0429f8834a5b716ac6a452d7a546410a1aac3550b954b2619783a3128e4acc2354d518b1e3542957ce5b05fe23f21e5c3cb0ce1017e3fc805ea5431014125834506dd491e2d5927f294e19a428f86bd0881476e3b693d923b6006a916c0230ed64b5a8edc853272d459e4a38c729a931dac2938d49093544e60668440940b350c485832b00e601dc06b8189140a4d340ec81cf221e21bc23883ad23b61102506cb1d1bde2c22502ca0d012a27bc502833503121d2444c85930cd5443e11f82bb05dd40661d681fb08e53af61a48ebc9fb3147c3be4e6394ba1a2452d4d5d869a526489c801893c71dac29393d91efa03622f9d24700f109961a2922d00f1018e202832b057a092c177405f9de2017c3f58b6b16fe3d7c02f8b7f119209944f185f300c62c9473188bc80c71fac02f826513c617cc5bf88c901ae3f640314c13a2a2529a5c2cf5d143e25263b58d5c8be73f6c06b86c51f4a22f49a88b250be64a8c4a48de11709278e02f826516222dfc3f58b6b16e62b0c5458a4d166e304c80c8b610d1220bc41889e2970b16c45c28a1f0b62061c1a6949919360f9c38082c300313d763b68f5c93c723247818cef11f601945dc884513c62e642bf8c4d0e3d406613287eb00be304c5bf88c91cc723fc73184251649398e2c88d51254623ec47f8837083e4e8ca4b8e6320860c9ca4294909827035c3628c13117a4d4459285b1170a17cc4a48d1b143e37c63be8de11b37147c9514d1b869a5262609c6c516222dfc46485911aa2251ca4b942510a2214c609906b164a07d41f794951a3619cc9924c1392924d6a20dc0651772278c20d49f9908613143d1441b973215fc6cd426580be2dfc3f580d716d62dcc3a48afb0836304c5928265119233bc4188b61105e23245618a8b149a27e447f426580be2dcc3f58b6b15f6) (ReplayFast.packedGroup 6 0x39c47af805f1262217448c889b064e2a2484b8e0f19652a560098b7f16d6017c21c843720d624c48d9889b27b23d7a2a7c91d109e3d7a273c7c9123a20dc3d282670ff22bea244c8b11d71004e02f84e71cda24c4678801316ce2da47788a9481c723647e8401380be139c73680e30dde3bc4009843509121fe491a448992621f245b889530ff22be2009c05f1262004c67884e71cda3d5424487f9126233c43e4882516ea2c9c5a4887f15f9122659a8b4522b22c8a071cef100be122421a80130f9224c467884e71cda153c94f87f9246a1b14a19882514a22a3c5ba8b3916c62bf42ca8dc310524c8c62385f509860e5c6ea811f1a620cf4071523592621f244128b7512a62bf22a7c7c9126239b45b88abf14922cd45a28b7b16be480441785950b921fe46238af91062254c362871d246a1c6a244cef10026017c4988cf109ce39b47aa8489253e20945939159167112267aa8abf150e292459a8b4516f62d7c900945f164620bc2ca84a11572464c41883410911004e02f893119e2139c7368d770a9e004c5b38a9596da2d0455b8a4112621f2454a8b1f086a1fe457a92890d8a4c8c1cb826725514a2648e883729912a563e488cb0ff22bd443fc39704ce0cec54a44f9904a3a1a009c05f10fe10d43fc854f126235dc2d584e71cda1f24009882516ea2bf44a987030e0a3a1c741889f0cbe13e24a9c94b123921fe273805f126235dc7aa87f90a9e16f46788e6d0f92004c43f8b75164e2d2457e882912a62e1c99c8ae492a72bf45638a5126922c4ca0c839d066a4a24413889912f2167c252487f904a153e02f89310a9e1bbca67454f89ce017c4988d7716f633c45a28b7116d216f473688f30f92004c3fc9347086a4dac1fe9483174639a4237887310fe0cb448e92f112a619942a7536b96e22be44188a49157e2c3c9bb839d046a3c4c8b0882f1772019450089cd094a11ec23b8c4710921e8a9a3caf9126235dc5bd8b691eaa2c8c9878b0f170e2b8499cc3a1067634c2954c7a70be228ec2fb833d067e047c6aa5247803600744fa440b97ee2f3c2058bda99e31bfc678465f8cbe4aa21bfc7a706fe2262900d47d16f533c62d888b119e252dc8d98c1710ba48026c5d415003a362a8ecc1f90e81425e2d591b1271a11022adc3ad08e1127e00d849e89cf139c2ad87f9248d156e02f884f126221ec8ed855b1a8216ac06b84e723b2243c5d287f909f2425c74344f9a38e13e42ef509780324944548909713ea4c3e1f78fbca61716ac33593b10bcd476602f89312616213c43d91db1a8219cc352927f27aa1fe42c391d90cba4e049288e871bde2a428ecc87b123a107c21b933923b1156e3fc855aa61701d403b8cb29dab4c2c987490f8ed6149c76a455b89ce017c9238ef1109e24c443d91db0ab648b448791b31232107c21b91d8921f24c4659922d109e21ec8ed8cf11136227444f881d24960b1ca1b891d238e0c9c04b86c50dde15f48d880db0222243c59c924f9b862d22487c2cd1f1a243ca188dc32875243e38d8a0c8ab7213c498887b23b6444c92785870ab6246420f8437003a47622adc07700e61b0c44d889d121e383c29392511522156c00c93eea48f017c42784351a1e491c44d889f103651e428f840120854c3e5e78bf6a617213c44d881d05ce2f6a927c84f0dde24bc2c88917110e226c783524780be213c81082bd176a207440f8525194e107c21d843d23b3006427a4ca79136329c60b44e78ff2139a6a8c073293d139e06b84e70b56017c4278fdb27562e1c4a98073126221ec9598d51065a444c67881fd0b0e13e4239846f0bca0e3420f843701fe425c928833b23b1254e4a98078a0b3227c1b84ebd886e52926a8c435228d33c637f8db889cf017c427893110f6476c3fc84e6996751e4927807890f710e4382891c89cf017c6788d5101ae491c82c92b309ce3af4029930b00e648b442782551966207492582c710f6025c44f9438996724c444d88a306de24648d993690afa32ca75ec073074a04040fb934689cf035c92390592566017c98589311aa233c442793d500f215f443f858709ce40849878ebd196629e62db8a789d7b01e4959884f1136227c40e8e0f05ca3af408593d2996724c495c8919122e3dc420f84370d8a32cc00c855b1cc61c6a987c3a508e611ac0f281f1086e3a1c00e80191cc61c8c2ad530b886a343c8a3889b113a147c4875249912e34c243dc05f182e246475c8f4d10f6492275ec5b91d7a0064382866aa48f354402f8cf1109e381449892f1261606d40d78c73248e207440d865d123a4c3c9255347926231cc1bb846d04aa4c3e21c91daa6173814a3c924f0d854bc621a891d0cbe2e8a678c92319e14b6e21e9345003a006452e52bd824a0112927c89b0a3e493a924c64709fd491e451876d04aa48426a8c05f109e1bbc6a89496a2730af489c8bb51425488e0728bac99cf1b5c17f895b13aa339a89cc2bd0f654006186821b04fd3d167628b189d7f061c04c4d9191aa3f426a4c63b0bbd34e628b851b09b933c692488e69987092c03c4a058c5e021450284ab270928160428fa5261a457a4f5c27125e11a5e03289eb0d2d272e50b82968cc70e4c66145bf858a08920d6c1ab035a0dc21edc89f1d7e4e121a1c69b0b161cea02fcef10ff2017a11fc0bd01e1065e1cc8ae680bf)) (q (ReplayFast.packedGroup 6 0x497261fc8b3187d313e1ce8c4ea1df24fc8774d33926634ca9a6c93d26f93b564988ed4a63f1d8c9f752c58dea4c7a91ec3472589174604f923c8a6714cc2e8518f915e463a973c8f32735245648a92e6a4730d1491c51bd891a46f270ec3ad1c3949a629f84a6986320f4136938a984f1b449a94ba78172510a271ce6d11310b3e5848ad10236309a068cef101a105565d38b2a81a305542d888ad059e529431686170c2613442669269186203446a284e30f1530c63af88a70f1a034c10b8d7a8fa73adc127829c82ab52943e983a702aa25146184d998b42366275bc2491a050556a5282cf0fa60e9c20e8c4502aa226ca648eb6947f51ac6f747d3859e52949a68fbb0fa62c9c5a48b1315ca0e4408d94f513662e0a3e9d4a51f760b3451f87d316562c645828ad707de392a9e3c63f248128fe7dd875f1b121e2c31f859122aa539c96747d3859a1f4c590938314762c8a3e9c945294a3eec9e38a3f059a538c5868adf084a1f4aa71d4a51f764f1c4a28a3f29c6165416694f714762c3aa7bc595294a3eec21287d314762b82a71cb03292a44fc56a4a3f96762c54573863f0b2228fc6a953c78c7e397a9a6d34d294a53d45c1940d29c64f1aa7ac94311523f2c8d99288a26f191489b54e1a9ca2cea9a6c2cf294a4d3479d94f329c22c845ae8b4319562ddaa79c75f0f16538ca7388bd15a62c5ca78d455270653be6a78b00a9cf250c920832f09de222aa72cedb165d538e3228d66a9c35294166934d29c24e0c5948bb116455386a5282cf269a22f4691c94318fe0cbc1d7889b113a53ac3348d2329bb35143c5534d928622a47e58ed5118246cc21c83b1003a4574969801b0032477c7318d5314b90ece32183b2853b0a8414e832504fd0ece1d988c6a18b1d7c7f85011a7ce10244104fbb928a190c7dd42cf859e372e4a090c4986318fc463441d925a372a167c2cf115252944948bff1f9646cc72f862d269a4a22167c2cf294a250c0aa841d071a0ebc1d894c118622d8c5ad8b1d16122a345794c31a0225374a71868929c910761678155186210745ad8b2f163a2d745b28b09167e1d242ca8d90883b0b3c6188155083a2c845ba8b3316ce51ac5868b43066a3cec621c595232530c6a528c30883b52944a188c7059e0554621889d0cd619a4166841d2862191473494ef29c22ce220ec943118e539c322832f1cd2348c2398471034e076420e80a305da0a62621d4a5188553be79d8689167653741978471083e32c20aac943294a31141d3889d118e19ac33494f129de0552a78c10b20b253be959851f0b1a145c440888b061621b2085c0cd034a042a0aad05902aa4ec40ec846c859f250c16754ed93662bfaa6dc331112e2f841b842cf8ce60b3c1d383af076239eca7242cfa94a0b3c19794ea859f529446088ad0ce6539ca5288c1113e2274a6d94c90d86151c2a586711102222c185886d013a4ec40c4801f059d536ea5294db065e0ebca75d4eb036a06bc23954eb8d8653a62a5888aa9b739eca5294db0ce6539c1d894e4a9c7538c5a454e7918e1914a72d4dd117a4e0c5808d4f15a5538e16694e196da2e0c3a4939b1f65537645e8b16a9b752947028c45074e226c44e88ad118e3f1c322805329921b0c9ec922d0b1a534e26e8500a99310440d99058a98322f45904313862609fa7f4cb3b1fd22d2a9f2d3e516dd52de2d586990c6a177aa56d40f1501491e00c9246a94b1fd4009549f8426011a87fd0ff15dd4e869d08b1ea93316ac34c863501ae177aa4bc021025552562128b16a9230cec58f547d969620e45a25479a3fa2c52a2fd36516dd50ee17482ed08dd50e61c78b10a4d319a49348670a86f046c1ca8386a8270e941b8522381da488aa01c437087241aa9f7c2470f254eae2b9852aa71b2d145e38ae0a70f2c2c3a48b0ca70b08143355381926647d2935c1790cd939ae2bb926a81a3034473586710a8e19aa9bbce050cd54dae1728bb4a13b1d4c3aa894d1aaa42742fa534d862e10e49a4d2510162007400d92d30032233c52e89f5067616547d5534790ca376a99cc1d303ba0592978c3a304820dda95ac11f0cc54aa61d18446a51310dc21c8e86a46b0ca423452258a3e4d3284bcb27167245645a44f5f916248926bbc9231aed3b5642e843712393ae621e80951a3716e468d4e0f903a0af482d4d898ebe4f62009c7eb002535b68e382c699e311c4236832d083932ce3358741194f073c0d1941497cf151c3384b85962e50747c24a89a3ae0e5c577454f966650746b644e795220fbc928440b919e52b21e5cd43088207649d8401380be139c205801300be139c1e58e7126da0b0c42e843b1efa329c40f43cb8026017c2738b7f16d60f2c60b889d1a36153c4378b851ebd0f2e02f801309ce10ec21e906b16fe2dac7af93d911420f2a4f1c40525690f2e29289e30795139e009805f1512248c6788b471aee2cdc2ca8b2516e62dac3a48d8909ce39c45f3833b1daa32ca273c92309cd3626009805f1512248c6788b471aee2cdc2ca8b2516e62dac3a4833b1b1239c448a8cb3061e207c32e88e69b13017c4918cf11aee2a545b98749168e2cdc2ca8b25067632ce6c48b78952b248c4278ed5122d2a260098b2516e62dac3a4805f16fe233c4988cf1168e2a2419d8fb3166d2a26009805f16d62dfc4988a950a9e) (ReplayFast.packedGroup 6 0x16545098ef12a461a2452d82cf0da22c546a785bb15cd0b3e3a485950b760b3ca8088c917dd0b3e1678b1494b71a245858d530b762b72509c8b709e64914a908e9b07fa0e9c12482510fd2393c4a1841d11364fbc5098aa52a32061c69e878b110212c404c886c94271fa4463825104923624a85815f09de220441b95291426356c52d85f326b5284e50985f3284954a652985f31d0d549e29293bb0cdd548692288b709e61fa44a1952111524b6ca719509083a46cca8183b11d0e4d6c8ef95258d12354aa90d245116e13cca90952516662cbc59a8c27167554962ca952516ba2c245af8b63066628eaa92cfe12a4654945228a8315762c345bb8b711ab63a4c4fb5525aa463f843f49525162a309c58755258b2a0ccc90e87471131348e3f492451992348aa91c59526be36b4a8255218fd249143af8d892a1612747be878d29ce29c474c84ad25461ecca9195251c6643bca908a5caa4b4d6ca908a5aaa473a1c5299521886637c2a73c7e929cd5456454951482bf12c40af91469b4722a44948da2aa3f0cfc4a84f4f868a1db41628f7d103a214400d818507ca3f648454d5d823e370a2f9c1870b720d1404e951f1aba0db43d98f190be535760c385b901b63d3c6ae551f81ee048c06d551d9582095417687b28be7061c2dc8345255a346c33883cd0a3e17ca2dfc75f068a09242df551b84a21e32a8cd08b00f205fc5525229a452284a90bc3452116485c1b88251020201e2a8bc79301ae1e32a8ac601125246cca8192d2aa2719841f15511a2a20b22a5cc4c32971543e4ae8d61009a08c4146550d9152180449491b32a06477aa84c8a92a11542e3f48e38aa13180449491b31522540e38294f9887a246a96dc8a90c0224a48d992db21de1c147e554e183d21c72a5fc43d030a183c04d87051d72517629380d8a5b710ec96d542b926a0f5aa01c8fb244720dc7ae5159a4460d6a888c11f28550346a7080d09eb71fc463a4ed1919e23545c144f389e63b445c08b2526a20bf2768c4f3168e2cdc5b08b251da224345bf86890b2a171c24e8cab11363d6a768cb73121a0cec5b58749166e1654a7c8b7e995724c465591b31ce2500c8884cab9262246c8d99402947f1e3493694be89e713cc8ac888d0e8e224c44a9245147e2d745998b43280a2dd48c98e331da22d9a51fc4f3147e4564922874701a21d243a88cf919562db45bd83a72a1132ae2799159147e33e43a48cab16322c74594945d163d32ae2799159147e542c67c87491126223465580d10d8a0e9c727950305fa2d92a81c6892a060fa45f0905899572d045b78cab16b5542e67c8749074e1d1c0689389166254266c487e90f161c4c25b81e12566019a9e6d3e316ed456651f80d122b24f32a2ec943074e1fa472788c71136356c41b945d2a0f13bc3c553cd96324e0c36285bb279951763f4945ca2b31fd48ac80d119f21c4c2bc856b28bb250c4405159a8ba250c67c9245074e03440f081d508da0fa48ac8b49286251a28acc59522b22e0c46a8d7caa0b16ec5725159919e4562a81c68928d1517667c92451672233c59d80d10d8a525447f4cf9874e1fd420e4a3f81a22c0467c87030e0a538c5484a0b91323734a6d44f389e6282c51f945ca9ff251c1938853110528fe377805f0de21bb48358947147d5176505945ca0eb0ebc83a54f38c7e1fbc302c605117d282e2798a0b29c31bb42dd87f5288318fc2c892411d2b014c90f46058c0a231a683c9410fea28fe2c88d06941713cca20924514162c8451f8b7494170d443a487511416491474a8b1f16461fa4a794e9594160d4467cc7f5117a33264a183af065e33e438981e11991282e3a488a90e061c144968e950e0a1c0c36294e300320074969801b29c236fc5054e95a7123a5487754e1925222a400c801d00363ed44fa5441a88213ca74ac4371d295106778944116322c5ca2a8d530b762b4aa20c5bb1de21b14a7f94e12a0651045a45503aa0636fc56d5503866a419c5c188d51f6554066d68ae6a9c3538459554ff8d8a1c0c38294e325a6477c6df90eea9f73bc474354e3915210dca7150ef8032007487754e39252444642e8918a1df006c52e4e5f8fea191472f44f381a252945b994e322221d243a88b6b128e2c9432490ef16fe0fbc19a8b3722c62b8c07590a906ba0d8457d838d044e0cbc3ca82a109e6222a888d4e322220344a7d8b7ea9fb0ca41268e1ca9f7034459b8b25066a2d1c2ca94f9919e22624b7c6410b2225baa7bc92f109e53d62c88880a9c70344a2ecb3728ba2c92a64c0ed0d161722a37c0ed0b9151765b090671de22dfa84ec893213937563e68dd493ef21044fb50b980a242e2a05c71701051eb645987aca7e31fac921526d8fd649b295bc597256d07ce19c81f29ec322c47b0533d870a047c08e933ca0133e74804441b9f3a106a869c8d321a521fe3e7887e9abb061c6ae50b98c7642e26a6c0411a9930b60548c2ca4e710c4a054aa5868a2a923d6cff70f59452e4a3914aa24b22c49394df38f9637ca398c73122494fbe218945ca65f01dc99753ed80ee4fc29cdc5dd28dd4e060f093eca6471d449914c8591a6321295bc8cd256d4996011926483e7166c0f943db914a0f6a502c5a914094df637d9380a4631d549184f47866a3d1a67ac8cf19e92e7e4598b9ea45f1d74917525d8b56))) (q (q (ReplayFast.packedGroup 6 0xca4234829105dd46ce49885d4a0eb22bc381870501593d06195888489f313e49234e5383e2394a66ed41906bd300e3ae88a70fae300c1a68cdc9e7b09d42474eb9868a103420282e507c92ffe42a8bfe825f16ac010834d030e3ae40978bdf0bb6036a66eccdd2a953a2638187050039336e00c801d008531263818cda8bab10dc2ea4c218fde3122057c7dd015d218e43191fa8c073a24540460190c6208a087cd57115600c408789292a05043e0188d5711561f744948601236602be42a92808063355c05780310ece1da43b2810f030a0784aa1410f9aae1f740188769114202bc4558cc912862fcc62288c1117e308479e86fd0c06043a79ec7131e8209e49424c218ed21d9c9658f3d008e3082664c4571aad00c60578d5711561f744a19075006222944608f1908aa3b749514031815e41d43788d570fba1c0466481e1030a026c455920f109a183c018520f9aae41d404d80af0de21c040c281e10fba3324a9d88ab241e550e04d8095069a494aa9dc7dd1156008c13c9511899e1f0a69dcd3b003541d66ab87dd128622ac057942b2a7a41d426a8712a0eb50acaa7801b20e950ae2ba85790f79499628d866ea4a754441f350758de2521400c954a860f0c2c18387be9d7f0c3418887be97cf2c2c5a0913f15b91ece5a58b15227e2b9a28bcfbb128a18fc282907500a502be6ab80af08af250487640af9aae50ac05788a10ed21d94929818717be03643388e05013e145c3d940d9830e2f9c5ef40af9aae1f7445584571a76036404e80ae9c331ee444244d7909a3d7222bcd570fba22ac93280d910ae54ec3de867109ae3afa06cc0d91aae22ac3ee843308ad1ece36182c9036a1eca5f3cbe71c3149962db85b92a95115ea9e80a318021efa06ccd5711561f74a158d1b08ae16c4aa18cd71806036222bd42b1a36355c3ee88ab24a6115c04e809f015f215c05752538ece1da43ae80e7276e294a22bd42b1a36355c3ee88ab128603641a58d3b003606141f088c10762115c92940d9928650ac68d8d570fba22ac932954b0b6e552470280d9003a553e1938859110555362a58884aa97011c02487c2aa9319a433581852a7a124c0244c8f9272323aaa3ce4b15b501ae49c806a98070d2c6015545803a006c9f755438ece1da49f75541813e02742db85210cd14bb61998b0aa4cb346ca909037003a006c0248bf5a5da34da5e7c4cf24c9057e353929b179e0af40af4a8597ea229450e851f11de2a143364bf5914e2fd4477553f96622d045b7934f20a154f63e18e130f7954ee2b9856f0f7924ae454892b22e15106a2092d6876725043fb83b2aa7315bc27e544180ee1a6c9564d57804a4854068c02501a2009431f84870b761fd42c883a728821bb46e5844b1aad54de08583e49d2b251431f90751f763a526abc63f128a1fbc45f889f113641d41a192a31aae0f7aa9ac78d0f16092412884b72a3133ae1a68ceaaa6716243768889065a113c9f08740a2d3226c8b4553180f20c84441552f860e220a94fd29f1681482e44e920b0cd554b63af8f7ca9372f7c15f82b52936025aa95c31f26b154a63af83d89c970ccc725552387b24f82a90d45d030a346c3078094a8bb026c04e945caa3b09441ba5515886a246aa89c10b06e954361938882804b4aac012550b846a4072a84cb7515fa099c9bf410f869a061c00c80db1bc606c408754eb904a539e5248a87157e2eeaa12ca4114fe2adc5dd47278f4e2a7439353ef8092011430e539796260ccc5898ae525b70e446e24bf3875e2fca94ec43105860f8a94bc27f053d036604e809b030a025406c82c90a8e196a818c763241d378e9cb83e49b47239494b92009a47096414e4a5b95c2209456e4a1381d6050a4e9c065139a129a2a7c5b10c26185c2a784d1040a1fee33890310cd5124628184911c9917ce4b28bce8a9f16c4309861709260814338446785da119a167c62d0ff622fa0afd51307b1009645b84f3059e545416788b709e6057c5a08ef1169217cc582929d1d363d3c2a7951d004a2b045da45f3859e3bc45a4815f16824a741678b4b1de22d244648b4302be2d043a48b2b116e13cc199854f15de08d43e6838f2039153e7788943065e1fdc1d78cc929d62f7c48580250eda296c44e88c082bf0b3c45b84f3248a153c74d83fd074e092412887e91286393c9f7889b02be2a94a8c818713a600920afc25104923624a8592d302be17cc04a454f859e2d2c9228b49119250c45a188b709e61fa44a1854f28fa348c2dd88e507d223f420f8a1311460d2c1a6878b095a0092509c3df07c229c40c38e690f1a11bc1968de28a9f1fa43af8d892a16539c7be878d25a629c474c8433030a196a167c8b709e6284c16783451d360ff42a784351b462b041ef454f859e0e9c45b84f3068a0ff41b8894327de3a6c509854f17260f942dd810a97272e4c560454f874e0d141fe83711d3616ec3fa810b188a0f9444d889d14b62b02167cef1128622dc27982cf11524b6ca7191b32a12540c743935b0d12354c2dd950c859f284c77882cf0a9d296e7788943065e1fdc1d78cc929d64f64956866b00e60ffc0c28f7d08e6024c70b81fc8a9f2ccc5868b6716ee2dd4a35859511920ccc8c942cf916e13cc167804b16062bb41c783330b76153a167ca13116e13cc2ca82cf161224148ee8b5a859f) (ReplayFast.packedGroup 6 0x146c3384953886a2ccc9c4804b15da24c43e78952a36b0cec7d987570eb2295c55c870307e220ac74450f792ce1d5c87b4e8992ce35844a88e89023a44d28d8c0af235f22bc42a91c8a2331da45404f798afe3de2888c2e5059138062628e009aff2d743a88d7ea0eb0ccc7d94fdb830a10f448f889d24161a9c3354f798da6370c0de87209e7b010401e8db714e53a267308bb7023a45ba738c75d2601380636790509aff2cfc58e85951afd362e1cb8af6995b165490e8b1d195a2d7a6c1c8cf1aef0cec8c94d638e9235f269cd4dd0cd1329e0578ed48e0b1e3412680788e071b4c8da46ff84320962057c7050e0613d437f80d9015e355a5c3c7d70eba54f237fc7050e0613d400d8e8900324d6c37f92d301b21b145c3890d1d0e398c06c90ef003600640248043002616542e3849d1fda14025c3c4f50e061c1400d8e8900320124049876f121a3a1c42a90750eba3de2220c6890b2a39446d090511b86439438d871d0aaa1102501c59511321d5482891111b85153e4a88a028a43127453c44f581b213d46ab892d0ba913d68d9953a888306f409a8ac4879713a4442421f870609749ce41e78fce3cf206cc0d90dde24bca6740d981b2213c8e2832103ce49fc498827683cf087c0f391c5064203647ed884f0b562e943359225250241ac05883cb1f4a39a449892b318e6247490d841f086a4fac19d9250879716ac06c8ba5238a087c0f3884f244a006c19092811b06242c498891d083e3ab427a421f9daa079e8e2832101b2213c36286ff0e061c14498821f1ce23a2400c935b00364b4c4e289d903ce49fc13bc32d1105079e8e28321043e213c94080b11fb616ac0f38a911f4a477c1cc8dad1ee6225c2cf85a1098a17c45e38b9d083e108c8a3925083cf47141909281016224c40f3849d0972491c3a487cb0f0208d4756921a83cf0e4c94081e70161087e4988fdb109e16ac19384372a62222435291b1088213bc2f140d9a38a16ac190827701b23b5449883cb095612d410f92b3239a19a433886a524fe0cb4690815b194e358c23743cb84ee24c476a80d9238a0c846bb85ab1aa22e1c2a783cb0ce649fc350832d081e34842908f55241e362c41b88550872246c237846b1136227c0f281cf07461e2c33880531c02556c280857d26da4a44a3d872316ba2bcc43f8b1c8a43103c1a284352ab246bc23743cb84ee24c406c8b870a9e354476a91c5064216ac334866b1cd2148490783cb10aa34e495991189a73163469c888b0a020cbc0294521970e24c476a843507fa061467e92d9123a11bc290805310b621e4a694a0d85d2221206cc277238a0c846bb85ab01b212e476a8931043e3d548e686690ce219cc352927f065a3484a0a81b9216e21ec96c891b106e39b44588a0ca39b24c40948d451e13161c440421f92623b5425c8d770b5610d448e942d10b6087a06cc277238a0c846bb85ab239a0364498920f106e215442d930b0ce61a9493f86a1065a362c21c891b113622c43c581b91eaa0c847368a0da6da0b349cf88e5141a0fa44458f0908dd4e7e5288ac716da2d245ba87cb264e09b413588990b423554ab1530b8b565524335520f926216ac43d930b0d4a49fc350832d1a42362a0adc1831b1504beaad867081b3473413b91c5064224c421a80d9123a246c42d889f212a1a9493f832d07fe5564237920f08d6007466d81fd0092056c28140d99aee16ac09780d9030e19c42c39538a39b09dc76a454f916218842a7512f8c7644ba27cc8af1e610cae26f888486431f7c00942778e061c1413b91cd003109de38287031aee0c8425c939f064212d425582770e0a1c0c04b83472aae4e6c195927f048a4f4a195c7030e0a12d425580972aae202ca3984ef238d0c8613b87050e0647146a883211d12024c00d804919b6283cab380130a02163403c832b0e061c146bb84f8aacf2154aa7c7df091d0c8613b8d510e0a2e1c0fe954f24fe0c844988437081e11baaa7c2771aa21c145c381fd088224c4193843708e20da423742778e0a1c0c6bb827709724e7c8e6c85d238a46cc49883270026220a13bc7050e061b146bb85ab04ee3a249ad8e870036283c0248cdb104a491c3f585010afa1634295871b0ce619bc8e681a5088109de42e91c50b56559c93f865d064209dc0098931110509deaa78276a1e32a7c8788a9a84ef55440798277012d559e8e6844112620c9c21b91b0aacb0ca414d556396da33845ba478f8fe61e3aa5dc3932975079e2d585df088218ec06e91df1b5a3dcc87a85a1090217c426281e7173955860a984feaabf09fc14c555d849a0a62aadc56f09261fea742c3ad1d09062603a851b012a062284ac5ab1a924252097c6210c76007c0975559887a06148a84d039a062c82aabd08b241d555629e85370e35554e5bd874b16d95546267849a9c031d1c7008e6caa9f1d9c3b48096a39b16ac2ef91cd088152fea5f906aa44b242c91250958b564252aa5cd991131489633492250cd52ea63518ba8aa77004ca9d54478546511aa22d445078d440631b9100865709443ca42a18656092c1504d798afa35e2aa4d54903b24c2aaa4c9311aee16ac335891d10b6329c98584410bbe05e47c8815919e154ee42e89312a19483e1a5801b057e4d141ef4d03961a0fbc5ba4247848e340a0c1c1830ff547ee21c80ac8523)) (q (ReplayFast.packedGroup 6 0x31261108cf298034dac9164bff8eba25c25c9ceb704f11bbe12e848e837f40ac3818b4a825306fc85840d9885a4ad2057c0af02521bbc06c8bff1aad04a60948ceb015e1bbc43d801329ed243678388829213226ca47487b915e352a299c173288513d644d889d291d04a605786ef025233ac43d4129825213d405786ef20d633ac48485331e19242609484f520d633ac6c58b25067634345bf80d916f22cdc5a38595121228ec5b94129815e1bbc675812910f73124a52885b2a662472094cceb09ea02bc37781290b6222c4786853309e504a66008ceb09ea02bc0948b45141e10e40fa887b071a0e5c238832f15f121ee50780af16464df44578b7106761bbc43d8af904ce0e1c8b1937290f7283c057937d113a07d421c80d9166a1bbc1978c790ab62c3c5708d530ce61644659412999d613d448494a502524b4c5a1875110f620dc4868aef0f9e3602486c0af065e3a7a094cc01121213d46758129121917fe4b293e0825303640578c5b113a226c46e8f5502523de473380af1cd607d421c85ff071a0e5c238832f15ed17fe46e8f551cd610e40578f790676165437794a51f6639b45c98af70bfe546c9f08d388bff2a0c55d8a4511ba2c34681882b12c617fa5c9c32f1726156c5868d031c962b7a7bcd4a516421d4405786ef1f660b344128591163e32cca8d93e09cd702bc377801d00360622094d4a511ba3d5406c8b1701b22ccc9c480af0dde04a262dc8dd1eaa316c9be92510162399e19d87511f65242605788af0dde33ac4844c5ba6fa43ba600cceb09ea02bc3778d8b18b616c44588f0d180236e262dcceb1b1613d405786ef18b6283c21a94a09c070ff49b1911107bd316e6758c5b1c0633ac05786ef09ea362c21a891b1136243406c8c5b002643bc9698595016228ec4128333248e54d45484e03815e004c7194d1b905620b44b34c5b815e1bbc7014a0f803a006400d8a0e8bff0cd4071835d01ca17fa486c4f5015e1bbc675890d0b6222c47868db90a6630062798c010ae64fec62d86710c560812486cceb121a036468d8fc109ea33ac4868d1b015e004c6c58e871c67162442d88809b1702bc377843d030a540c905889d0d3619aa68dc0af0dde22bc62492891235343687380ae99d724cc0574cdb9136545a494c59507264a1c8598f9b1c021c0c5dd455b83e2156a3fdc27907af086c40e40af87ae22a406c8d57015e1fec484c855122d1fee49483d6831300643fd9015003206242954489830a1fea1ebc0af07ae24242448e6b1ccd329e3ae87d50f79122648483d7086a216c2444909815e0f5c4848ca70b6222c467584f2995b1e545d2c49d0b9d287e093918492130f5c0578ca70b6222c427991b90a6716c40ee81d9025e316a279c0192a890f5e06c853307ae24242798bc50a660f5c05780d9121213cc3b28ca71959254e8ac85c692130f5c2998909143e21944a98d0d174a22849a34ba58a4a219406c8ba51c0a4932655c17304060f1a50fc533194e02bc50f8ceb25a5287e06c80af194e14cc1eb8909143e1d7c6568d1b294a362c7198cab083e10e4928801b26b6336c19d906727d6457490d83a30fa538ce05792891529362e3af8b5d243a2dd268dd0ef19d710e454a4cad915e2ff442f91fa943f036448483d7194e287c655843926924a22655c533015e2a56498943e943f14cc65380af115e2ff442f876523f5127e10d827887af14cc65380af01b2127c1eb94bf10ca149460393bb277a19c4702817f030e01e46568a1e87af0f5c655906b28ba10f454a8fda995b1dac998449f886a14cc656889b268e32b448480af0a660364653884f2a423a1c44e889b103a0af4956849f26621b0a656c0af0a66213c48f4cab90ca32aa54ac1850c1e2a1404a881519d52a160af8a84921314cc0578a9487af227444f83d7139224249524cab8a4a301c9dd89c9057a207a4a9c89b1bb514ce06c80af0a66254c8d784f292a714cc65380af086a32ac498889d123a216c8e4906a8a6746c406c890d194e02bc4a994a50a662cac59f8b49168a2d0c58c833b20ce24c4582929f17262bbc3e793eb083e247441b947a8a6746c44a994a5121a3d5406c8ca70c92346c2ca8fc1212e14cc5b88b2306763ecc3a38cac9aff385c70e821304fd14ce2ca8d7f195238cc34489e91e7a368452b882b105a06745dc806513c227746c58751147638047bc83330a662e6494682a9107a20426c5c6890b2a2c8468191b51726362a84bcf551cda226484b833b1645425e44c882529213f067aa8b7b16ea1d4484b4d1b815e52947aa8ca701b22ce459a8b3327122c5c094c825166204a45c9887f15d92e4e19783bd1d6e09fa094c0d9067624c458194b507de21fc44c8aed1d5a239460e85930ce6089c33481290f29254e65380af086a254c498891b123a227442d91c925a5254e06c80af121a46c44a984351a36329c8e6920f002624c448d891d1136227442d8fc10f1610d4498891d106e246c44f80d925020ff45d183df02fe2e4c9b14fc181b23514338866902fe3f02940c6890b2a39b464f8e331b424f04700928113d2232c5b48b0f0e061f2c72d84a117a22e72940c899250223941a98b0ea503226441292eca41f10d465380af1262246c48e889d10b647249ad51cd886a329c05789311236247444e885b1d0e47260c2920b0ff6) (q (ReplayFast.packedGroup 6 0x3c1e15483c09ddf193c32990091a193b3e7b58b828c072cfc5a486791679032e54080cb0c05122e3b3848a9d534edc073448b891646023fdc765109a40dc3fd87be9cd71f744558c449ccf2cfc2ca8b2e9caf1b6c8284e19a05602bc0a548c5860e220a0a5c8c502962caa6f4cb4f16ae20945a94d959e4e2cf263ac249200d23160a58ea889c331d43ae87dd0f1613844624b879156329c42b8b8698eb22ac65387dd0eba2e4e63a87c310b22e4a462c8ab074e23126bfc6ed0b0a1cea6b5c6eb1ed9343646488e50a6a064c9464d0391a2234c5a948eb91d601e2680ca791bd22522660c943198119ee33d94e099d311dc26348759fde2d5c5b1867516711c4e37992c08c1324dc901429da2fe433a148d145066e20cc12cc7591131056e45587e51181048e0ef84dc81eb133c2568500819f01441d68fdb008e0cbc81d8e1d04e6024c0f8812301ea01cc17282ed049a0a44239933903ba10cc21c893d128e18ec317815d021a033c931815b0f7213947a0415b80421b0c0f0841f0a0221d414e8df926e2056c12c429d883e226c40e938126e209667aa90aa81eb0144023832f075a40ec70e8273024601e412c80f5293e12b471640f5875a03d4681412380ee163412c84b71c321402023c3ad00a2048c389829d0fce3f6c988860900f20cbc81d8e1d1986024c0f8815d01ee011c267949e9987163442b88848c130a743f38608853b0a7419149eb9146229424d470d924e10e4236429d88261c4c14e863b0c821fe47788d9523e2152c35d43238ff20c8a303cb3916922d5c33a8ce886470eb40288c5d075a0c8c06e8607051e1c4c3dd8491062a3a82303c123075a3bbc1bb845b1c390c8e14e862f0c76190432283ad00a20c8c25f84eb09ca3c1c1978e1704ba181c4988e810921181e3038b4716863a2c5a046078c0e2cdc5bf8b610d123682303c60716623a2c59946078b2a181c2e4953f0f9651aa303c5c92a7e337ca3543238e261c34191809f0c0d1c4e09183ad020207dc777470d8136181e3fc84cb865e12461d68d7e86470eb4028849101ee00643dd83230ff20a7c7098ea089231fe402883ad0e1a011e1d68051054201e41d68051065e163470b85010952011a14ec123075a01440b184911d0a03dc0f8860709961c34389829d13d60a7426581231d0a07c402883ad02c604143f38e711fb6007472649eb8ff2487c2818549054201e214ec7f902463a1402883ad02c603dc2488607099607c438687130092133c90f829d04961f4e2c680788e27186c2668d7a8c13092c1948e1c8997048c02883ad02c603dc3fc83ad00a20cbc2c3829f1c3a141410984cb008d181e02886070ff23dfa303c1231d0a07c402883ad02c603dc68e84dd0e1a531402883ad02463a140f8870d1a3a13740b180f70922181c304470d848227ac00d460980a20eb4091816301ee04143e08047187e1fe43e98e4c8c0f137401185b30f82450430c88b1115a1c4402f829d262a330a2c0c4cd0996137638680af0e2512461d6810103ee2fe2091c7f90245053e0a58e6b0b91052e2cb85951679048e091814b075a01440a7809d024e07c43e98d6b0922008c72b449182960eb40a781f117f2048c02881dd053a0db467e414f8246052c1d68051029e34342488ff709a204c400f827f18b912460a58d0d0c0e048c1d680510646387414f824109ba049426686090c1a4fba0a7c12302960eb4028810501ee04040a28491281e053c28184cd0261124601182411d6e340400d813109a239320a7d40f09524acc03c83291ccd048e0a583ad00a21f9c9888fdb02463fdc2698d0d0a0a140c08280f7281e15b42568491187a04c2091c7e7075a0144988814b024607740f8809517f2133c08085050a061524959923500f1052e1d680511d9e1f9c988814b013a053c9598f7b1f81052e02883ad1d9e1f9c7ed814b0c5e18ec7fb85810fce3f6c7fb84d31ef204c401084bd0b0e14022c0cecf0fce01447bd85809fb709d4191829e9f83048c04a84cf0b1a14020a7c14b1d9e1f9c30383ad00a24c440a783771b163fdc09181dd012a4b2c23484cf051e1f0a2c0c4d30b0214027bdc14b1d9e1f9c1d68051262212a40228d03065e4b7c7bd4f799a5212dc6fd4f0d926231ca783c7f30fa53b3e0a783ad00a20cbc3fc8e171c3a084c73392b3075a01443fc858d04820cbc442829f062a09fa735cfef0cea2d5a733d2971b17027c04d8323053e028c2344d0d875a01445fc85050a0607dc2a487bba5664bfc03c44dd84fe027c04d84dc8c0f0eb40288c5d075a227c1b9824120b24aa444d889d00a20a3c6c58bf90c0e09d43db87bb262a343468180930b023dec2804607875a227c1b982410c0e026c13f4d8b875a227c1b9828f04824164954805103f607c4222845f1d9e362c0b1862f1cce39ac04f8315116a02bc386891c9cd7024c2c0888a9ccf0eb444f8373051e416422f87b71105362e028814f1b1609d43dd80930b0214126c5c27f062a220a26ec4dd1a7300840984607875a014489b815d17f2181c32088b504fe02bc04f870d1da934361d68051008a527c777845b053d340e09181f11ddd33ce1cf833922a533ae11390110e8e1e02659c56d0af21d0a633c7ef24e9316e2cb8b58934f104c6334027875e009c6ab44c184de268c4d3894d011a167c36784c10be9) (ReplayFast.packedGroup 6 0x10c4e2803901260a5c20f88f5065e145477880b100be3a1c421829b053e3c0c730822714ba0d6c1fa8d610a5e20bc821924711462e2214bc837003a006c00c8297119247ea14bcbc725a616c41c28113070628cc00e801b003227644e2803911fe32e436287ad09e602c444d89a52516383c52e415d866628cc00e801b0032276401c88d51d8a26cc21282fd1ad23b6c7c288371dfe32e436292d317321eb44c689ab0162070c78e826b07921e4416a82ae80e32a441998019003600740218ff70126477c03883ad07d20d6c1ae822701ba0a5c22d815c80e3006c00e801900e2294c5488019003600740508ef113cd01c68ef8f5126b6132c9728a910036007400c804913b200e47fb88c900e2107c47e8cb111fe32e441b92d30d8a1b5c30d87ad06660e0c7df862501621e7c5278a5c80e3132c97288c91ea24d6c548801d003600644ec80390666230c1a789ef09ce333476284251db60d7405c8070869f0d3c8ef83ad003a006c00c804301260f7c5e982c906520b9414b4ccd803a006c00c89ef09ce1e425e9c7fd0036007400c834f23be0eb454880a113ce132c9728f5118d2010c1ef9043057a14bc28f8bd30ebe039c02f8d2297a70af4464935b003a006c00c8ccd0b56416c45386c51bb22f4a666c3331192230c78189d9138a00e473188e507ea206c02e883719990d3e00c801b003a2a4405089e71ea24d6c26592e513b2271401c88a3114a0cc444f834f29f6232478191cd118610ac8dc84f325a61b446ad8441106e27dc52e8e0f141d47ee7788a52a39b227c452801d0036006465888ff25a61b149f751b99192477c9ad801b003a006402480391fee1b1426e88fb11fe32441818e632391057e0af88ee81433d449ad84cb25ca007400d80190072192446986cb190a1c4447d841f06060ccc46182fd13de46e48ef83ad239a294c20180a0a39b1b2c46986791e0647268178ac50e3946e600d801d003201247fb90131c42297496986210c35132e26580b11e1b0cbc49883598fc20d6271ec01d00360064199833b1522321c4f744cb9e1a38f426588a5015e38947a8935b18d241ac00e801b0032477c0fe8e2100ea06ac2e992a914ba404c5484f0d9fee02bc7128f5126b6006c00e8019009246e48ef8e2125a622c46198a5d20262a448d68e87146e0fa478651b99fee02bc7128f5126b6007400d801900863a141d6815d0c5e18ec06e92d314ba19d46d04e3d9ea2079471e91df09971fe42654e3d815e38949ad801b003a00640248ff71c424b4c458926f18661b1471e8a5c89971e5c26551b58b221fe42824f89865e1fe47524f51865e251c66245158fc2145214fc01d003600640218093053e0a6c1c683a3075a089c54891df06663712634cc6925564b4a634cc6911521fd46228a91015e389400d801d0032012402191b1238a16ec9ad8a5d23be19d46a94c698fea024c00e801b0032010c6348f511522311445692d3074e250c46392e51cd601248d885bb0c724d6c8ef8d5702963e246d64c698fee31a27a8cf51236a00c4712801b003a006452e8049008646c42dd935b0e22477c33a8d5325a618b46bd51b5a436006c00e80190092010c7d888ab01621fd431c850318ce12746ac89f49f6318e46604f51a4364b944a1801b003a00644f78425237246d47a88fb125a644fc8ef51b5803a006400d89ef084a0e3c19991b4a3734b9400e8019003627bc212921b071e0ccc8dc91b5915646d28dcc01b003a006452e89ef24360e3c1998943009246e45c387dd13ea230411a83b11b8a477a8dcd2e5084a486c1c78333236b2e5c0584f518c463d428d8c63f23613d462d48f5094eb319c53a51b18fea455a8c2c58b1e6d454e2c884fe97f73eec4a28f91074e231a3e0c01b003a00640248ff725a6174c7bc87c1228235ec2ef8f5101621b1425d889f11624b9417e935313de283c95188ef1d0e232447d88ff106e107c91586bd07c11b8e3ec848e83e722dc4798019003a006c02480932a9e22d206cd2d3141e234406c86e311f5036696980d9141e234419991590726006400d801d13b2271401c81f3070e0e0c08e842b173225343ac88990bde23ea0f9d2d301b2283c468833322b20e4c44f8019003600744ec89c50072454c449875917f62e644a6811d0cc626cc20f89ef24a605a406481f301ba037c52e91df11f61b6c36889e726b618dc87e515391a2456444c859d22a62e6421591350bde240a8acc59f0eae22628a9c9bf113235bc2d08209129944de45980b107fa226c00e8019106e20e45078e15266a410a70acba3031601d470a50efa5a6356c36888c91dfa23cc00c801b003a27644e28039116e22d43cb927114ba457c8ef8dad1ee6167c2b1895b13aa1322873c8c90e2e006400d801d13b2271401c8e6326f1337666e8b6ca19f189c26a861aa16706d436050b18a9215343a050ab96761a245c1509786762c9a022c127024a34ec022502b916618340ef953ca02b50aca9e81df22813f6e07485c89f83014c283497392e6417409392de9ef7225c1cf835c9ef3174c2f14729836a1dac2a6848d0e5201e27b6c3a325413dae48792289eab2abc0578aca9ae723342cb8a370b8e0b840ce853f1ac225640328981139a27f46b980ef06a63d5414e88989ae7003405d8d729eab171c29f8bd105222eda7a0c63521f9))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c00c89d900723acc47f8f1d197220dc42286c5141e38c437286d70dc24b4c9ad89e70b622424279404398d241ac038921b0f9e057c97288c9003a006c00c89d9138a00e41cb82670aba010c44a833306760cfc19e8d81152227bc422948323be0ee44a88e31085a045c1c443b9803a006400d8043067627bc1998a9118d241ac038921b04ce1f3c0af92e5112a1e9c6c08331119201247fb84c325a630cc31091371af6107c649404398d241ac038921b0f9e057c97288c904ce15741cb8043003a006c00c89d9138a00e444c93eb11860e1c3a487550ea610ac212924713de0ee471889510226153c8ef94831521157667788430ac21ea22a7d2d300e2486c634906b02be4b9400e801900364fac21289ef083e099c1cb838700923fdc08980b723be0d74648862507d2227c3e08d7b07c206a432f8d6b0e210ee646190c320ae38c21a7c895066e0ce44a88acd1c6221143d2404398d241ac038921b0f9e224c1a780430902364a1a7c89700e2486c634906b01860e5c70340438086227c44d8c6920d6057c972807124360d3c507889711921e5c00e801b003227644e28039077223ec67788ff106e211420f88b5072e230c17e8e3113de254440e9137054648c454843b998d241ac038921b02be4b9402fc89711261f3c6c088f927d5010e4498c6920d601c490d87cf02be4b94464801d003600644ec89c507724b4c82b85a10b3e010c37285ed28cd010e3cb815f18d2006400d801d07724b4c2ce89e700be4b9446480490086153c9ad8efd003a006c00c879702be31a41dc92d30b3a279c02f906b25ca23244e289d900e2486c3e7889320ae16842cf88fb108a0d3c50780391c622b344a8855d0c76477c1d094288abb0124021850321aa12744fa822b2135153e31991568773006c00e801900923fdc619434f82be4b94038921b18d241ac194c7cf1bed057e00e801b003202bc712815f13ea0d3c2ce859725a62974458886b1d0e20941948d0f141d0d3e00e801b003231a4835815f13ea1d240578e25069e3a1c466889911e601c490d89c500720ee4412909b0e921f3c1cb82671b020cfc19e916119be158c23b854f10910ee600e801b0032057c4fa8749015e38941a78e87119a226411383b914ba007400c801b067627bc1998a91066202bc71e83fd23c10ee633f8d8c869f007400d801902be27d4634906b00e2486c8d68a91073a0ccc11a835b07d22f6a0afc01d003600641a78a53235a006c00e801902be29740578e250b2e01c41dc935b0cea171c24e8a910666139c507875f09961e4c294807704a5139e46b8c3889971d7c85a43b98772006c00e8019069e294c203c92524050ee60578e25003a006400d89ef11b60d3c529815f14ba165c19d8899124e1d1c3a88d35141e23a420a9254869f31a483580712436006c00e801902be29740578e250b2e27644e28039119a19fc5138a370b8e0674170853f17720d3c4f7839704ce3e141dc9083256e1574329434f8036007400c815f14ba02bc7128a37144e0674466867f05c227144ec85970b8e14fc4b589fb1ac2262c4b3877100720edc2f084791b0e28ec419415f90d63a1c194893102bd0ca600e8019003627bc634906b015e38944668071243601244ec89c500723fdc14b92d3116230ca14bc39704ce3e142108423067630dca55887e82bf0a5c0af429f84ce0e5c3e787a5112a0e1c1c181c90ea61ea4868811b023a35545db90e321750a5e3af80af00e2007400d8019109e29b4915879304a610d470a415f80e2486c1338c6920d621ac74380af1c4a23343e78a0f0ea24e2c41b84350142246419988b111321674969415d845e3f2444c40a1803a006c00c8a912472494c0c58073080e3ba2038c01d003600647a8935b09964b9403891ad1d0e0a5c4f783fd1c8627d405086c50da21b2c0ae92d313ce3acc2d884f3104a22cc0af8a0e8143007400d801900e20a5c4f78e4313ea0d4491c83fd01423d449ad84cb25ca46b474388c9074623fc873841f1eee07f467e415d803a006c00c80711ea24d6c26592e518d220dc1d1804301261b4436592d313ce4bf40ae429798d23d449ad84cb25ca006400e801b00e20e8c02180931d8a109417e8edb106e321436292d313ce1eb40aec05f18b90286023807198d241ac548839315223d449ad84cb25ca007400d801913b2271401c80a113ce0ccc0388a3302ba27bc14b83ff08064a8c1f48e870a5e0d6c72588c91e06297416f8d61053e283c4fb8e6511f610ac36a8e60853f49fc2d5851f20b619bc36283d511f620dc40f4297803a006400d8f5126b6132c9728a91014201c40ae89ef13ce0ccc0248093052e0d3c507851518d2132c972801d0036006402f815f178e3acc48092d314a61b142d889c906522ea414f415f89964b9400e801b0032107c27388fb1192294c6358a1d1146057a273c41f099631a402f92e51ea24d6c00e801b00321b1436892d30b6213cc44f83df057a0cbc82d829f853e29721a7ca9100e20a5c00e801900363d449ad84cb25ca0284634815d13de279c02180930ffa234473288fb083e1b1436892d30b6213cc44f88b307be017c16482e52ac90a5e26592e50036007400c8049012620dc14b8a0f10724b1c05842979ea24d6c63484cb25ca0ccc77f801d0032006c050815d13de279c519804913b2) (ReplayFast.packedGroup 6 0x13f261cc76709b22fd6a0086f317a7450481594009753497c9664acd8f1a1e2c12884bb00f12a4608386af0bc52a16a15953c94db22948ea4a5da5de136c00c83fd0866060465a4a538d962cba50bc89f06dd279e21983de861f492c18789af88660062475c5b90b6e0252332c4d50c3915a67c588fa8a2b078473740978fc226ba04ac095012d13a64c981ec81330e8c7bb92b311d5025e04c809700310a6e3f0832f109a1d945c088850536097427487bd097e15a4067905d15ce2d2c1cc811b1d8617e2274c9e705360974197884d0fc2221450e87651702227c459881b1696159c0678ae70732046c1c483870cca107c19d8b5925ae2ca214dc32f109a1f8444287650a2a207427484df20760a6c71c83a3142d28764268765110a27d62a1881a93e305e433749e7928e279a4f7c58f1101279e19787e1109a220a4ecc7e11d592716951843308dd249659d867f16b1242659b867f16a923d642c885700311f062c887408f5f2ba43d6c2671d151cae3b2885712623d6443d46e78eca448a2eac9330ba919965a58e5916c9185619d8b188bdb041c03c45e18c6641e22b0c85520b9153e49786f5123913d617e85ef13650ee682389b283e7190402891b48397084c13c4189a4fe3e920afc22f001644841ad819d211d039e4a6904d01b311dc2e540b18e121c1c02140ad807a00fc40040a191f60c0c47f4093875a3262038c7f1083901263f98b8880730e9c4a288c680631d7c921401d86e22b04a9b401b8d4600c200cc03925ca006c00e80190092010c05880932acd00e60af8e8700e200e450780a1104a491c056804301621d7400d801d003201243ea8bf4815b010c0588c6920d622cc06c40a18072283c0af8e87008602840584039808602c43b28039109a02b201cc15f1d0e23240f988fb0d8a3acc20f8039008602c400e801b0032227444f88b325a6356c8e7935b2882279a038c03902be3a1c46480430162006c00e801900e223f447f88370d8a1eb496986d11cfa4d6c4f38189141e13d407380ac8313057c74388c900e2010c05888fd014320dc00d801d0032012404981cb091d01c601c8a9107fa007491c8c6920d6057c74388c9008602c400d8019083e10ac050883711f61b14038889b113a22cc87787af07be4b4c9ad91cf13ce522450782c92a364eda038c15f1d0e028402180b1109a006400d801d008602c40388049141e06248c081cb8faa4eda0c4ca0f008602c400e801b00321d749db40a18032006c00e815f1d0e010c0588049014202b49828ea88143010c058801b003a00640248093091e2a4420f842b00720ff491c8c6920d6057c743889b113a22cc8778ba307be4b4c9ad818901420b240bf807705c6035c701852b0d32177c39586688313007400c923915220af40c48e2503163be403a811b2626477a0c4c2bd290e199440d4039803a006c00c89ef084a007400c801b13de31a4835815f1d0e232402180b100e2486c02489d9007223f447f88370d8a1eb496986db0dca279c0e58d37113a06243fe839706763bfc6a341cb808602c400e801b11421d940c4415f803a006c00c854f02be3b144f7415f8032007400d91ad152201c490d83b913ea08d4634906b0fa2010c058815f01ce283c2a7839d11ba23cc4ec89c5076e158447e88fb083e1b142f08a65150a072c9ad45e18d8a227444f88b314ca4a944e48f8685ef0d7c1ad819d05c20bda2b0c88d11223a3c3c0835f033a0b846e043b982be283c00c8071003a006c8d688f321d622f41dc415f8a9e006400e801b008602c446888fb0d8a29949ad86d10d964b4c4f388b302bd153e00c801d0036010c0588049012620dcaa741f3906e31a48358019003a006c02180b10092024c3b2918703e634da279d5550b8d057e2d884f28087006c00e80190086294c0af83b992ae27ba0e5ce2b1c49057e634906b00e2486c3e78019003a006c0218a53235a2a441ce815f25ca2354a05833526b6072c507842502be3c7497241cb927e32748758a5d13ea1d24a85404382be4b94038921b18d241ac00e801b0032010ca2689ee80870ee400d801d0032010c52e8c6920d601c490d87cf02be4b9446489d9138a00e42a78eb311fe32e4422839704ce4fac1c4805f112a0cfc19e8d8706fe072c23b8d5512b6171c4f8867f0bc1153e0af92e51192153c47d88450036007400c804314ba27644e285611b860df4501456198d241ac0af92e5119201c490d87cf0a9e33bc47d801d00360064133839726a6283c41b83b7077230ec0218a5d25a617b43d385610b32131a2b0cc6920d601c490d87cf02be4b94464801b003a006452e8a4f04ce1e9c47d884519de01244ec89c500723fdc44c8d8708ee11fc2e38f950ac2398a2f6ca5d138a00e43a38893112a1d543a9922b070e254405b8a270b92279c3398e630b621bac956454f8772006c00e801900862974634906b00e2486c3e7815f25ca23244ec89c5007223e40e690d10a9e0e5c133805f1b020a7c2ae88950ea6256c1c3895113e202dc51385c90bc31a24373454f82be10ac97243b982be4b94464801b003a006402489d900723fdc2a78eb311fe32e41dc884513de38c477b86e50dc24d6c96985618c2a279a2a7c15f25ca01c490d8c6920d61f3c00e801b0032276401c8267085610b42ae8e308773057c97288c9003a)) (q (ReplayFast.packedGroup 6 0x48bc87081ca974b2e943c541d7a69a075c940534da8b2075c0c54d2383ea348a9a4d32919df471c743403799de210c01b53478a82173a99ccc4d03d94cd63ed8012a65b08bc3c0530b87260ccc46152458dce24342a9519f83f6251c04950879dde2c941c9839929522c040238ad29e63421c92f47798ef2467a49bc93721d93bbe922930b0c5a4e0c798864515a62c5c77787dd11563114a7753118e1e0252511c63514453cc67988b17261718e4922ceef0fba22ac9224cd38c72334a97fc21304a53cc62de92ff0e2e19d47989454a5ff2c7422b8eefa5fe3bba614c7e918514bfe97f89431843319c61053058ec2025297fceef25c62bac31c8b21163e3ec4243889d074e379458052e38c724902922c943117d3cc69228b1a9ddf355c58d8f3116523e2c2dd8b1715a63bbc977859725c653ba977c3a721413bbe58e86750d96165c5168aa314d613bc5938e511a9e3bba798c4ef238219143168f310c7e2c72798c8a9162e1c5c3fa8c451e614b8e33f84ef164d06ee0dd8b26a5bf08bc9509144a56b1fac44049a7a56a269a96dcb271da202bc78d4ee18e06223c77e41bb945a165c33a85c9119a23940ce85c70a7e2a8c1708d611316194c05c817103761c722bfc4a71dc215fa662c32f19894b4e37b8127219d4b363498fdaa5971a4429f8db2a58320bc6f98bbaa56f1b5c626871c9ae735cc51352b5815e4ed2956c33901ca0d7a950c88f1126225c80e529f8ece1da4a075297838e07349e8500981fe229a5d7c8c920110a760158bae800b001414e414f8b7a053a6d1d36f1b45430e44a90c29ed702bc7b55139815e44e235ac8d10d69122e011848aa4870d24a56442791aa109a839c1812a853d7e2da941e987323ac9ed4bd5868e490a2d7c5b3187106262d581888b5b16a47af43dd87ba0d320c6c85f17a904362d6907281ff16b4086409581fe02520bdc17b012905d60ba80948303060404a40f981f2025207bc0f70129061e0c3809481a7034c04a410d8b5e0252066c0cd012902d605a809480430084086418b8042062a096c0210259007e00f818ca503007c0c5412b803e04aa098c01f026149c6578867f15d90a5e46d8296a4df1b746ae526396722334596525196ae2d8c3638b48a4970d342ac52479126360218cc2c30631035606a812ca48709241124f219e423ce404a523b883e11b291cd0ab16c9381e9f08e0682fb05f404a52299d6e486e07d83709da33b4479d8b26a41f189c30b41af835e11ba901c60f25c6301a8fdc595195d47862ee951d24fd0d361a5834c8e27189c38951df88563bfc48051d9a0a236cc38e871b210207ac2aa8993139e1322220c0a1088106860cc81a10e393c161fa8f04a3ab0f6493f4de586661d241c787cd1bc92ebe329864f032211e45d751d1810e022442351cd886a11b246fc8ab11bd049609292caa3731044234504b96ba412c5b2418391ea123a084c5ab030619c49e48108a2b7355c2dcc8ab17e5060e2dc8021013a060a798d4f115a501ae26c8f308037456c0578fe1276a006c035515ba2b6448a8dac75d2485448e7a5912316f5456e74e89a69a07340c5be88d716b137061628dc0a2af1bd46dc42e7865a0b9c81251378e0e216c6dc512391ae2d5a6b5cd6b167508261048d6ea08f1b2c9a947378e6e411a529ca53165943be5a88597166543ae5a785971661439e578859715d91aee03b80730d764d32871d4951675418673689a7113113be3fa84ee9f1f027404d886c81b7036c04a4e79a0c22c2a691c43908dd06a60d491d107c208841644c5b96520cd458a49a7a40a2c8c46d8b5292a7316c59d49359a462b7a35ac425279513be73c893511ce23a487194e90d621a9c35a89a7115a052c4548f8707d219cc2778e9d065e3e3c7c589529f1f16eca114953859a22b44558f8f161a2ccc5a18b6715762a0c57b838f12a636827c7d0e716162bd458f838f1f1d439e1668faaa1c724d43964e79926a239c4748417126a2304637c45529d113be49a87e909de31bc44d88c108aa23a2637c7e9126a490a277c7e9126a222c63787e9126a222c44d88bf11ce23a4a7481b500f213bc1768e7898df34f463750e1862a54ba671c8a9125a338a86ac1fb128e11ca74cc7eb1d3142ee39791c6a16b0c9c21b8470a11f221422e8880a0d7004c3c5505b95f2209457a50478d6610548ad4ffb83f619043a24ec3868e3b0a7d0cb051f421b440578b149fef12c403c4dc9874e37227e7c76304a50d261a38349012903ee07d80949f4b104c8704e878df23a1a7adc57909b924e649c8c7e9e4f226c7ad4ee98b6a51fa761c3450692495424680949d531d7c7e744cb8a9a132a743c6fb00310d361a680949cdf15d40ef80189cc71d243a58b7705362df271ec6351282181270ac85110a60062703d23b192d380e2da8bfe9bff0d141f24dc19142364e40e85731041361e4308dfe8b6b16d42d980949af717d42fc86c71e4d0da6450908b06d2178c2a685e49acf2cec31ec63d1acd35ae33a8b589a6f2c2459f8d5315b51c263848018859f22b416740fd81fa025269ad2a307c1348e6ab8b331aa619cc035932c98db0ccc96d4bdf92162f7c04a45b78b6e31b2666c2c52841109e422842711f932664a391d899231d4c7fd4043887210dc0214c6b8b5e16b404a88a10f1f12e43c74c5d8956) (ReplayFast.packedGroup 6 0x31eca2e939f090a39444fc80a11ab63e749de9365189a20c42d6d0df0e4112161a188dd037a4dc49cf93c10f964d4c5b441bd86864e9c1e98e6d18f6517446e80af224637a40de8f2501831b1c33c80c0837b0f4c4988709037a22c4a8a939306864e9c46e80af1bd219e48918e6d1bde13dc242885b285616b448e8eab0892165c5054485916224c424293c08e1322c40de89312782161c242c043123506f61a193a711ba02bc6f48679037a15f4362871a837b1b141a193a711ba02bc6f4867922460f4c7368c7b28ba471c0d08f250183239417080c083431c1c38440c18b3a17dc0d0871d13d2226432981bd018235841dd92f686870d0c2c88cef07a6251c2c888dd1ea2376402983430d8a22dc9b8935711f620dc9d1888122260c9c0098de9090a3aac92f86330e8a4eb40fc801900f215d479b434391ba252c0578de92246376452d894727820f4c7368c7b28ba16448f78f5120b64e0450a831b065a50b47558a370cfe165c1a18d4f1132099c19d828b014a4a3250aced5128e4a4c00c81f5142a348a4a5c94727820f4c7368f5120b64a442c893b51296444a9dacf510b220f4c94888dd26ae39b49b893c1006e416c6ec8a5b128e22dca168eab06864ed4a3588fb090a519aa35c8b7039a1b8447e94679bd220dc0098880a88320b49a98f1d22862a729dac3d31cda4f0491b8c7b28ba4ef49da932316d10d0ea168eab11ba063c03c80e9259a16545138f251bd2189c1a1542da4be47faa0ac6851e014f061e993c09bb3251c8b18dd927df4d6c7434dd9928e07ec3628dd91d5618dc46e937126ae23ec41b85910e8a4f26889925e9bb3534436288dd1bb2448c6f485910c824d249b884858b2e19fca2e88fb11fe028488b864f038a157c24293bc9bb31b144a388b707a6237405780130de21bb49b8935700320c9c6ec8882a6b716448e352938b1250aa8fbc591106e471c9b54cd3a5de13da634c8a929c644dc8fb8c6887a723741e9936d12864a4c66988dd07a64db41d88fae99a723741e9936d26b6296c46e83d326da40b46698f251d56505443a8d52a6b739ac27b529391ba0f4c22b936ca0ab24bc7f6ce8317833a1c48b4463a52641721e9cfed274e23741e9885526e24d5c41b84630372517446e8bc11bd23b1447d8eb327261b5420f842b10064ef478184f69fdb23741e9885526e24d5c23187df03ea251c41b81b928ba237476288fb1d664e4c362842b10f21d044458673065a239492f93e11d5637a451386df033a4ef243cc1f5128e21e42c789c487a71f7c1e993a7128e53d237dc6fb27dd0f4e23187df11ba0f4c9b880af12624fbc6f488810d8a19e47f643d38e2e118c46e88f3178237a41e986730d123aac2d5935b2726415479287011b514d6e04d8433030a200c33584f7283e4f2479243d391ba2f046f488c911e61c5c23187df26b623941e983e90866061440183e109ee227c1a693c900d63c929adc463013a1f7c46e93810732033c52d4bc18d9619e44648e51205e5102231c7df28ba237447a8ea31782448c6f4935b26e2519c9c9946b00321544a398f25279213dc2c38f09250a2214a16846303963202a39d46b0032154447a87df1d464e9c46e935b26e22f046f4912328ba136c66b848f0ed209e49e8942ca8d723d43ef8ea3274e23749ad9371178237a4193888527a315f48bd535b92624d6c9e8546791ba1f7c75193a71782413c6f443d3a7260cec21293a70f2e46741e94bc18fbe3a8c0578bc12726415479288dd26e2109447a84d5091e0974a3393811f09519e47a832f03ce2214a1fc5870031415646e9371273e0bf25e0c7df11ea2f0421880190b0e50fc7844bc1815e1f7c75188f5178213dc9e48f25116601ac82a834d07c24a8c2c6908ea79323741c9935726e24e9ca2e939f1ab6322c7708e51014202b47ce93bd13ee158c5b48f73106201725e0c7df1d4623d41a283fd17460f7c0bf905528ce027c942858727922f02a33c01909ba0c9c15a949b110a152c03c505591ea22cc03581870ed2335c69d4803830a2e8a242c0550d0a23940c986550ca612142af88030a262a1c82a5441a8ba3bf4a2043d3934e32e447f945d0dae4ef402a8ab907a62a1c6a3545d905e20ac5b4544181424ef2a1fc451110950b619793a3274e19e43658e5101421c7462693bca85724c4a51542981324aa40d986c2a83f1c0437e8018a42b220c602886ca1d7115c5b488cb1cda48546ab90eb25de4bb444c5215a83e18d49208053128648543fa859123623a542bb8880a3df1f248f79290a83f22dca0f54218cfe35caa0fc8dd2739505605793fb9aae39ac087915b117a3bba751c94711ea3a8c9e853ef88724b629edc9470de61bdc9e8c8f52a1a006212cc33d04b1025e1208096824b22cc5c891410c26049c0928a84972322cc4508b910b69011626c84db116601129e5c8f511094f261978884a77b4eec5b4883129cd4eee416882528494e7e2f586d129194e069cf938120b5160e95984430b054ede32091eaa76b20944188abf25822dc236cc6e50db14e7e57e9381a7020e5c9cec5bb26d94e069c08afd072a2b929c0d05b072a296a9bcc947256611b423581f926e70cb403c536b9d0e24729b1c33b23454d6e4988855110215ac8d74f098fbe3c2278fc93110aa10d478f534d915e21543ea90071262))) (q (q (ReplayFast.packedGroup 6 0x2bc5c18b3b28ba02bc5c1810f170242ac59d835111ca212c9e2826890970d4c6eb4269815e043c59d8b8316fa42ac4168a550c923d544158d61132e275c4c182db17a21c5c54990f70b26224c70c8599201a07fc1348de3086205fc0c383df0ec20ad403c84b10a36126c26c906a84d307fc5e580af16fa0edc324941f00321544a4a841f070609a48a7826b109635baa4ac3e107be061c16494919c0a55025e5c185179543de2e388990a7e43daa47cd892a5a00642198f192a414ed61ce8bd10fa208d441892a1276a464c470835aa91b1f840095489914a30ac2da548784be0e1aa39c8b30cc94b860898386a1bf089c5658a9301ba0ddc1d183a515fe4b84573408581fe188404290c10bca3c8c029809500f2133486f546ba47a4af2a33c43127ce147c96b545d92c6223ca6454419e32078aa03d55d15fd4f463ec8012a7831d8407b53bd8e9e0d0444c53b5912e0cdc8b685c69d9f496476793a791ca2e0a4f8c8eb036a06c44f8852701b54e7e34c81850de2350a9cec199033a050a9c9c0f90bc936c66d88b28a687008c3b68d06a65720aca20531f90a6207415b9332a60b49640878ed0a5ef18fc01c521b8fde35ae3af8d6aa3df162c25b8506a373102404f91bc9ad71e343c58a71096e12b46834d37893a38b253acd37165d18163af813920221e2c8de84b7095a027c2048d0685d735ac3028b1505d613845b283a70b764aac53a8ae7169643ae6ab811b1cb22d62302c4ef05d618142dd92ab0c722b9c5a58b3b2472354a6b5cd6b162a43ac31c86058fea250c30250eba1d60bac6b58b1523722e0c74e938ea3732cec5b28d5712a616ec0348ae6a25f0d3445350eba1d643b64a1902ca1d716ec4558d6b162a0bac5b28ae709de3ec45c18b3b1c3201a26b5ce6b1ad52f3e5e78348a1bf152c27f4d6ba55616ec1d38b6f16ee1d241758ae705fe2d2c08d8b65074e2cec70c8d571ad63e1c70588991afa536c1fe8eee9c7b47547b54ca5820a329227dc1f5138907660ec928086d30d143b68369012a0dd2175c7f50c7e00e47dd8b1515ce2bfc3fa89411c7a53cc59d806f16dd0a967dd83b103f611c4236932b05d601e40da81b10e8a13ec1524d07903a20842b98528917f18fc87688bf115a487a5d9cd0700310eae1d58bb29f8f02541b84e63a86e2d2a673c8a10b6a1ef43df84db280d10761d3841c999f18d4667462987de392a311c6230c52398c7f780251cd6339a731d15b1fdd3406426881c8f7702bc45b8e63214a1dc414d8b7705022d947688b8316520d445658a55152616f4344882f157251a44188d6112ce0fa44cf8d0103fe23ac7e387ba9a0308e44f284a10f011eee1d188eb171a01dc0398e051a021eec066866a971b23ac023832f074622dc190922d21be2e3444288371c2a1e8c6f384bf0ce213f428f864700f244ec07d80da971b23ac2be858d0b0e1c8c03c801903ca05f48dc80fb1719437e95f858d243601e2852c771116e3d9c3e5829b16ed2f8e5f18de30cd619bc2b8801897c706145f1505b87ea0b7c8a64ca59fbe094465285e506e212cc1a44fdfa0b60dca5d3c0f100162e9a79bc75d1fbe329a5c6c1dd01b51ade3b08b8c88331adc20c8f36a0c31d8c9824f378d6e094479b837520b7228c5c683489e6f1adc12885dd0f264c7c9824f258cf24d0a755c769114d37664588db9123210ec0d04cef9d0e53e400c4ce7917a043c7774cd3a0da418c7af4c7b8692229a634c68512cd317603c925f0e7615242ef4b6983ea006252dc2db16d928565868b3315922b7a4fcc38f072a2b424a5c33b09cd231e56c80eb165921b677e89f68dbb250431a88c68233167436e81190bed1c262668c5c89ef15dc43643d386764182180c7a706021e8a16dc3d309ee23740de936d05b6250c9e085bb0c7239ec52d92411e4a416c9c085118236099c40043d385b623740de936d06870e9c17fc639090d0b6e46e81bd26da0b6c1d38eab07a6355c6f485970cfe006c7368a0a85b723740de936d05b64dc427b8eab07a6355c6f4867f128631a47928d530b76296a16dc8dd037a4db447982db274e1fd446e81bd26da0f4c6ab8de905f6250c00d88fb106e4f4444042db91ba06f49b682db278e23740de936d07a6250c02987f50b22341c31f8dcb11023dfc43642fb91ba06f49b683d30d8a0bec9b883431aae37a436582fe868723740de936d00364f041e98e6d06864e9c87586352482416c6698485866622642c98de4868723740de936d05f64dc44a186d11cf63c9217dc2fb11ba06f48e2936c85f723740de936d0d8a0bec17fcdcb274d0bee46e80af1bd206f49b689430d8e31a479242db91ba4e740dec343274e4f041e98e6d11ba06f49b89357090a0b6c3e58b6914fe2adca2f8e4926a63c7436586d70e12296c4a582ff05f632fc2888810929751749de8e610d1e4292384c343274e23740de937127820b6c3e58b6926a61b5c9ab8e4907a64a44a2e832309ee4e949768f03233a4eea2d6c4cd095644ba16dc1bd26ae23749b88343274e4f041e98e6d246e392416d8b69156e4d4c2968f1d19ce2a7216dc343274e23740de937127824d5c7248c7b28ba20944188abf05b63134960868f0332239216dcdf31c9216b436b92c11cc21a3c4ef82da8b5b39442d64485837a4d5c46e937106864e9c9e083d31cda) (ReplayFast.packedGroup 6 0x30741138d011c1218a2680c3ef066a0d7460e8351151a3e8c9ba4c95854a25147d74629946e2cc20adc94502b6188e3ee8fba82b72cb41f7833515b2231c854835d15e20e340ad42a5854a188c5968b4f132a32543148ad8992b1fa47dd499591ba1dde43a8dee8c470a9419a90a716622ccc3f49069165e3eec64a8ad502960e442738c1d166a089c75442a5854a29145998a8316a243bc412882f10620ecc46783ef066a36448a2874d0eee3f0ca21906523750a9647988cf07de0cd43a4889902960a94596899521ce49043118dee932b08d43e6901b06c10a966f789430b2e052c46783ef11ba0cd41a883b710ea193431183c32482107c9ba9271054a39141cd8ad48fcb1d9468043b387662a9c3f28ac31286265460e92e3153608d455b87e9200618f45558a971242471456549958b760e4454b47e587de0cd43f280dd22d51f961c983b707de353455792951566016402a807d00fe015c03d87e5284a0ecc55388cf066a30743bb88990b3a26545554d4d87662a9c46783ef0c9216ac7aa88e50ce6178c6a68633156535367ce86210da22aaa3f2c8b707662a9c46783ef066a0edc3f28aaf1eaa16ac47286731a9a020c99a907d01ba0d8411395170f2a1d7c9cd4d4d87662a9c3f290db155d1f961f783b7252a2acc3f2859d15560ecc55383ef066a45ac06e8995a20643a23f2c8cf066a22643a3839307662a9c321c4b9295d0ece6f785bd0d1219fc5598aaf132a2b0c6ab88ab0fca03ac54b8643076630a455b43b387662a6c1c78a8c8fcb16f46ab807f00fa01ec02c805500ae0fbc19a835d06c20e343148a970c8636d4a12823515361f947dd499587de0cd44ca85c122d526564ca8a9b066a0fbc33f88b7155e233c44c8d4d01ca0d841138777156e4cd46d587949a9b233c19a889900fa01ec02a8d4d131e26b40b9820f1e8d353646783351132015c1f7899f183e0e4c7224c1f8eee44224cac67f1eaa01f403d8055119e0fbc19a839d084a0d742058cf501ca17040b988991322307c1074531897218cc85e41ed87360fbc8998d6905020d442989077132a3534040803d073607b40a04d4d876e1c5c45e929518fb02bc53b4ba588f640f24c1c2ab2461259634288e491830c9c4a381fb1cee11c239acb3b170619fc5658a55152635ca2ffc07700e61b02226c38d08e50eae97182ea84d312ac83685e4845b3ce404a408f815e17cc116808f1de22e0a116c0af00261cd4175408f8be602bc04782eb1aae49fc1268fa6811f02bc33983ab0be62ddc047875f16fa23745c08fe111461d1c3b88a55152619247aa88e5105a20ac1f4822d27c249fc5b28b3b04d2260c594833b07e6226468d8d61177216644cf89e5055609ac1088383047a420c3e7883b1b0108b633988dd015e023c3af8fe111ca0fa42f98b7717021d8c3b088a300ee01cc11686c30bfe2c546d88333030e45441f28de3083e0c4c171921527d61134a0345ff84a247843ca422d8ce602bc34c8b3b12ca09443ca8375093a484a047c0af0be62ddc1d58673152617fc5c0822d162a546c9f0927f16ca2cec36495170f162bfc113849d0f9e099c143808f0b8e37d4449889722c21e943d393eb070e158c0e48c2c845b02bc2f985ff045a2e022ffc0af05d617fc6ab422d86a202bc4b2822d167617fc460938e845b02bc1a8896516ca0ccc46e85f316ee1dc43398a55152619247aa85bd20ce38145e88b2928ba2e94a968d89003206e421995210d8a1974a0f871b0e3a508c4108b4b26aa14e409982a31c0241448408fad1f722e746a6822d04212e9646e80af16ca419c59485bd06a22df41348a5706962e943c583571bad259633980af27c21a6c4a3832d1106222c60287391b6221e49ac80188be717cc77880af12ca1d745c187d52a3649fca8b878b2602092424e9355116613548c049658eba4f8412895168be71f5463e80af162a1f542f98ae70eba19cc4b28b3b01d62e922dcc5b905d525963ea875d24fe1e3412689648be702bc2f982eb27a2259463ed3e1128e0cb474f4965815e3bc417593d10eba0eac339938f1182381480380af271e2c54199822704a60d6c1a583e9291e09a2460d27f0f160ffc3c684b3048e0b940c3834d07c917ce3ae87db0be617fe4b2927e84d302bc7f08b7d17062cec5b29067165209a41f48a568be702bc58a915b015e230445987db1a0a1d742f98b8316760a6c2ff8cd714b22d9400c9067024e31f459484d9030e0d342199252918302bc3ed875d0be62e0c59d8b4b0bfe48745b243ab815e0eac58a85db278a0e445c08ae70fe2359c2de915a8e6b1fc400945db85d62bfc1ce8b8087570e3405783ab1fee093c1758aff072e2e021d5c38d015e41ac5c082eb0fe23c9c46083ab0e6a176c7388024a0d706cc05788b720d60924128824f00f22bfc2a683a127a22b9c9e0878aa0d70e34835836f1146545a835c8b72a2e1d74009930d0f293fde98395169baf375c0bf8ff7030d375e47580af16ca2c545be8b83105620b47f08a550c923d5461c867324fe153459d86c3036a063c1348331069a4f1424686710d8a1c7463681291f7130e64758c39101619ba4c1c0af1fc209a458a8b8321562df41db8a550c923d54472937110564a3408780af1676462c0ce8b4b0b9e16c45ff849d00261e543c5824904a21d840c38aa484d3)) (q (ReplayFast.packedGroup 6 0xecc46783ef066a0d84472854105be0b5c9878425073a1c6488291e485af056c16b8a5f159e188ca468ad88c47037c16f88cf07de23942a0802d07660b4c63442d787de0cd454c82d686c3037c016815b0766233c1f7833515160d845aa862315f61fb43f08b6b16e608dc1178c910e9222644178fc91f8626b441294428c47056c06f82350fd62daa1b0d3d1291a4ecc5b542d781be0b7c46783ef11ca150401683b3066a0e7c76f8695084a192a107d4590c39067e326869481bf0cd41f78361005639141d988cf11ca15040cf80df0ee2083c16b895923ca26444c08623073e226440483c1078e071405c8c5302e5188e1d988cf07de23942a0833506c200ac06f8771033e0b5c8f2820f02ba056c3118b8092ff233c19a862391321094404840a85af0fbc722839302b60cd468b815d084a2e02107c33507de0d8446788e5033e39141d985c1017a083c16b8d17078e07143268173131e25fc311420f817a17040cf8541005625644c0862281bf0cd41f78361119e23940cf802b1c8a037c2e080bd0c46233c1f788e50a8205741d9833512f626044c5895910620b5c68b8b6f078e10a4326817281bf0cd41f78361119e23940cf8541005639140ad83b31132083c1cf80df151645e45b5420f866a0b6c3fe83ef06c239140ad8351041e4e945b54c53946e03c2107c8cf07de23940cf854100560ecc19a8831228a25644b58991130226c45d394430cfe083a484c7170d290a963af9516841f233c4b183ef11ca0cd42e080e5113205cc0e2840b19ea0a9410742d3919e0fbc47286850a820ecc19a82d312112656886840a92130be444c4777926622bc42f899a85230ecc46783ef11ca1a144848d1a82bb057405783b3119e0fbc19a88e50a8226543fe882d05b61ddc6648c53183a0d7438c8d1b00ca27f468082911a1229dc51b8a6e9a13233c19a8909165a170407290c711310a464168541119e002414889090b822cb2680c15d132a1ff416d8777199230a40f64cc9925e0d441c68f8d065e1fb4949888310ba006421c8f3283db16f441683ef104a233c47286730a821c5c1d9833518a630741ae87190d2a037468d8aa90bc6267c31b8909001200ec52f81ed047524262a083b3119e0fbc19a83ab05a622623bbc9950ffa0b6c46783ef11ca19cc0ae80af02b60cd44848777125e0e341c88ae303f6440464ad0b51d0d1dde60e835d044e037480390e90eed0eae4678759105a0eaa625c749168130a668480fe90e324bc42e8e87151a216c00c878d10e21e4a3bbc77716a92e6e5458a4d1735307e3ea82da982f056c5aa8af1261e2d3a4cdc919122e10dc7434995932a266c16d4bc98df63a8a4cdc15d125e213c4cd89f9a6b64daa4cdc41f086e102c74382a3241a245a4cac15d125e056c1f783511336089c722899513f1283e3af8bc893f30e4c5bc499b82ba24bc4cd8439086e00642c4885b2569266e0ae892f11ba266c76a8a95123a216c50789f910e21e34546c89b123521c649781f5216202bc43988711a461d043a185d9216527e63c987951136305a4cdd3ef02b926563af884f103a29c446fc7ed1d591dde5a38b730b3a28ea321c571237a1e4a314c7ed181d05760ae80af02b6233c1f788dd066a239433988751e523e04314864307263074113900716a228ec2c9907e8c87233c0578629169a3c0c0ad83ef11ca3e040ae8f2911ba21d45a9864307261d7c51c88cf07de23942a083b3066a30741ae94af05be02f425d84b31ac2341c4c594468c87057405788cf07de23943148b4d1e0628e40ad8f810a820ecc19a88990726416c8f24629815e056c46783ef11ca3e040ae8f2911ba21d41c983ef076e4a5451e8a7b119e2394342854107660cd460e82df12ce0b4c44c87470c850eae554880907550b4e3268fc904063d1a0aec931015e1dc40ad815d16aa2d3416d884f119e0fbc4728e970ce60cd43148777083e102c151881d11361d941698b511ec2010a3bbc0af1232247444e8571237a0e4c7604629903e206c151889b1bd60f021d5cfc3078d0576057815b0766233c1f78335076e239441892950a823e043428a3d12ce28f453d8393234e478c0ae415b82b6471401342f985be4b7460f42d385f2245a0adc2d3004f009c0ad83ef07562d6451b8b3a8757009c46e892b0eed0be648c841f03c2102c26e82a30ae2207a013c15b07de02bc17582f9004e2cec0578e4b1fd50be605782d38756056e314815b144618d41d988cf07de0cd492085bb0fae30741ae822701ba43f41698a8d132a2d3c46f8a7f0f22109417c840a932b18d43f48c4b1851237e6488aa916ce3aa45b842f98c6a49042dd87d706ba02e40c8822918a600cc4a889ad1056443417c838285a70fbc19a87d706ba307462983b3119e2b3c5318af715e21e4421280df1922102c16982031f862edc4cd882f04751f5e1a889f9213118a60ad92e301050a96043817282b70fbc0ad8d57054a18a43eb906712862d6c46f83b12a8d1f5e4a182a50ee2056c6ab83ef11ba1f5c3b28da28faf056c6ab87dd0ee20a9445583ef11ba0edc6d1884d0fad18a6152815b1aae22ac1f788dd076e18a43b88da30eca21344a187dd0faf491440e462987de355c59887d70eba1e341138e45071a250c46f4623872203c2152ccc902b7265415283ef02b6188c64a838d075e) (q (ReplayFast.packedGroup 6 0x2bfc5c68cfd122a0cbc91683492a9a50a2130d0d104c2337c2b184c685af1d948cb42a58aae1c72148c5c70b9e166486f901a84cb023c5b7867314aa2a4c9f08947065a07b48b3846f15fe113420f833b1f0a464c12f900c83db07d439c8e15274505ce1d290d482b7056c1a5876d1be21df4a3384330a4a4b920adc1ed1676002446e815b24720b5c5b7817311460cc41ee8f7d2326507c70c417383da23740ad923900122cec47283e911d62f2c70a82031036207c3a3876b0586061c972867107c2326c2b593691c32282c0b942038a4a080c7be801882b70a94475829127c20d340c3815b1b362f8a004c8dd1e764d5c92c826500120a441a682eb0efa056c15293e085f30af41f24009a4b21a7c0bf8401199a496c00442a587fe44e2148c76b0a4e548c487426585222cec46e925926ae3cec44780c717022a4c5658b65247209942e3849d0642172406e82f9068a0a9458a42f9818e2e0492c82d716de429444682eb0efa30440ad925b16ee1b0c2c682f9106e38543d18433030a54840ef84bf14f2036a17cd331110a2204847876b08a2061c1f042eb8a3e080c951807928ce2f2c392913885af023c6c4952d121e056c972834d0a3e10cc96b42d38ebe4f443c542658522237491c8b3b018e2e045b2888f0b9203749ab8f3b24b201d4200817f199a01cc5498acb054a2c541a28265228e2f2c1878e150b0e4ea2152cda511c2469a148c8dd24b24d5c0f68f3a84530e8c64041ed83da1dac3b681870406056c92e927f254644e2101c76b0eda061c45188190a3e4a8c1f241ed83da519c101851f0a4a4a8c5e5801884071df471e41ed869a0d2c2938e3c833f01e492f8cbc82e72fbc58a40c785d64f1c063415b8efa3daa063c2eb248218e406340df8b56242c33483490a3e0262063c6450c5a2b9c5a58b650b7243aa004c66f17c6149c1a6400587de0cd41a8815b02ba037c11380071702002457f85db117a4c3c1ae8b6f01ba00147cb8531167500161f7833502ba001c004815b17022bfc9878b6f01be08a47f18351117a2a4c01682270766233c00280c712ce3f2444c83ab23c9031e32485db06ba037429f86830a622cec4a985c6800b0574003800902b62e0457f930f16de037c1138b59000a20ac1528b7c800b0574003815b1702002457f930f16de2d649e883ef066a176c1ae80dd01be08a47f18351117a2a4c01682270766233c6b08005167643f430f878d16961d1caa54005805a25ac4fd8d61045240340728899000a00ca004cf51018e0a040ae800701be00b41d988cf07de0cd41db8b65252a239416f854112b20be44c88899012600240058203288904e631991ea818f0574003815b1702233c1f7835111ca4f1438c4093919e0fbc47280df081633d4101864d0011020691782da800f056c0038a8b0272037c01683b3119e0fbc47282df0a820204212840b0406024c140823523ca202406f802d119e0fbc472854105be0ecc6b0815d066a0d441488899117a40344844093919e0fbc472854101be0b7c01683b312ce056c545833505f20b4c00488988103056c46783ef11ba0cd41a883b7031e1a3c0ca871916c20f0c1c6894703f6107c6784007919e0fbc472800707261c62003c8cf07de23942a080df05be00b41d9833512b2259c4b58991133e26c4049808305020be444c80070c460024005820307820f1c21481728013037c16f88cf07de23942a083b3005a25ac4d88967133e25644c8833504762094a2180c702e6021c0e28994800f233c1db80070102002453d823b252a2094299409381be00b446783ef11ca150416f83b312b226446b08139066a0d4438b894703f6067c17c81ed11323e34049841f081633d410180c70c9a1a540b98081201904e61f783b702720b5c041828107360d8494a8a7b0c450d8646783ef11ba239443a85bd01060a042a080df05be00b41d9833515b22d341cf8edf226625644b383611322267c412877e873704e40ad82d70106233c1f788e501be089c324948d07361dc43ca849d0c9618a40418281119e0fbc472854101be0b7c01683b3066a2cbc56a85c11e060e7c8998d1b12b2267c4c8877f84763bdc655439b8c920b5c46783ef0272239406f82db0ffa0e6c9a5877f0b82192e344878515b517061f78ad5073e44cc1b0439b82720b6c3fe864905ae020c14088cf07de23942a080df05be00b41d983350b7a0e4c1ae871912b225ac17c8981136222645d380bd06c3233c1f788e50a82037c16f802d07660cd41cf8edf12b225ac34a91e5132226c411794431dee05ca16bc15b0272233c1f788e50a82037c016815d07660cd47c08b610c923c0c16b82f91132037c01688cf07de23942a082df076625644c8815b06a20edc3c880c702e64a5c17e42d786a20a0445e413981be056c1d988cf07de0cd416b83610b822b8c113823516d642a41cd835d01ba44cc76f864b105604e2325cb37046a2dac1188a8b005a089c019864b16aa47b45a3915923c9192e64890408b830d840ad8f5115f504e609c8b7886c31c5c46783ef11ca067c1c9871903db233c19a83b301be00b41f788e50a820be444c859305be25ac4d8871706ba170434a86230c9a002453781ed2885067e06f82df119e0fbc4728541005a0ecc19a930f084a0e7467a835d0e3247944bf85c1033d0b5e38b80df005a) (ReplayFast.packedGroup 6 0xf72079c2b70eba089c02b807f00b201f402a807b04ca539c14080a9014a03cc74c83ab158614c445788b315962aac4688397050a0974371883711ea23ec47e8ec5239e1b1420f8aa3155e0614905453181e60a0415b875d0fb21f0c7ab885903951386a1d825287571f643ae88ab170e1f0c04d81ca85db0e5c82240f389aa2aac26784d3097e1f6415b875d04ca3a6429580f3113a22bc3da8acb05da41447fa8aa685db1b1436d86d1155e2acc3348591141a4f82079c4d515561f6415b875d050203cc561845709de13845598ac705da1efc3c5821309be283412942ed906e21546ad8aca81e73fd413284cf09a61d7415b8e990a56135455584bf0fb20a0455383ab158e1e2c24e84df0a6203cc03c82e905da222c5ed893b0a662b2a079c4d51556134c25f807304a634ec10980f3159641446d986c50db619cc9358aae8a6349b451f8bdb155e395c56543ab89aa2aac2ca875d056e3a6426784bf044e02a405283ab153e0944124807901f6155c14285f904ba04442984557871a3dd2298c4d51556133c3ae922f01e620dc47a8acb02ea473c06d88eb155d0eae26a8aab0b2a12fc3ae82b7044e02a4052839d050a17e412e922f01e620dc66c8aca856f0adc54f83ab158611661ce805700fe016403e805500f6401ca1282350fa241121d5c3ab07bb13bc56343ab80ae01fc02c807d00aa01ec13283ab29cd0f1e3ee80a5014e3eec5118a9714262a9a1d5c07f00fa01ec02c80551c124eea15bc265056e2b1c80382da856f0eac15b80dd014a029c0a18a9708260e941b743ab871a104c1b742b7856e365c56342b784ca015c03f805900fa015403d94e7104a0f72132c0a9014a1f7c1d583c71cd62b0c22c889d113e22bc4598acb15560e5c8228227109a0a2c12e848f097e1d9475d8aaf09a6133c29882b708ca2a9c1328533a0a21b445594531a7a6516c50e4465814a029c06e80f702862a5a132c2250576099222cc7df07560f1c7358ac30eca02a4052884d0f7e09741cb828a889b2acca1989e90d8a19cc33c8689155e2a9c2d5890b18f50f1e22683c7158511363ef83ab0eca0a0405280a70fa22adc5e78e9905ae0d849898aab152e0e84205c11b02810f1e73583ab87560f1c1eed007156d0f1e3f28a9f05021dc41e388ab15861f441ce90f0878f1f7c3b282810dce3afc24f43ab850229c43f2434b8eca213440d88810a860c3e20b85c285d712ac2f242b7814e037408290f5152d056e5c193bf2ac5023e0ad808f02f20adc45088a30ebe1db45b782eb018e2e04852890f1652001458a8099012a147c9f485e7093a33aa175c00902b62ca40bc82b7167600143a38b15074623747a882eb2472386450542eb82b62ca40638b81056e1d7c5b78b3b000a2c543b28013114605e446e8f5116ca48e43dd86c5283e1c6c2be92be856f0adc0ad82c785d62ca215bc179011e243c0ad88dd056e23ac163824b2022147c959829100f203ec0be866b036e1b140f281f916ca48e438e42c7856e05e41d180c7291a0cbc14d8299058e103ca28827e858f05e415b83a3011e243c0ad92550a3e4acc148834b06ed0ade0bc83a3011e243c0638241291a0cbc14c821b1042147c959829125e2443c1a542659c0e36ea0bcc15b16520bac1328765109a206c28f881d178a023c487815b069205e40399021056e23ac00c8de7244a1b140ef86f1283e036c18780f7284505e61328765109a206c28f881d011e243c0ad93330aa60b1c1a5884d0eca4ccc40d851f2566243c1a48bc502f2476c475817d06e206dc33580db074a07e4091927b230d0b1e9598d51020e4c6425c8ac084cb023c0ad8b29018e004c0028b1504ca0eac2d583c70a3e412416343c7921e01e49598d51020e4c640bc91db097209521d5c265011e243c063815b16522bfc5bb8005162a0d24009834b07560b1c28f852500f24acc0bc92e523b63854193817d06e2220c23281b6858f243c1a48c9723b6385492a881f0ebe0b1c1828ac11502220c22c93188757031c5c08a5515262b2c45088eb0b62476c5a5817900ea4ccc41b829e82f301e4959817903de06da1a5cb3b011e056c46e80dd0696164c47585c923b648e44a386f1073707d43e0434b81ba243c824851f0a4a01e435e80fb0cd6476c04d839a84cb031c0ad8b2916ee001458a8013011e243c46e82d100ee0cb4959826517d22cec47583610696037482480cd0a4a19ac362839b10a6220c44289470afa2d9491c871a87372cec00c941f0de22d2c91c8da08697023c487815b16522dbc3a480c717022bfc3e78005162a002498c82270f020cec8d2834a86c31d7ca8d42658b5601dc57f890f16524acc1a4915f15ce0cec1338e6317d2025431085e2811f056c13286990d4a49fc350808f061f2ca4063829b0eca213445e881d263e40844a492b30812025498c408f84ca49fc16886a1011e2dbc06380090ce6056c5948b7700260c3c57f834b818e2e0452a8a9315960cec13393eb11ca4c9c7458421084620bc1f9856317750c3e19682eb25660e8c125910f28a2557a175c00516290a461a4809884cb023c5b780c717020024852867302b62ca446e8a5515262b2c59d88e51b6220bc41883e907e62ee46b089d113c209945b28e05245a0d2469782910eea128419089e503fe4ef470c8595054a079416b8b7704c2))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc0f7913b28810ece4a381f91112271420542b7909a02a454d87e10126097413288af11662b2c5558fe507ba2a8c559832f128e27bc95190190a2102960528aa7056e02a454d87ed01260cbc4a38d3f0766119456592931d5a43847098855087209fc109887088cb0adc0528aa701522a6c3f68947065e34fc1d98ac71192251c0548a9b065e024c7568c05111620dc709887917422a8a1d9c41719fd029615b80a915361fb4049825d04ca0294053832f128e34fc1d98fe51546390c9518a9f2032284c54b43b3856e02a454d87ed128e0cbc69f8f5514ca2b1c5138a3701ba0fa46949019153e03ac54b42b7956602a454d87ed014e02ac15b893d158e0ecc1ee8aa71556174c31084b9171249d483c85e50ec61d84339940f19061c7a226c621097231ac79143b38d1227a215bcab301522a6c197844d158e11941ee8aab0fda024c6028ead21c2222c70982b70a2a0ecc44d87b70f1a090c13f451591423f742da42b7a5f2507c8128acb155e0fa415b43b39a4e349495992a3153e0ecc551446587ba2aac0548a9b0fda024c12e82651106438444585490f2a090c1278f9d0b6a09fc54f86c50f7222cc1998e2e889b02a454d87ed23e239cc396440b8b1200620a0c6ab2235037e47f890111223c2a049c09301522a6c06f8abb02822acc1ee8aab187e4bf426a88a10eca1da43b388f510aa145489d8acb20e618748c48aa28283251c02b807f00b201f402a807b01522a6c06f8abb0fce024c37394e7089a2b2c4688265014a029c232883706462a5c47d840b02821b145558111219d11960548a9b01be2aec2c887e7110111362c887e7125e21547408bc0877b24bc82a8e8310b633ba0a1cc6b20f1037e13280a91536029405380ab06462a5c06f8ac7127a35046628aa71566050c39180eb0ce6331c54f40df81522a6c1918a9701be2a8c13280a5014e0ef454f94c701522a6c1918a970126029c055844d15661c84391840b0d8a19e43448aab155e33dc553444d91ba02a454d89471f1220dc54b8265014a029c2058143155603ac3138ccb224a2a9c92c8acb0ba623ec362920e86470cbc19143bd81522a6c19787f901be2a8c04982651c860ff41d18345053209040de8f51089a1dac232837081bf02a454d80a70156155c56387f9077a00144a38931153e2acc5658721084a1b2c39186c51e3a2abc3398689157e037c55343bd81522a6c1978005153e0ef40de8ead106e213c7628aca8aaf24f42e1841701522a6c3fc8bd6850b1fcc127836f1146342c1a4409380fe01f403d805900aa015c1428557157a024c5658f550a632a8c46d88b115561674057833b01522a6c2738899157e1d2455b87f30c09024e1428aa300f601f402b807f00aa01642ab8abd01262a9c21288d5067609940548a9b1d8a3e1441b879f1f122264559859713d22abc3448ef1158d024e0548a9b084a1fe446a833b113e01fc03e807b00b2015402b84ab284a1d241978d4111322b1c0498ec5153e20dc75080988a23102c54b4285850a107c21a8acb0a222b1c94c8ef115662abc3658f9c86470eb470b4285850a155c03d807d00ae01fc02a8059157a0c8c55588b11596227c44e8f1d157e14445638a65254a2acca198c850d8a2724557451181522a6c2988eb3156620dc7c44323916e02a454d85eb116a23cc7aa851114ca102c54b80510646190468e8a9f0222198a2abc8b315564a140548a9b0fce102c0678a968a67255c5634531913601fc03e807b00b2015402b8f9d0d8a0eac55588b3116227a455e8acb0cf21a2478e8eb3155e2a9c55f88371c1d12ae3f99274880f05ec03c428580fe01f403d805900aa015c2558acb1eaa22c44578aab157a102c54b8511080e0a14563451195661b1ca1942858b3a02a454d807f00fa01ec02c805500ae233428894250e920a1444c8ab306fa1fe46ba896e8a23226c0548a9b00921fcc553878b0cfe2fc2205c265014a029c20544ab916e029c055845915661c844f486c507561b2c3398aab155e22cc009889d0cd219ac0c2889b01522a6c2558ab719b61e2c126948a895701fc03e807b00b2015402b8ef1040653ac563445981523d4454d43dd87563e721e3c94718090eae36386d11ea90bee46888fe84cb09941c98a9e856f232462c42858cf227a2132c26507322a5a132c0a9008e2a6a12bc8c9128e0cbc47e88fb083e31e49bc81f51c2a0bec10bc7ed1a7d03ce36294d08153085c561839700f601f402b807f00aa01640798abd042e2b0c3e780a8842f085c54f807b00fa015c03f805500b203cc55e85bb25562a5c1c785111555085e05380ab0fea4bdc955841d15662aac56586d10e4102a605480a5299903ce1328a9f01e60a041428ac3056e116410b8256856f099454f8285158603cc44f88a305021f5415b82170f16094c25682e9069a2a8c9a691811596137c6308082856f099422c8a9e850b0a141328a9f09de2b1c1e38ab3128629f454b80f3113e39ec7d88aab2a4a2a9a132c265235a2b1a132c2b704ca0a1402b807f00b201f402a807b29ce4114113900727750bb625585de856f03cc14087c9179d0a161cb8ac312860e5c7d48ac281e703cc1428ac3056e089c02b805900f601f403f8055284a1f44176428584ca015c02c807b00fa01fc02a80f3284a015c03f805900fa015403d94e7104a) (ReplayFast.packedGroup 6 0x3fd47a88a6308162a2c01f803b14fe1f44145831b08ba2a3c2058a8b059e2a0c0de87df109a3a92299ced5003114561a4922888bb350401e40ad807a0b3c7fa8a82807b0b3c54180ad14fe11745498a6f007e00f479e82d7150e2094547893d225631c453540ad807a1174549803f225629ac0568a630a2a390c2994515815a298c22e8a9308162a2c01f803d22560e4c5358e4314cd14461c98a66815b14443e4840b15161f4453f8623050229bc0568a5f059e2a0c3ae8e99007600f479e813f0a2a22cc26a900b01ba299c3e18859179e072c9e940ad859e2a0c14085110f92102c54587d114fe14c45338623015914c63ae8bcf0a61188e2058397151514c674c951b262514462058a8b072e144228ac03b007a441a288c03b007e0a2422e8a93007a44ac400838714ce0cc41138a6b07fa00ec01e8375227a144222ec45d14e60b3c541851514fe1d742b0451594de102c545853114c60e5c28a80af14ee165c01f803b0fa23634144453188ba29cc537840b15160b3c541803b007a14c4533812514be0e4c883455789aa1f9c5c88b9e8a630b3c5418531093a37ec53f845d14e61f9c9818a87184a2094547453194de145405790c914ed04963f384d50c5e049228ac0af14ee19cc33a867f14f62ef4547445d8a6229ba205c45d14f6102c0208a7288bb0b3c5418a2308161452020c03d008217ec72c86d108b91526412884688bb31f4549440b859e43b454142cf8a9211742058a730aae188c53f87cd059e298a311c40b14e6152422e900e8aaf102c539854908ba48dc3a4900f14fd1526545845d081629cc2a48a930c46297c2dc8a870ea219143258a63075a11742058a73007e00f4056838714ce0cec2ab8a6a8c971f3c91b46458c8a0e5c5314645881629cc22e85b90726299c61285db05b62a3a311ca8b081629cc22e8549152616e45438751073222c401f803d0c4619140d08e83239629aa322c5491526117401f8041123a20dc3d546298e0e5282311c03f007a107c1c445b99162213c7b080431231155e45883fd068a545493981a08a93188c52f83990aae16e453f803f0082152465f8a868a931d7c36485488c47188c1c9839714ce011c53146238c46155e2ab8a628c47010401f8e8b14fe00f440085db14cd17062c892b48b73010401f8e8a8aaf1f3c22e803f007601041458cdf0f520c6c53f883720691526533839f007e00ec01e80411d1629fc65f813f150e03ac3af8e3514dd11762e0803f0082117466f8a7e88bb17042ab8a67007e00ec2ed8a630fd61524113825108ba16e425684b7069201e4914838d051116e64988a930b82010471c8a9d150d11762ab8a670b820104959845d0b1a3a6444287471b5d15262ab8a670b72155c53385c10f2a12b41a4836f071a15222edc3a3050a1fb412785b88b83155c533894315161f243e787cb14c629fc12783a3050a16e665b92b28a9300fc01e85488adb1884851451181ba14422abc94315160e4c0564549a4f248da299c0ad14cd14c62f58f3c8a2b3cf4537446580aa233433c88e50c9e194c17085350326479222cd0c51b65102e205803d008202bc549845914f61b442fd4459807a010422c8db714dd116622c8a8b007e010486d8e8b14fd116622c879708ca3eec6ab86dd071a3d0406e803b007a144609f8a5e899725046ab86990c6a16446bf8e9488cb02bc5498a7b0da200f402085fa88b311643fa8a8a88b31e5c45b8013081729dc2ce90e487bb22843b1876127250ece3ec875d1166135461e87c309fa34ac109856d0b6a2f4a1d5c33d2a3d0d2e3ef8d2d0612328215bc437113a506a132c0551b8604748fd88ff01420df487c4203962e2c9c51b8b1a83df3c6c46d8b5681573e8458440a9858a0af40c081770a3a01e2052c4ef127a308c58880a511d100c647388e90062105c3f685470995029649e84ef015202945b540a98ebe4fc2052c4ef082e163405480a5170102a620a8417080624f442791c718164aea052c0a509de24f464e8b371de2024c2cb84031b222c92053c8d51131029649e84ef0e921d2c5b98b790fbe0d2a049c4ef16a901fe3488f9880fb046c1c38389112e07346d6407b80aa00a4866804e80b30154014803b1775015602a8aab014e02ac22c8ab307561c8202ac0a91536015462f8ac280af22bc1de405583de024c299805700b201ec03e807f00aa0294a1281ef29d5024e02b805900f601f403f8055014a5094a73874b012609741328aa3134e0cec7f288991eaa165c5538d4129a907be132805700b201ec03e807f00aa0294a12809304ba07bc55e9327106e080c5518fe51f0a2b2c7aa841f126214c448c420380ae016403d807d00fe01540529425012609740f78abd264e20dc1018f5d0625080e02b805900f601f403f8055014a5094049825d03de2af499388371eba09fc8b48d0f1596255c56388c900ae016403d807d00fe0154052942504ca024c12e81ef157a4c9c41b8f5d04fe026c04f9001056e0fa41fe881d11ca2a7c4508673103e080c19991bd155e3b0451b8aa6856f015c02c807b00fa01fc02a80a5284a024c12e81ef157a4c9c41b90011d5d07be15b809304ba09940f78aa31fca3e14565841f126232820f7c0a915361f841978a1d1bf221343b2809304e609d491592a300f20ecc55983dd155601ac96a834d02f6)) (q (ReplayFast.packedGroup 6 0x17942f488a10a8e40448918105074a18ec2058d190c8a4acc25a85e501fe48f42f488a106e6520c2a390110ce6164c1f480e7067608ca073c89911ca554a004c45d001218ec0c4840f0c89002602a803b08ba04c401e8047074a04cc004849502f23f84169943124023a4c073919d22b211f45978b390da2356c347868d107e19dc373447d80aa00ec8ce8e931f6647ec2ca8ca90eb21d444ad8e3113aa1af44a840e7a40250c47f08897195e11f459780e716c511f644b86d119620df42fb40e780aa00ec19f833d112e3a4c099835119521a24349847d08560df47308b990bf225ec07780e68a73015401d833f067a225414f8aad102111f602a803b067e225c45b804702660d4447e88410cee412c190897b0a6203bc38c85ca85a73f84303847d067614e4119c3e907fa2394593417982f20fa495983fd0a3e4b9c119860711ca425c23e4233a5ce19cca2a833b084a0bf41e186c502d219b20bcc64d02f22cac5978b390c0e1b4476d88c911fe515420f83451796500c82183e117be061c2c084a914f105e601d80550a7250c42ca81791122232411992e726be1a1c3458ee123be0b4c73086e7958a2eaa169c34517961544746801903ca0c120bcc64d0a720b4c06e817906e10b4e45b943123f63a4c65485950b96127429e86e706620ceca2a8bcb0e4a0b4c38c472585e210ac050801911fa1b142928837180e2f7a38cc05500760cfc19e8e3117320eac07384a12a7d1b9e02a803b23f63a4c6548595233a3ecc5d28e6112b62e644e389d5094e414c3a486bd823a442a326c6730c0e14e6a6d847d111e4b9c2e4834513fd11f601d80551186467423e8b3f16c628f48fd92cb11ca4ffc99b447d80aa00ec8ce88c3205e39847188b99138e261c23e8a3515de14e42cd904d0242521a29cc5c723262e94934447d80aa00ec8ce88c3205e39844e38fb322ee16546548db30da211f429c8265094d181e5958b2f16723b8436888c90c951256778845c8013011c0998ef1001105e61bb834518020d22004c05516962cec5b28a5524722e0c6d9817900122df452b93ff037e0b8429f8bb91f722784152445d826204cc7c3845d092a181c5ac85c30e69181e09991ad0076052c7c3925910ea23fc050842d0c9a2d5c5a48b3916c6445c65792b10c0e0644562464d80aa00ec3258b2f169a28f4a10464b8076028472891c883772c6c58b81bb163912561f483fd082621d4a348ecf16925034941445d874a18ec0829483081619141b98d1907d24acc92c84b50bca17a445086730a8e3a6480893a705fa4e521b2c63b0c890a5e55a8703052e4762098c94702610b2e02a8ca90c9508965a48da1167104c61d286bd0e321b9c2c5872508ba19347fd85470c8207ec98e874300ee04c484784fd196639bc38a8161044a213424a8f4d00464952112c36506da0b2c7c784cf0f621ee411280f682631c941d2864d0d7a1c64373858b1ff61aac0fd86410e861b142a3867300ee496402387df0fd61ce439680dd02c2077c69c813124851ce695d8e1510e607842384725874a193438c86e70b1607ec32087431ff61aac03b86bd008e22dc1fe846d086600642bc8f09110222d43f587248e5b1cb46d08b3b16663b5c59a472d96962d0c76b8b448e4b0ff41d2913d04aa37447974719927e308a373c6412566191435e81fb074a16448f5845d0bfe0d1498946bd8d7a534236ec3c10792064c0e146bd874a1bb4378864d00310c162188ecb060a11a2326c5911181192e8c5928c8c8b102c8af403d872e00f2220c8c90881144612280f685d724cc0fd8c9522c50b3e1a488a50c760baa01ec047007a0d1457582cf15e6144431d862f15da2bbc87f864515fa309476d8afe8c8b0d2423a834515d60cc451280550d12233c2e391931572239429f82e113a5144601d8055008e00f41678af3144a04cc2058aed0a222bfc0578af1184a508457e4511808e0d145758edb05fa2bbc36283da859f0d241a288a5008e0e940fd864108162bb416783e925661044209836515fa05847fe8a3715e21a6c93242cf8b220d141d282cf08bb19040fd89472652230423680ad1d0e4e640f0871488170d2445282eb820a0baa167c511069102b62c893291182010637986f7003100f6023803d074a02b422e804115fa34641b780dd048a52f4023840a80831174167803d0081188e3b488b309aa33ec3e140418c8a1da40238af515da04cc31180af15fe232402082db232e3d3c87f8d7715d501060208aec8c8b011c57a8aed02662bdc94787490c4602bc57f88c9006e010401d805515ea02bc57f88c9144a239417082db23b63d3c0dc8aeb07e64b02311c05500762bb4512942115e1117605683a508ba0dc2288c64102e6164499483272909117607b80dd008e0b3c056803d074a0dbc560845d0817439c5788aed0816289c2e48af315fa19cc7d2445d9de22ed49c0440b95da2bc48738ab0859f02b41d2836f06e2092412880f7262606f63b08e98815b00f4023841315fa0ff457588cf07d22bb447280418ce61a24579803f83f64eda01ec047074a18ec082948322be346457583e925662bf446784b5138217a201dc40b151600ec01e83970732298c0238a5e807b00ec2058511151500ee01d80ad14e61174547840b15160b3c54182d7037900ee01d804114f500ee01e82cf1506) (ReplayFast.packedGroup 6 0x11f415f84bf0c36051c7268e551e55053631785eb0266049c4f3861b097e135415f41458b6a084c10a81ff114a227445085eb0266054c0a6814503c2279c236846910ee417440e847c828b07fc94083e50289054e2da81ff114a227445085eb026607c494083e5028a053615b81a0828b1c442b8857928ca208c23e410180120e9408088a50b6a0dbc1229312820305e4004862f074a059415a814503ae04040f887111efe05340a990590c3104060eb8145001205e415a862f074a0c140b086190202227c50b807905d20b941228469088e07840c582d30e210c160eb8145001205e40b282b5235a281435c862f008e0e9409387111efe15ac2bc814709fa0ddc18f8079060a06dc75b84ad28b10c7e1d28a0d06ed0b4e1f2939883af05148d6800902f2059415a8a050c5e011c1d283db052e500430d812706e20dbc9898101028e089c172825105d2075c281929108d20f9424e8d11087e4f7c73693710f024e820a2c00902f2059415a91ad0c5e00f402383a5097e135426684d105a60c7c0fb8079028a185c82c8511142d05160a292bd048a0dda18fc5eb074a04cc2238eb7057e0c7c093801908620c9c234431f82c2185c0809391142d0b4e1d287110c1a07c40f0816108d204049b942b5874a0ad40d08437064207dc03c831f05a50c860d08437074a24c423643059176095215ac8b10c5e38dc50f832082cb0024317816503ee07c403c82b5060a38dc190c4d10a650c160fb8079074a068418f843705a724c423542b5a35a07c40bc80090bd600f402383a502661f7c3f5832d056a11ac169871100320a5c21884bf057d0b4e2688eed052d0ad619687eb0fbe00f40048a050f9246b40bc925903e218bc02383a50266114c43782b5052e1b14388857105a60b9440f8e6d060a3b2c90c430586760bf44a9889885a70ddc50b81450c310ad643787eb0fbe17ac25f84d1057e00644f182b528110596004862f074a0b4c26684d109da111c0b28167024e040400c8079063e09141e7846885a71f240bc91ad00122814317803d008e0e9416983db1c6e500430d861302220dc41b793131136040417282e903ae11a423983e5083e21bc1c2881d28e90b4e1d281330d8a06240d084371e55062692c8f2b083e23fc39a8b5882f322dc19080090c5e46b40bc82d32566062424a85b1007a0e9422f8447097a00641828331113e18640888327232a11a2182c3a502f20b4c95980090c5e46b40c4849508be111c25e8019060a16c450285810d8a0c9c234841f062e12647668078893302bc76880731c0a252477d866f1a8a126496193408b03125495985b1074a0dc498993b126ed12f63178a050dfa0f6ca48931288bf002431791ad015e05e416992b30312125450285eb007a011c1d28133004607fc1a38eb70c4612f427e845f23b611f224ac1270e02186a23eced12522486405f937088bf2f2c182943e831302bc004862f0bd600f402383a5026622dc25f84d5099a004c1a484471d6e0afc5e58188857f3b4415f42d382f246b4169444781ee4af40b042d380ee00242d8862f074a22dc190858d05a60ff41a28bcb060a0624a0f84fd0a9a522a169c047001216c445b832105aa02bc76882d285ab18bc4b984d514d245043b492bc85a7163445b8321015e002431785eb007a011c1d2813305a6058416a84fd097e1334a3582be85ab01d47fe80090b6215142a6866e85a7163445b83210b6202bc31785eb02660b4c15f84bf09fa15142a6904885a701dc74c84b701ce1e5215fc05500764a446fe81bb06763b1417e8425017e230c2b2800b1f7d06ee5908b1f0f5a2baa05fc05500760cec76282fd084a26cc8ce88c30aca3efc04680c3017e26c444c879107920b544064179a35a22dc0578009008e0e940fb81f1064206ec0bc84bf09aa1334268834900320c9c15f80f71d6e4a446fe82d30b1a476c442887d24310b4e9598079048a0dba15fc009099a0d241d2844703e200242688019064e13341a488b706420e942c68eb506e105e619081bb03e216c431783a502f20c9c15f858d0a0a05340a986191116117c82c42bf83ee16c43178a05074a4acc3618079057e0ddc82c82450c3205347fe92bd1ede140a15fc5b10c5e054c0a285030c32226ca8d8d1120910a5e31783db0c3605141b841bb83e216c40c481bb02f3507c00c858702f106ee1a283fd074a10c46f18ecb056a0b0c15f951906e2061c2c681531ba64c520c4c34507fa133426880190862378c76582bf030d05e62d8862f2802186c009814d0a09039e10c80f70ec20952004c009184a00f400480e7015e011c1d2813306a205e443a8131052e062420f8437087200641698b1b163a2c6436381ba85a700ec02a855102960cec7c2838504ba4a1493b91d70e0604741b98e6113be0b4c22ec0610817066415242d380aa00ec730897b158a03bc38e85c905a50dce131826d15ed062602a803b026602bc14b83e9126221d4236846b03ca07c4193801910b6247436281bb03121c745978b4d147a35ca098c931015e0e941fe8345190e10d40988ee303e2062c94082eb81ee0dc2169cb2d0d8e2cba14bc875040608cc928818884673c6c472418980aa00ec43a814b16ae2bf45a48a5116720a5c5b14179874a0baa098c3fd2399039e05783a50c760414a41840b06e6191468c92b3096a))) (q (q (ReplayFast.packedGroup 6 0x22a406884ef24b222b400a8f87018e08640d688fa8433005427785bb16c6388457241ad802a034427783a7090e18e443a88a924b237340d68837074e250c44f889b06de0b6c4dd8218835b0e9c3fa89431152031c44f889b1d32546c9598079035a11b420f8e7c90df0ecc19046b3802a2c242dd8e2115a118fe1e9899080732efc599402798962d0a00ac027128a00547e686b2802b0054013c5bb004e0a0445688ab00a618fc4a287f50b2242848d8886f1d2a15d42308742804f4bbc01c88bb16722c0c576804b004e3bba45dd2ef0072034445693c715d22bbc57e92711aa616ec567487982162e8a3d8c6530c9e0bf43d8487786ee0ada3ebc82f056d18d618f82b68073319c3eb86350fea00e23ebc5bb0fae497c31a9241065a014c437c9410fea16448d88ea50aee22fa436c8ad16822c143a488ad09de22a406892592482121457747d78c6a22b4455889d0bbe12743eb8b4316822c149208d5915dd1f5e2dd889d0c6a178c7c888ab1152031c06e886d0b3a49043eb8b0d14522b44574838982360e54133838707120cf419f842d085614cc2fc47d78b3a22ac3eb887715be046c43748778fae0ccc45480d109de4964437811b10e33eac56e486f866622a4063889f06ba0e144d983e9083e0f84777486d8c6a0344455889d169e2d4458392411bca2bc2433c6c523fd0eae08d8395071100ee01d83aa84cb00ec132405580aa2e6a408c05523c9203601d80552769202602a8fb88fef00ec02a94208f77015499540178076015400b47b98076015443647b780aa00ec960429d8076015414e415f80aa057a019c055007600ca14fc03b00aa0a7a1a7c05500760d3a3dac03b00aa45b2260c03b00aa13023d8c0551a190bde02a82f68f5b015450147ab8076015474446e980760154374479f80760154494478580aa346a3bfc05526791dd601d8d988e7300ec7d6473580aa4012396c0552a1d1a5e02a86968e4b01548e1471980aa00ec84e46e7807630b220dc03b08351af602a803b21f51a5602a803b1a8d19de01d80551ba919b602a803b2105193601d80551f85191601d917e8c7b00ec02a86768c4700ec02a89a48c330154946460d80aa4a2a305c03b00aa434a303c03b00aa3e522f6c03b1f9116ce01d80551b49160601d80551759158601d90c28a8700ec02a8d8e8a6701546aa451180aa450a281c03b209913b601d900c899700ec82944bd8076015481944a9807601547ea44998076015466a449580aa1a5202ec03b00aa017223ec03b1589117e01d80551811114e01d8bae888f00ec02a8fbe887f015401d8fd6802300ec00843d3807625521e7c03b12990ece01d895086ef00ec5db4343807601545cc432180760154718431f80aa00ec7304305807601544ad42eb807601544b4408d8076015404642e980aa2562172c05512d5019602a806485a701544b342bf80aa2ee215bc0551ac10ad602a803b13ed084e02a8be483af01545ce40d1915a22ac0688213296e075c15a931b0c6a3d04a4c8bfa856b084c45688ab056a1fdc26542b58b7622b445580d1296e075c44e944922aa014c8d842979c2a206a109c8ad1156034431c82b51152227c44e8297056e22f477792a30426178c5f18f910fea18f2109c213115a22ac0688639056a0a5c45482b7117a3bbc951889f1796410c21880190a4a226c8ea42b7915a22ac97180d0856b22743508cbc852f22ac456834301a10866560881c842722b445580d118ce0b6c277801b115a22ac45480c726be4efc47d4203874e121a0d5c9430fea0e9c45480c71192227c44d8e992a364acc03c88ff27fa06ac91d41ef8af21c520ebc69901a106f61fe89e683771df42a39342831319049034179a4be17b4930416186762c920a9c7f909f905165c082fd164902de3b387692275007e00f8ec51639007e7158ec5163500261d28009007a007a056cd11103500f631780ac803f00243178a05007a011c8d68179003e0fa495983fd0a5e05143b884b7076602dc0a3c1ef25b502de01d887511ca2d5c5288b3916c62c9c5ba92b10b2e0cec64888990b8e051c3aa80b71f5905161f4862f028a13543ef82d705aa448c450856120ba20dc47a8127282e186a0a2c8750466080c5ab8b3916ea2db419d8144828f08cc1c38afd04ce2dd20a2c59711b63eaa00fc009074a051400f84cd02c1040649890b4803f0e940a28a1706ee007c08080090c5e18640a3815302c30d241b74153895213fc2a189eb06dd05160808077008e0e940a28255037a05361a482ea828b089c00f8101001228148d68179008e0e941a38249042a084c10c8145029a25c40a9860b114d054e94886c50c5e04cc0a9925902c206ec0c4858d2ac106ee2c684fc82c312742a288211cda4dc43c0945f11f5054e75e81a0829b0d1ca094145868e0e941b88219042a09241a3801f001228ac8d6834703fe008c00f810100ea05e40048a050bd600f402383a502663cbc0a688b325020f940a982bf097e0a5a00fc10100ea05e48d68009140a17ac01e8047074a04cc4508593113a22942da85b306de0dc41248215028a007c0f88297250212fc26a84d107ca006415f8437123e06ec43383d2803f085403a816102ca10e409389e7003e078a0b2c931226e14ca0b0c213042a07fc03a814d25020f940a984d525d5054e31785eb0266) (ReplayFast.packedGroup 6 0x245c45e8eef0906423400a8c02890702bc06386c512b2245c2d588bd1dde4d7441c8825269e006c47e841f002a40c448d9009069a12cc241491b9146246a4acc9150d8a28649fd8f8692ab0394076887689130054244491b8ec2061c609491796be2d1436886c7018e02bc00e44899236245c21e885b0911254661885328ab710e42ad4911909e2a544888916929b3f147c58b2882c703e495e8162928336a445984d50e022a1249dc895066e0ce43c0801107d524d625c83dd1c6924a61ce8e2891c322842f1460981fe178a269c27f2002214c40e42ff89a6161c2824093a4b2448c7f688e122d24daa00ec2ff169a4bbc3048b57003a3bbc4858093182e2c1a304c2ff14ca2d3200ec01d25460bfc5a6860908aa42821c7c23506660e3c1ad46098b1e25143fa888a803b182400e89290862532a00ec2ff169a25043048e15109a10cc0fa8b5108de0c6c00e492985fe2d344a084fb063600745a887dd29e9007600e8b0712162bc41c782ff169a24a40498b4f046a45f227dd3a30b12163c27d8018874f01dc19682bd26864dea00ec09312160bfc5a68345002a0e9c1fe8e9b28da333c00e46098c12024c6f4492992162bc40498b4f0f9a115c5a8460985fe18245a6491f8d1e18d217fc2ff165a245600a8fb085ff13bc9558b3d0e2e16f443a891505fe2c1a48ac0150fea3112485c01517e5024e4a18092916f29c486e47e9863e0dfa049c015116e024c3f48c45160e45c400a8c211f6a403c596887515b2354c59e49099b8216d2470c8dd24b210d478d48cf868a46aa460c09f01361372081c8971122040a45fc395172d22ee82e8da918a21f7c42b902a915b1f7ca7a4071875e01c2455cc3b064122a62ba926690db01944e6480383c243ca171c2e30a251fc607f85e68cbf16a485f45d9868e3aaa2b0c0950bc513960828ca5247a03fa244c01509ba006468f8fca85c726fc1a14269849a303a12dd11d110908c60839061258601e210ec8a1171603fa0eac75f20221e4a0acc1df18c505263b0876301ed04be11883f5234d0426120822881af422c6f140d1913e228c2678f56802703440118013273e061404d85ab015e10cc2449253113e035c6a1812f0ce61a8c08481e503a218740a4415196f20e4c587414985b64d7c38e8b62821310cc401818501ae350c350865b294e0b8c244809d0b5619c46a283ff01a2008c04d9253113e228c0f184690292042431080d4829305440a485e481af1224219880301a2008c0c285ab03aa087464b8c390a36179c2ef80d72546196c03982e320da0564234421d815e0344011848903aa10cc0c2809b24a6227c19888a31006004c2d586a324fe1a94350865d07fe196c17189c509ca096c10e8e5304d113962ec849b2aa213ac2728f8f110914ae41382f684b70754234838d03be16ac29589432a22096ca4685e501ba0b6c66e8b128a57250c05785ab04d23a1416d8b7f23f25422244c43301a206142d58527192e497493f8487857a196a0eecb8116de4c9c5bb40d1830a0344a53834d08664542068c0d1069a16ac0f081df0cbe121c64b40d18b560d3404e848903c2197c64b852b00ea0614839931b0bce177c401863b20c5004e0c285ab01a2004c0ee834d048e45441f3889b24fe529c64b81df090e41cc10a9516890f06141f091510a3e183c4f8807883bb07745da890f057a49fa0eec4b30ec2008c0688013030a026c92983450f164cd4a4940d78046026c2d5927f0592325c8cc851b254503460c2809b0b56034481880d724fe529c64b81e103ba179c123851b0a4e01e416481b12331091e818924b20e507762d584b324964c6a06bc0d1030a16ac06b84b3069a492c85b915081af16ac0689031030a035c8a888a3068a1e2c3f8949281af16ac0f087e9090d004e0f085ab0ac2035c24380130ac238b406bc18503c2529c0ee85ab01ae12cc1a6824701b515860c281e11a8616ac2ee93d1090f02743c58e390ec21222242c8eb030e19ba22ccab906ff20b441582b684332d845a393510d8e02bc5aa42039f1a50e457d41ada57a185a0d5c2492279043644a8397053e158477f832082070dfc2fc40158b7622b4081810d160a0e9c2778b4911520054068860324b23e1c45581ad0c72052c59581ab004e282a0d6c8ad020604341018b04821b040c4568ad7002a2cfc06888ab16862cf41a890131656319c31c886c820713bc08182192a0a00542778e2116c5040e22c8639035a22a406884850666031c10c859d1762040c2779259113e04348348eef11ca0fa41e2410d835a22a40688485066608642ce845909de49647d5801518ce2d6a081c487090a11640d682190b3a0ccc45480d109de496400a889d113619cc7a486790bc6177c56d81031f562d6c08684bb1a0e03e4359c2bb00f1121e10c88a901a222b400a8f871c19121610c859d1152034445680151f0e36b445585bb15bd116600a80d109de21d40d682190b3a0ccc1a888a924b222b406388ab0fea16ec53a90691dde24d45d88fd30e9211646a98b31166a012c6b54459802a0344277887515aa2b8422c8adc843306b406884ef002a086443a8b2d05ff354c2dd8ad8843306b427780d1115222ac5a892590c72319c5a787492482121457841ad81a206b458383a705fe005406881ad165a22b44548f870b7636fc56c41ad8d66)) (q (ReplayFast.packedGroup 6 0x2bc2119c689046513a600e8b5509d2011c1cc8ad88f371d2401b87b689d300745aa8393160d117e19790d48703093c4a486c885632d644978970841b067439242078a760afa049c0931e3504f63aa83b280db2d441998f05003a2d545ac88dd24b20ccc8ce930b12c616f451c898904d601b41a1820717a2117a036c989027a28e400e8b5516b2237492c82b115e20ccc8ce930b12c600dc7248cb9112608345a6841f00da467c56c413d84d6097451c801d16aa2d6446e925905622bc4985833312c616f43cd87991d66226419183810c1a13b44638ad9027a39242744989947200745aa8b5911ba49641588af1066646749858963100226247248f51169926262de831f06860bac15b820713124b2c5e8853f1cba0482158c333233a4c2c4b180050b7a1f3c09782671bee15741a189ab040e0ac45e8923108bd26965328b5692a72d3c0578b6e924b07346e145f3919232bc9658634841b23241c0820d11fe32e418f84bd056e4b2c35e4283866623248ce889920b6258c1c3838500da2b5c96585f90a22370a036c33301d631b42e4813f050601b206ccff5167624942f98e1901b117ce2f987d90eba22cc80584d50b621f0c18a941f270a187206ccae71696046c58a80eb018e2e04a5d87970f66242ca80916f0bf207341908c3b01b21322492cb151fea2b9c0638b8129762d644a98925134a2d2ca808a651f0d26963ec8ff516760ccc3ae88b3201613543e1825d062a0e1c0888d4f0cea2d9496290ce924b3fd459d8b1512a62b9c0758b3b170624942e4478f8d8a3e1c93f9094896b1d8c3c7424384861f6c88f40fd81fe177c2f184b501fa01e22b0c0ff0ac1267e95b864a81a30cbc4268a1d0132034414841d3865e11ac6398ead03a623d24cac8d70cf23f9c060497f915e48ba4bdc2d705b5114e4648e510e362394229853b0c3125ce449874711ed24d631d8934887710f421d801910b625ec5f6857112e6207a4bdc89b103a25ce1e688e892e322c489b8e8300320684a7c496f966e06462cb84e68003003400081908d0714fc4084207840e1a0c33f8a31057d081e51c8b2d0d220afa049c8dd24b23d2c497884f012501b634986910b960d7c1ae8779040e0fd403682d292d70e7c0758dc519e60d8c19b837707ea0ada146ce151102444c27580790a3215ea014c029005a0a324a4c149260d250e21b8439128600642279292928710dc21c80190b12216c743892f0e8225249e48942929310dc21c8019088650aa4a1c4370872006442d8589125e3a1c3a0914b16ea10d4590892b16e6250c57b8c73065e406458683931429251644f899a928724ac5b98397166610dc21c80190b1224bc74387430e82216c21a8b21015e2d44443936908861cdc5ba8943161a289c06e90591335250e1a886411429246e19689c492170ccc89a48c58b2218cc8e38e87285a1d0c19681f511734a4c00c487186662e9233ec7eb097218cc2c8867d0a0e0934029467d8fd612e4319859124be050c7e040138026476c70a894901f1170e285867d0c9d152e45c85c3106e23cc2098417080647f42a586b12986369c825832f281521b619790188ff73f9412f80be8f43188499d46f3928e237a2e6c7a11ee5145e58780eb15c1127e3b4876701ee4462010c0212579115647a88c50031019e03383d3802a45d213ecdcb07a61bcc13e43d38fea164422b8dcb0a2e15d474a427d8dee2eca13dc27b04fa0c547ae40ef81de0f4c4c04071805e00ac2e6406780e233e4033407180e239fc033407180e2397c033419190da129a038c02500e206446df8b04832301c403380af003a404c4b740718322019c057801d119a165c56f8ad1066621c422a807100cd1156568819115be019c057801d119a165c8ee8add08aa1d444b88ae088ab02bc00e859717de2b420c8c4550fba0644033445580ce02bc00e896f0b2e1a2469b85c68323127c16d417790620ada069c0b9032205c2033c4550b7a1fec6ab92ab0e1625bc48587f5018e007436588dd260a005462289430b7622f477788fb11fe20dc20f8883065a0c9c51b83e91102034c2c6858708c2019c00c40d385b63784440858d0b0e01e400c817703c60f8409680d288ab25bc3fd87f5018e16f46ab801d11ba4c1400a8945188a250c48d896b1dde1b2c47d88ff106e107c441832d064e1154775950711011fee4b987e31216005473588bd1dde1fec16d49738fc6031c46e85bd260a00543ae89452556009447d88371dce1ef2142c2851bf612dc9594971815e486a24fc01523e6127a4b7d2ab0b762cfc2de8e67004a36b456d496b802a250c813496988560d0a4b3c4ef083b107448a8967167216ec4a18ae5205a2d2422b935f1b7d259e00a91750fea00544b38c451625259e48a8d5710ea2ce400e85971a9e54124adc18107c125663228780928b00546604639802a25148b9441d925602bc72f8ae5238218b431c8b4910ea107459c449f8eca217c3df881d061b0c3424f441d8fea354c20e8b12891b026c21e925289131d84246878a89070d1c61540258906256424488f31f0e00940878e6b1dde0b6c48dc943002a31fc45e44899286120c00a86c5018e02bc2448fef1dde246c7278def0155246e4ac82da8907256400a8483122f393c16d448392b20b6c2418f87125a3082241c01517e602bc06385ab12b2) (q (ReplayFast.packedGroup 6 0x7be10d8a94837700745aa8033169a392451c8831000a3c0c58d87b70dae500a0d3c21b152a1db4011801d16aa0f5c58d82c51bc2183c1f481a703de06ec03b82ed19ca2c1c11391a687af2d641eb84d79a822d5a1ebc01d16aa04145a8876d000a2c1c364944d15e1088641887b68437086c6f0860f03b6069c940421b843620dc362884f0ad22d6210dc10516a21db401180331eba207458d821504360f5c110870b120e135a110c6c51162088226bc397028e2c6c59e881b0ae214a419d91bd13ea1e4c4408b4f0ff234c457843d796361b14435822185fa2d6210dc76d1eb21db440e82210066086c8c6870a84373d7458d876d103a0cec10a881b237a21ac58d810516a21db45ab8147000a2c1c38787930b263eac5a7410589ae0f5c0c684d710be22bc3b6856f247e20748de854704363fd43df810509d617a21ebc4d710be1db41eb876e89af2d6426b8b1b0a3200745aa8033169a1db476d8b3d0ba622cc62488a68a3321f45ac4451867610941cb8033169a0bf436b82c1a33a1a52082c0dd0eda00745aa8b4f115e217c2288b1b067614645fe86c5103a086c16087c70f7e068425f8b3d0fce2bc44948b07020a17ea28cc85f115e1db48d7881d03c2086ca328dba88a3217c7ae444592463282221c1c912490db6204900685db422c25d879304920db43f840fd81fe0bb407e42698fe609a2203c0ff05da15821d3c5910fd62222158c01d16aa1f443e58af125fa2d4212bd25711fd07be9fb8d0681270c5c040c1e10af20062019c0330ce629945ab8f510b22251c0408b07000a2c6c04981ef24be0cb41ff888b0fd60e9c16d409394ca2d5c049859104ae20dca68864126921b1447d8b5883df2cb400e8b5515e20e742c88ad900a6231c6a785cf112e052c24e8dc50c4e141c11a87eb169d00ce2038b51088616444a38ffb14ca2d5c7a88af104ae0204583800516360ac401988c5027247fc0fa81ee80672b640408b07118e00ca158ca6516ae024c2c8894704ae20dc3139411056100ce00e8b55165a0204583839d04ae20dc51c8b3d029652e46d08a470d221a4c08a803312d5101e5328b57012616444a38257106e101a221c591128e29945ab80931ea22bc412b8837003a2d543e78b51080f215447a8b5903ea328c3a04217865e085a1b1c9b31466044c0eb431b8666467212bc081160e095c5328b5706c60c6c379840716a61d7c0028b1b1bc23abc40d8a7101520f841a68b950f25101e2038b5104ae0d8c18d86f315e229945ab894701022c1c00e8b55000a2c6c1948b59123a4dac8e3872f236d101e18d89470faa53d218dcb4f080e0d8c5328b57072e251c12b8081160e16447c48af1046a00144128b1b16a6110c5ac82f5105e20c4a13844508de0c6c14388810fbe113e1338b50888b00745aa8a6516ae024c1cb8081160e28e40fd81f515b2006479f8551057e4c2c1a14443928e2474a6f936a880f00745aa87d11f122bc21b1c59107d229945ab8093072e251c0408b070e2e28e444088870f920cbc57888e5000a2c6c951852f0fd62d3c11a883123c60d8c78987810b8a1252054c2c3057a02a400c85190ba2101a184c01d26162d5212bc01d16aa0204583839301022c1c1848b5704ae16241ac81ca84af095c9d1430988860c245ac91a9127e107c2018417088a25343588c930e81110e8d4858f082d0d6621889ae8613095c21c84371171095e2c8825706123a1c5ac86c50886114420f835916ae452c4784359812623fa12bc32f15e20cb4227844908a200745aa8081160e28e43a187410e6e19cc92f8b57165a024c12b8963101a22045a787d500d9095e21a81cb800a2c6a082c1051b2905ce3bb8b3c8103251c1cb801d16aa095c5ac835915e202045a887cf04ce072c37d86c50dea3a1c59e885d064e15ec0b9877795b2365476446fb923a2a5441b938b16a5072e20f84351f0a2c6a040c359128e095c5ac89a50eee215445789450df60c9c9b5844908860dbc0e580808df7095c5ac86fb138e1ddc42a8947134a307c44449c7928e16242c7801925663b5421b832728a50d6612b8b59128e0cbc4e3835916a1271e4a3825716b20cbc4d285db05b6213c4e3857b0b12010c4e049c784ae2d64197884f2745262600e8b550f9e1f445a883899fea2d3a12bc947134a024c1c4883711f623f476286c5083e2c6c1fe89c11312095a4e0c32f074611aa4c4c7c907fa0d144a389a511ba00745aa8af10f9e1f445a88b4f0012164447a875d1712014c0fa8e990f1a03d43a086c1049221a60bd83e084af0e244d2825710d22bc212bc3a304ad21a64d28093071220dc47d86c51d8a251c1a8859110d207d43a087430ce6189c31988e5167a2cb496582ca90d3385447a886887130e242c893a290d32d446fb8b528af74acc2c793a288c720bc15f4389865e2bc4193832d10d2251c2c883890082189c231874316a207e40fa8df700f200645a9851909a215ea1c4c01d16aa26941cb809300122b642c8832f15e2251c51c8b3d11021f7c3f58b51169e49241c44869928e1f24a7a45d5915e24cc2ea937d10d2266a4a2c8af126625142ea937d10d321a400c49718bb62bc24a4c8dd14722d3443a84528c6f03fc63285608c1309041b6860886cb07ec31b814125660d92274d30116a1095e41b8256872f00745aa84e9072e) (ReplayFast.packedGroup 6 0x1b600f8b070666059459e843500d22cb4036867314762d4c0828a951a1e213c362889b0bee48ac6ca80fd8c7603f2036c435126201a4596801f160e01b447283e9066628ec44c8b530e8e041442781a790363abc0548bd880db00cc1cb8165167a10d40348b2d11ba1e5c00f8b07169a28e444688912246041454a8d0f109e1b14460889b1b5a1c0c38d85f50bee207413f8ad906461554261811d05462bc43bf898924623604181853280d300cc1cb88dd003e2c1c5a68a390d1251740d381ef00da223c92c912300d217240b28435152a16cc59e86c506b61c0c38e83f5101101b60f78033169a007c5838689034e16f451c88e507ea06ec036814a83df00cc5a686890a7e4c5c036c165072e1e5c00f806d160d06ee44c85c90eaa1d4c4aa41a79122212c472415d8226188a00fc15d003e2d4c0d3884f02ca10d40f78b3d152a052c09886c51b5a2b620d3c15d07fa0edc0dd81a716a246b45ab8397003e2d4c1a88033169a28e45ac92591dfa3924119831f06860c8411e810529062b640f7883710a238547698359174639a40c08cfd08ea2bc41e7803b04ce4b820f7c01f16a604140ae81ef050a0ff444d881b103a159c29180a9012a2e8c9b49058847b2d5c0198b4d10ea086c47242338856266210dc2e11372277c22e83f882bb06ec5a891ad00662d3458d814704362d6477e8e4902b9086e58d833b235a2d5c0198b4d1572051c00f8a3902ca086c5968875029608cc98b919307e21a0a10dc165167a24c458d833b03de227c44d81bb16a20e5c00f8b53020a086c8af8ad91b2a2f1c1c3841f04ce2704578421b909e4acc207881d13ea35b20f7c1bb16a246b400f8b5300662d340f78b5924b23bf4724821b02ba2c6c1a283fd047a214470a835913ce378440a8ee8847b07bc5ac91ad00662d3492c8efd03762d44724815d1636086c00f8b53050a24240f78b59235a2d5c0198b4d24b23bf40dd8b511c92057458d828507fa086c00f8b5305621d7c3b5876d041e207c15e82ed012a21d411e88e485db0ff41a2837506e20e8c12a420f8eda1dac40c85710ade083c6ff42b1a8fe2c6a142c3fd003e2d4c1ac8de1119e2e8c16180a91c4a0604127c76b103505760dd8b51235a2d5c00e8b5500662d3451c8ab9289a08840ae423d803a2d540198b4d05c20d1451c8559169e20bc6f987b7063e06644ef82a484372d640dd8b51235a2d5c1cb835100662d3459e8f871ab63b6c4a48b1b29062b642e6817283df06ec5a891ad072e007c5a98a391a1e213c49881651636051c48c8b3d0676107c0218c1b0aa21dfa0ddc01f16a621340dd88af236624c439592b91c4906ee00f8b53109a1d943cb91ad00662d6492c84511636086c7c381ef2806107c0dd421b803e0b5c5a941bb919e2e8c058c0a91035007e05881a7003a2d5400f81bb127a0ac458d834706762b646ca839913662d648ca8ca0837700cc00f8b570162069c3e48b3d169a0bb43ae8ff5243a2cb2058c7fd016237a40588b4f0066007c3a58b3d0ffa2d341588b1b134e3b6c19d8b5911323d0c0a540b18066007c59e8b4d01622d5c10d8b1b1db606ea10dc0b105622d5a058c7710066007c59e87fd06a22d3451c83971e9620ac10d82810746390c1278b1b06762ae4416915905ca268411e80b10eb20964155814b04223f7c135906109d102c655c882d056e0cec3ba80b0843700745aa8033169a0e5c3fe8f4b1056007c59e8a3915e200246ca828504b2086c58d833b22b202c2142c89702960e1c7fa844e8437007c00e8b550012365456c8af100661ff47a58397167a2d343818d7b1b5a45bc7c38435119e0a8c186821b22b228ec89a88ab0991086e25f801d0ffa3d2c5aa8a39067e14e441b86e312a22d42058c703157220b43d5401fa35a2d5c058816516b2086c14288b30eba1f540198ca7106e215c42c87c3003e0ff41ac8c14850b0a148d68b5704362d442ed8df715e10f5e31e8ec482cb22c44988165232206820b2c931116247d40b24285816200745aa87c9034e22cc1428af10fa23cdc5a742858ffa069c8d68b5707460a1416d4347803a00245aa42b1927a31da0ddc41317b62d62058c3d7068e2d6405887fd037612fc1588a9d16a222cc42c922f1bd10ac60d388b310b248bc1588b4e87af0f5c20f834716b23c7426a8b5087af02c4193893d0066104c04d8ef511e10d1e25f84d516a2069c3a893610f46099c41b893113762bc2058c4bf09a213545a881a70ea22a743d18b59106e02c4498804312390bb65ab821b8ffa0b6a0ddc4d5034e2d4412e84bf26c1069e00e8b5516a21f2c3e7815d92e22d3a082c1bb10d606ec0d38105086a051a082cb570376069c3b682ed169e041410d8b1a820b0e5c00e8b550376069c20f810516a21db40ae833b160e4fac1c2834704922bc49048e3b1b290bb61cb801d16aa06ec0d3841f020a2d443b6874905da2c6c0ae8b07068e482459e833b10fe0e145788d95048238ea176c1bb034e1db410dc2c5268a219440e41bb834e107c5ac81bb1a822d5c9118eb283df00cc5a68cb1167906ee0828b51034e107c5ac8b1b07ae2d3c26b801d16aa00cc5a68a3911ba095c36b86d5157208820d3c10516a200cc5a6801d16aa28e40d38b4f1a822d5c0f78b5924b239240dd8b0704362c6c4188ef715721eda10dc2c5119d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10740338b330096069404d827903b22cac0878765003a005406387e30f7e20dc8e741d98eca00542da912f109a4ba20d2c4ef083a019c48a804b206e1d9400a801904f21f748cd40f789de107403389150096043c1a283fd1d364ff45608dff07be06f408581a50316076407b4257861a4bec1f1423d8a5246f42a385e6841716ac1ac95270a4a1a8493f867125460af404983e51146376a104cf1100f1081e7778b248403031c5c041ef8a1e142c43b40bf857e48ca005ccb9067602fc005844683ab41843c3947681cb224c8d0406d855e1b72008c01112d900ce019891880d3213c4918bdb0876246494d80339136302c40d401f86720eca00ec06916a201b400e91af16b1007600e8b5701ca3d2c00f8b07072e0c6c0198b4d003a2d5c00f8b0701ca3d2c7818a3916a620ac41682bf1dfa047e0e586d50685041636b91d111f50396019801d03aa21d45ab806916a20394418838881cb007c583801d16ae00cc1cb806916a201b40028b1b01ca49645ac8765109a206c0ea8875020a207418480a9206e238c5a6811f1e061ff451c82d3057e204462081ef06861a542a88cd1083e38940f28ded03c608d4117811104de20020f7c01f160e00745ab803300d22d4403680051636039492c8b5901420b5c7c341d5823e01a45a8806d003e2c1c00e8b5700660e5c0028b1b01ca2d3492c8f0316b228e495b88e5205e0b8415f831b0685047e0348b5100da007c583801d16ae00cc0028b1b01ca21343b28b4d0a5e1a344178b4f0a761f5440d871b247e3e1c45987bc81cb10d45fe406d803a2d5c0348b51003e2c1c03680e516b101b601988f30e16007492b806d03721b145ab801f160e2d3451c811f16a6072e15a88fa823f01a416b8b5080db1b14019801d00da2d6492c87110aa2047c5a78069006600745ab801f160e2d3451c825711f60c0c418882f1e060b945038548823f00cc03687110af2047c0348b5109b622cc653406d803a2d5c00f8b07000a01a40368b50823f00cc00e8b5700d22d4400f8b070e160396002806d9e3e2c6a00ec06916a2039400e8b3d023e01b20c0ca71200d047e8c781a0803b00cc07285eb0e16249c0348b51003a107c650401d803a2d5400f8b07006601a45a880e50bd61c2c1c98333115e28e43318383023e047412e818104c6097c0e58435087213742a8857528ca0d0c3b78747079e269c60c41cb806601a45a880e50bd61114385418180d22d4401980e50bd61c2c00f8b07003a2d545a683930cc6365408e811f06660e0c457892714722bc41d681811232405c7ad8b5303e21c341f4840304162c6c4d38f07098106060348b51006617ac385801d16aa007c583839306660e0c12e8439012613742ba92c681cb01a45a88e2700db2d6403682fd12ae2c6a036c3971a8201a45a886c50066389c7c38b5900da2d4c6818b2d003e2c1c0198b4d0daa1b5c51c8333233a0d0c19089870302224c3ac8757299212f41e780e5255a0b741ae4181937e007c5838333165a00cc5a686d50dae1b443628a39149e22642c985990a0606040998121070a200447c820883032cb40348b511166007c5838ad90cca31b40888201100101b6362806916a200cc0368f87124e21ea036c6c500d22d44459806d124e352a036c01f160e0ccc03487fd0d8a00cc5a68b5900da1b5c58d8f8b084a0b02036c40300d22d4400e8b55003e2c1c199839300da072c26d84d90301072e6f085b5072622cc3b2861d0222200412e884d0f8d06066f0834d07c20f7c0c082c31c4901b64598765083e0d646c3825d070501a60348b5712ae01b20d7c7a50f521d4c263406d80d22d5c00e8b55003e2c1c58d8335035e2d3c3a48033169a01b459681d5029607bc5ac8927167a072c5a987971472213c1c9879f137610841b98f8483df3e2c44c41d5803a2d540198b4d00da2cb40e58b53035e2d3c3a487cb163601a45ab801f160e17ac0ea8b59129a22f46c884271dee39242cc830513aa24f42638daf1375075649385b8839701b490281af169e1d2400f8b0716360cd444c801d16aa00cc5a69205035e2d3c3e5801f160e2c6c19a814b039605945ac41af835e01b458d806916ae07545a989a703dd075649388e9082e302c25b81d483df007c58383350ea222640b2814a835f01b40348b57003e2c6c3cb8033117a1fcc302893d065e1aec4dd92151dba0c5c20b8079035e23c20e5c8390ea222643d19353084e3bdc72488ab29b101b626b8069803e2c1c0e5801d006623745aa801f160e2d3451c806d16b249647818e4900d22d3c4188efd0f6d03f6415882d057d01a60348b2d00da03f45ac80330fd612e471c90c116a63e1c9a940fd80da2d640198b4d0ce603f436a86d711ba49640348b2d003a2d5400f8b0714723c0c47283f50f6e2d3c119831f06fe2d4c0b9c75f1c6903f6036801f160e237492c8b5900662d3477e8033169a28e472888e51c92028438d83f5040e0d0a036c033072e007c5838b4d1472059459e833300da223c78181ef02e603f4099867311ca1c7438d83f5025214ec40441ef8b42167c36786d30bde075c40040fd80da164c1cb816500d22cb400f8b0702e603f446e863b20f237a20b9cb3d0b42167c0198b4d14722b640b9913f1aca099c13581bb83ae1dd4968909e81fb213c687889b245601a4596810501f9) (ReplayFast.packedGroup 6 0x48e3af884f1036283c05787eb0f1a46e471c40cd802a02bc00e8b470b3a08640098b7f1f02193a063c01526d902062c585008027004c89180af1fc100d61a6895a8027004c92c884f002a004c00e88cd16fe49640638b6d006a1dac40d849301021f243e584f916e902060099259028e055c01a876b103a0b0c0d08e87103615c426e82bd0a3a01e4040889f029d02060099259028e00d43b5881d0586206c249801d119a02040668b750f7a048c3b7414f88023c62091c7e104f1033600a8157002649640a380350ed6207416181a11d0e1b14447801d119a2dfc5a485f7120a3fe440d857109ba06e424b82a308ea031c5b68a5111222234623811d0426396c453834516260e4c77f8533045e084201ac0cd02ae1b140098081028e49641a680351d0e0684091881b114200744668b49028e0d3444785f71b5a044457280db01ba03e443a82248247004c92c814702ae03341a6803503423a1c36280810ae246f429484dd0246151c21e814f02ae004c92c89071a1e051a0a7c147069a496448c889d01b6037400e88cd1692051c482888f029e36b459c8d4915c903360ab86c500260074040814724b2223c0b480b111421dac066818d0e0e068437a82c3103e142411e88750ca10636009801d119a051c04080b10ed6226c0ab8b49031a1b1470540b1816220720c6c15703b6004c0a39259031a0ef426e418d802a02040668013028e0d3400e88cd1692055c36280c716da2dfc92c85510ae21be40c6881f16ea0f540d2838d07260dc458941a5802a051c482801d119a2dfc7fc84c302222944448888f1b5a1dfc33b821315ca2bf499393b921720c0c589879f24c5031e00981470ebe2074161925902ae06840634157802649640a384351529031e00a8013003a23345a48b7f028e49643af881d0102206c0548c8716260b0c1c984351d0e15c448284dd237a388457280c707a21e4c3c58a71052a394a063c75f1e320fa45c78e8e81272124047c305141102060098f5d028d004e0578ed1002602040c382c50eda207400980af1da202040c3834d030a05fc063877d0cce1db47ec8d7100f200642338f628103004c063890e802702bc009808f02ad004e0578ed1069a02040098ccd11d62f8c04781de802702bc0478081015e3b44951851f180e004a040c0af1da20d340408525102e0d641f34081815e3b4404086710efa23aa040c0af1da20d340408579240623ac242867327c249fc04983e70586507c09180db034a023e464808e81030af48a88317104222840408670818f02bc76886610416061c3b5881b015e3b4410581870ed619840c28beb015e3b4410581870ed619840bf8577018d082e33080af0efa3b420efc1df015e3b4410581870cc2301a105c0af1da23d7400941df815e3b443b5852702ae061414b41578046004a063ca790a9a0f6403c4013815e3b4406381570416004a0abc8eb2a4e19bc1ac851f0a4e0d3496b4013967202bc768815703be004c1ac41df815e3b441a6811111d60f9c96b82c30a8e19c4362941f249d055e3b585270b6e09f40ef8bea818f02bc768815704160a14063420ba4fe082c3508486850b0374339888f0b922ce2063c8eb015e3b4406381570ce62ce40578ed10ed6149c2db828527ce507c1588b48850b02bc768827d06b216dc14283e70586507a158c34d0b6e1b148288db3097e1482142c15711d62d2459c80af1da2036c3b585270b6e1b1413e835907c21ca4838849a84fb16dc3b58d5e834b2ce46de8b4882af23ac0578ed10cde147c293834d25462f8a063c34d01b5004e92c88eb1da22e0c9b78891111e362429281572a4e004c5b68671169219cc57e86c50bee04449ec801516fe228c3b580db01ba36844948b39012a2c4a009cb8326de3b4492c815711d6149433886ed0ad61b145a48d892a4e223c0d288a30ed6054c2fb8dad02222b9406d80131a5e031a0d2cb8326de4f6492c415799364f643b5818682a72d249af85f4818f0054475948d097e29e40a9850101b6055c32340678a9e18a4012c85d0031006e2e385c901d21ed200ac01b122a1fd4496801500ce32340124067876227b2012c92b11e638644b38067004a0694595401b80363bbc00a80c704fa1fbc31c82851c9e22f2142c01b1dde1fbc31c8015075e24e4753841d004a0bf213ec915050a09f4158841d08ae24540338b2b018e006ca728eee8563006c7778937191e372445e427d850a355c063801b1dde09f43ad428580363bbc00a862d2482386c13e88bc845b02bc00e415986920f6c2668159186507661b3822c8297228c24f41178676045c1c3410f84be21ba07bc7b91ab5006e1428e9d083a019c19981d9255603dc00d8915021e052c9c48898850b13bc20e8067002a0a147d88b02850b0054277841d01ee245a10ac215222109fe7068b3e83b313bc20e80f705b63fd40ec806712cd0766876810f02962cac22b85bb1f3e06966d68ad481ef0f4c48a810f003a13bc20e8067119a28c40258aed034a076459880f716064dd4199838f07ee0fd4648909b105e01941f541d989de10740338915009600543af827f018e076441b881d1eba0af472782531d5109fe00a8d0e83b313bc20e8067122a043c00e88cd14a623ea0d2c91509de10740338b33109a3d7448a84ef083a019c59981a510be338a0d2c91509de)) (q (ReplayFast.packedGroup 6 0x445c1a0864c8b570384228458b925e4daa2c2c837201507be49a867d224d031646b825909ce0cfc0f780c487bb0f743c54583823a0f3a21bc7590eae36846d9845d222e02e422340ef82ca03ba1a5c93110aa27649a640ef960a0d2c584822d1cb20474710859d015628a40198b0f11ae10dc12c8b131a823c3c5818b01059a19d46d08ab5155203ba21bcb0914522c14055857e86970d2c1c2cf5115d10d2e0d284370a9e0e1449987cf161a16441a58e8725b1153ea5d919f040510de0d2843729760e143e4915d126638ca21bc4371d0e45742c2864110250e1649981a514523d445748385059a015c21a8165161a2c148fb829e870b08b40198b0f15d20e1420f854f160a167427385d51619153e0198b0f0dea153c96c883728c22c321c2c22d00662c3c46b8383070a2e5c12e8111161a0e5c73c88990b2e16745818a11160915fe2ce882b1329052e3ae814a830709d40c1457b80660b6a0a3c893028d003e3e6800e80070cdc00140c5912e03120e9c7e103a5040e44a810288831b4422043698ed60da22b6c8950ef10566310815887031f641c041a980e606a2058cf5d0161117646b845c887722cc21d43d391660f4a2b5c6490e2915a632486be8ac3192438845598c921b022aac6492501062e324818a8a93192435c45298c9214a200ec66f003914e6334801c8a6f19ac00e4187830e00720bec17d003914c632e801c8a5f1a8400e45278d4a0072292c661003905fe0bf801c830b061400e45238d46007228dc51b00391486353801c8a3f1c0400e45198de20072289c6ed0039142e375801c89fb1a7c00e44f98d3a0072278c69b003913be34c801c89d7149400e44e98dfa007226dc5270039135e28f801c899323ac00e44c18b62007218dc5ab0039098646e80131e05057e46e801311c9051e44a814681832334060402980521cb2007c00f04c1000e001815e818b224406240f7919603da167c3930635074e1d181d284ab0d2412a4159859e0562068c7f901a112f64a08ff285ab049416a4381870214c224fc8d926c506d64668f24835306d40d4449b8f5e069224bca89038d121e1a38dfc833f18cc0cf44858fda1c12233c5370afd11762cb85c288af00ac4aa4189831213f2067c7e7019d114601787b4889f01dc75c4447805e1ce221ec5eb0f410bfe3ef82fe88771d9c97441bd868a06f220ec9331a45104e310870887f3215c78443eb913a339a1eac8a31d850f4e3b28d8687a31fcca7e40f58fb203d21ddc63323090ed603b952a87631d9443143af8eca18021d4c5a90ad90e061d48380872f21544bf438f8ec62f52035c8b300d50a56019829487174e940a74389a96a069a1b9d3c504010d9e8fc81de868f3d9c1004309991608f2181ca6104790c067c6828485cf12b489842dd8ce20072158c32711090a8e95e8bcc84ab01e407d93d32552095200ac01521090a6e00a896e82a300540a84203802a080a0eec01503b9086600a821882c300540b04055802a01520a2c01502890a5e00a90ae852b005414d428d802a4fca142c01515f509f600a8b60847b00545264213802a191a108c01516f1082e00a83b483bf00545bf41c7802a2d1a0d3c015166d069600a8b1083430054571418d802a22d20abc01516e5053e00a8b6a818b193c32b81c7018903365898679161102be28986568153130c0c694b880d309ac7698e8b0ac62122021c1710ca900ce019802702ca010c4278931015201a488980cd0a12161c7c18911103e0b9c00c40a9802a00cc01380af003a05945a3859d008608644278b7f1f02004c687889b11ed01a6019802702ca213c4988043019a142448888c1257500ce42780691246239c5ed8415082e00cc2a3924c804f069401383b70152004c021884f015e00744988165034210d4687814f152a226c36281a7162628a458586791ca2055c47241a79eba004c057801d03be16745a4860311ca0fa40d341df9916004c0ef8b7516ce2d0c1c98333113245147288f250e9a20bc38187aa83bf322c00981df16da2d047948e511e4a193c29a8c37017e1c6a0efc01323b9069601380a90026010c057801d16b605940d08b3f16ba16743a4814f17de2c220a7c84f1a1e226c7ae80b1190d009e0548013008602bc00e81650342009c5ae8b3f16b6053c58e4027834205940548013015e00740138a2d164e2c645908b1f0b3a1b1c3a488991ca20ccc94a8157905e1862013c1a102ca02a4057801d11e61ff401388970b3a16942d18a3516922d0c5a087cb1572055c94a4027834205940548013015e00740ef81a50d8e0cec013889883bf004c5ba8d6316d906964278013015e007433c865312e64a541dd8898834305944988043109e22bc8d7872b257213720c6c3011091055e1f8882f056e0afc4bb899706ee09ac7698cdf0ac6212433680871dfe0e2c1cc8120829f0cec3a48fd2828f1d343a787aa824700546be8b24808724bc462892f024610e4427899b122617544a18043034219cca6881470b1210d420f80a914ca004c8ab80af11e638640c6814f0b0617fc0ab41a18b121cec64c828c831b00540b08fab16d5055e20f8f71170a172406e814f26d23cb20a7c2cd1f562f9a0a3c1230baa250c021832f2525048e497884f13f102a60918a0f109e3d743af881b015202bc21a893111be321c54a84f10c85) (ReplayFast.packedGroup 6 0x43540d043978b2a071c2858593128e0e5c16e853709e213f403c8307065a18743098d250c561ccca4b93ab22250e5e2ca81c70a16164c4a3839700ea07e427e873f0a7218ac18389f2872f3ff4907432b834e16540e38593040e10944d383e9065605a41e1432b8a16081c0ef853709e24acc2f44307892639d216ac5910c824d22154ca6500a90a6e4028ec482db1d6422b416b87860f040b6816b100a0aa415b89030dbe0c7a147c1690a6d096e20f846f08d607ec10541ff8faa2f2205dc05501761ab406340bb83de0152041c29b02ad01560418201045a01542ce81fe80ab020c100821100aa02ec11684e702ad052660681a6817702ec0a7875d0106080445781490faa401c1cb88550f16329c26f825b110a0a3c97f41498176053c0418201016739c43ae88af0faa401c1cb88550f16092413c8ca7060e0caa041c0bb029e052404181a505aa31d405942d58176052404181a5029e0b5444f83490eba1f54245878a816702ec05981a70292020c0d283df029e1d743ea878b093a380c6d981c687bf09f433986891b3a077a041c1490176053c3ea875d0422015405982d50106081c1ef88b307c6164c534912e829b0d3400c8d3b1d7e05321f3c6c50a3e16ec38d88f50afa0ac21f1c14f0faa1d741ef88b304fa0c943658a69098244ba1efc1a7038e08642ca832591a222643ff88fa8107020c16ac0bb029e052410882d5083e1f6c3ae8425040e1e2c74c84ad25460f9a16ac8d105aa0c5e10c88fe85ab053c2c28e6484eb1f6c3ae885904ea0c94247888509be1e2a0d5c7ed11164854441831706220f8c1ef817f114634f4242414980aa02cc1088157034e06ac05d814f0166052410881a702ae0b5472181a504fa077c415882d11a208f44b182bf1e3a392477e896885ab0054762820682930a14108815704ce14b42da81570f9201542f7842b085a107c05981a70422234413e823d029206940d581df0d123c04468837f1c920c7a0d5c2d50b71052610382110166069c05d814f047a0d441fe8345029206ac241837504a2233c65a91ad042a3a440ef82b11056163403c818f02fe186451b41ab874a21e20a4c207068a0ff405980bb029e32041b881ab242e052474c45ef82ae3c7410845b58422055c00a80b3034e015416a84250b723acc0ef40b38176053c10880b3040e3fd400a85b48bd300140d245b591a22e82059c0bb029e3fd405943e7869a1f543ae84851a0a21a2059c0bb029e09f41088157002a0f9c0598c27038d16c61339436883309ac65f40b3883224d425c87eb1c6a449c31083a900a602cc451876320c212261ac88b68833055c3f692f5069a34140c3831b11a223ec78e86c5083e14dc1f0852f25450f9e0ab904704f906ae08585b2829b061c1f340e789822ffa02ac1610666069405d814f00aa44f412883a507fa0cc41b88e4301ce06ac0a6921709621e2c14282110262152410042b98666069202ac0bb029e09f40d081610666069402a84890572106412480ff0b61106605d814f02c20ccc0d280550912106415c8331242215a405d814f02c20ccc0d2805509120ae40d0827d0a9a08742d8c5b50ba10ae6297852700f2094499782b9081a1adc04a448980aa02ec0a78161066606941fe833f067a0cc413e8211047a33b40ef85b1045a0c6c10084890bd21a3c1bf837708ea17bc1f0801d0a6e15c41ac45ef82fe061c3b1824919ca0ae4997448986361b1429b85390fd605fc2448acd0ec6061a2f4c33304fa08f422945b1834209f42d881650ba338840e345b182c20ccc0d28ced03be09f433c823d0b8a08022a4c7c90faa16c202ac1a7066606940b0854919da02ec0a783fd0342174402a85c30b6b0cc413e816517fe080400a85b480ab069c13e8333034a084405d833f067a0684198814f045a08042e18bff02ae4d4c36286d70daa3c7429b842b00a917460d38333034a0ff40d085d12912170a2e8c1a704fa077c344889717c1171636584528a93068419981a50b8a46b42a445cda67e120a2a4c1a70a9213042e145c582c20ccc0d283fd0b8a46b40ef45c5834e02ec19981a5067e0cf40d08331029e09f410888dd0a9208b410085c317fe055c9a986d70daa3c7420f842b196a015602a810b08ea120c0c345c3838e08646df45b591221b2c47d45b39bfe378c10a45b19bee055a05dc771018e02ec4ab820685ab165c5d841e18fbe0b5205dc77101760804063827d03c21b2c2dc41e184221dc406380bb03c216c42da85b28b77147c27480188b7324f42dbc8e911ce148420b45b5840223444148827084a46b42da8805120516d60d2842511a208f44818837107e21042da8285040608d483282bf068640a41e445b5927a27622d9c2110176080435a81568b630edc0b0448d8d163f6a0f0c77103c2031a1fcc9d905090d063b493f8853b17b416940bb8ee2031c05d81e19a82069a05dc7710422031c0f080bb03ff05940e341e1924607843628db90431078613e822d0cea165c4918829104e1d2c11e81e1038e37641a0820683c317ac61281a503c20fe40ab40bb84fa08b433a82111052209c3a585eb0432217442d8019045a167410888d7047a22641a08da10b8e445c198820701760a740b481ff09190fe611688d70b3a47720f0c9231c4e111446081e107f200621a0c8d70682143c32743419132))) (q (q (ReplayFast.packedGroup 6 0x34d20b3c76510c20f8a07cc20301f2033c183415183f619040b340cf819e02741c740f987262c3407c83e9060e080c1c6832f02a21f243e5838b00a20c541e884911b1622140fb87d282a30e4c0778b15161a06b40a8947927160de473241ad84060e4c0778b1501f20fa41c68307065e435458481330ffa06b41c5831100262c4c7248efd046611a449a838888d30c144fe831f0d120b8410d8833157211f481f41ad84060e4c0778b1501f20fa41c68307065e43545848a29035a0e241888013162620bc3448df31c923bf4418831f056e100e1f9821a835b080c1c980ef162a03e41f4838d060e0cbc86a8b09026635040098b13073a20bc6f98e491dfa0c7c0d688371cb60de447e41ad86362c24514813311c620c432582b70d8a02ac0c783f30c4a2c047ae828f11361dac0d6428f903648ac26b807881f30e4c51480ef162a0a3c20180f9071611a4584846b161a21144218d4100262c4c41788e51dfa20c448f446b84060c1c235828e88d3080c201883723d21fe410140f984061fb4183828f25ea080c68280f901fe100c41b839301de2c541c6832f110622144a3893d0afa2c240098b1311ca19cc2f3865f09762c140558eb108d111ae028863b05fe033a201c403072603bc58a8a65002623f420f854e88070a3c1c980ef162a2c247628b0108d62c4c20188ef1c56148a235c39301de2c545848ec516020a3c51483070266237446488e51d66356c47d8efd0a8219cc066868f0856174c36286d5063e01741bf88310a6e05441c581851c2a1d7c05843af862a26ea173d1fb1d260d0a147c38904060e4c183838d065e0a3c86a8b090622004c1738b1286230cbc86a8b0901de2c5449e89570b6e413c580428f872603bc58a831116120ebc589841708062c0421288d511fe1b1405586cb098214841478790875f0e241c98311161203bc58a88c905cf1a24472424391f635e438d41b1803236ec1d7416780a22fe47428243281e133c17340218c5e0144235812702ce006401081b11b15049e093846b8c5e3a12234ccb11db6107c58092a308d10096498832f1d5a301401243e389d6206a1ebc75d19ad0f0e12d84c9078313ac2898538873b1b2c1cdc679133d0e4626b853880433614010431586461fe419783150922215c067438f8ff20cbc04f858727961242188d4bb0406153ca6881f310060c8a185c4ef06361782180c351073a0c02183d4bb034a0e440d042b386b20f82154c09515220e3c1598ba8853701dc039855884b713c427e8078842f14142bb921e82d307d447a40bb928e085a040c3270622221a02ac05502d2020406280bb07fa1fac12d816b89e213f49b9816a84b71fac4a3820b0b221704445830b0032144c2b985391d6e132205dc05502d202040628947034a0ccc0b680bb09e213f49518079065a05ac3ea87ed02ae0a14133825b070505ae4a38c0511160d64a2740bb834a015405d81a702d600fc72581a08417251c28c839a82e31624289874082d70204116820102d610b4215841f034a01540b480c514ca077c4a38211047a0fa41fb837f063e15440b881fb236e00640c2851907c2229429b4171928e05c400c819303ea082c2364171845a0c9c235820b04ea06aa0b5c055010229940ef822d04020a6c0b5821082db06944a3820307221fb419781a1180a0d648cf416b845a399410040c78eae05b2062c08102d2015406384f9154102060b4808103be4a6402a4083a36e0062040c0bb034e165c0b483b700aa084411e82db105a19fc041820102d60a14040837f131615240b881f51d4603120b8c211017605a41db81a70b2e0b6c416867f010608040b58285010208f41bf898b0a92235c02a83071d4606e415481a10782071c36d86530c9e05c44038a4e87833a8c46e93db0866026c4a394810c56163c39f81a90ab10e5e215831e8553251c2c8888b065a3a8c099805301ea0d34154843325462f0c03c430784220edc2cb867f047a031606281568103020c02a816b05b6063c183839700f202043f5858f128e222c44083271f1e00642bc857721620622040c58f128e07d40fd80530fd612dc2e0888b01020c9c2bb8018872f251c196832b8b22387a183c18f00aa251c16d81690faa3a8c0fa8307123601e2183c05505b605a4154c7d51d4610cc0fa809b128e401c7168215096242c41a68a4a853701544a382db042208f441b80150faa3a8c441888103720cb42c7863d00f2063c1bf41938fda251c19781f51a7e27120b5cf5100a904c641b85c0810705a402a80bb05b608440418333034a24bc21a8ba307fa04c4467810b09064fb474885c08107015c04141698176015410881610552031c0b4822d03fe020a0b4c2110552077c415882d02c2081c4d3823d040210940b4816b07e63b1417e8cb906fe2104370831e82d3080415481df018e058410389a700aa08440b487d51d4606e411e829b084a0f241e0819305570f5c1bf416982d2084415481df02c228ec0ab416980aa02ec0d38595038e142c2c982070402109415481df018e05844d38211047a0cac1cb889b1166055c1e185390a6e05a41f18307031e0dfc27682ab07910c1e1038ffd060d0f8e2c7854529021e2c0d087ed050a0e561ca93dc860f109418384850c360a1431583df917e06821e1c42509e213f403c8485065a0a145cb88bf071a) (ReplayFast.packedGroup 6 0x1fac3c58fcf0f2900c6251821f006224f463885b9027e153c31644a3843e00c449e8c71059a16e45978b5f0b2e139c2a78b5c843f350410f44458c362dba10fc21f0b7110e687f823525410c3e36a883f11f5087e00a84f90b560c3c7878033059a269c27188af1c4e111442a841f087213742ba821f11310c3e28784f9002a04fc46e830f16de2d2c52a8b1515fe2cec19982350cea36cc30e84a3076e0bda187c50f09f2255c187450f89f224f400a813f16b628f45798b3f22922c2459787d1046a16d4199901d16be4b7c3a6914d006649bc1f48b650c3a23c436d83b70ce6113a27cc4f902ca04fc287834705ae18da287c4f90c52059409f88bd05ae143c23c8b348a1f00542e9813f11ba02e45818b3106664dd429540b98d96234c47d883f014219d42cb92b1222e193c95b82590172143c43744f9802a0594314854b0ffa04fc94888dd129e18e45b78b1516760ccc2b984f90bd118e609f9291002a253c0b286290a961ff446e86cb08f222f45818b3100724dd43c083332aaa0bda2a5c13f2522152c31bcb6f16fa2c5457f85b51675152e2a58e2a8c53059449e813f16b62bcc5848b2f0c6e2d7c63886288c6f1f442da463181de44a2018c93d006118b63168b7d18b62cec0c88b768c5b502ca618e2a8c5318a45b78b651652316c59d88db0cea165c8c946298ffa515ca058479162d18762d5861d16de2d9459d8b2918b619d446d91928c3b04fca2b830f827e22f458c830f162d17de7f18734861f1b6c4698675256e02842fb898d05cd04fe19787f9127a3b74187407b81d6353c343868b0b9631b411b858100f6044c09f461b96b6413c58f461386b211ba000c001088d0f663af83d909d654a2302ce211689180e46983cc8bdf2b541cf8b028a874d3c17e4393898216ec1c9410f8be2167c2d0810e8a1b165c33a83c484cb165477e826484ff09fc56d4393872614dc0c2801889530bf436285ee82df0bf48f38a2f1631056604c889f02b1032619d859702de044c07080c882a30eb40a8445d866a1b6c6c891590ae63f8c22e87590a860afc326850d101e12a41e446019606165458245ab8b2e3c5a279c8d316062c1436d826489434a7c470444f8bee2f4431f41298d9a04a438e435f930a0d0c090890a840b09ac6e7413d992204f444c40e588ae03941af4103840a503c2278aa481a72d7c5ae894b163902be3a881028077165c2e384a10b9230d427c8899067600ec4c789db01a602ba246c48d0b5511e633a82e38d96165c46992b70c1613cc2e3864f0142286c23c82e28bff4adc30545658fca09d420440938aca024a2fdc7490f96392496f88990a060d0a01dc897148600ea279c68709e517de2cb85f681bf16543688cb109b22404828889119763bfc06f808e820722640818a4f04b225422fbc5c901a6445a2facb5f26a62d721bdc60d06f517be4d9811128e517a694387348bc314fc2e3402d805e00ac01692211451174e1848a288b6f209c4148f9709da0ada1aac33908a20d543c045b5846a235c2cb874b23460cdc19c88290f0215cc228457796821f2c5a145738b2e1a04a37456f80824fd22add2271615153e3ea91b48a93061428c85368a8b1b6c17e452989822e7a292c6c520e1148e2ca82648a43146400c44f98b2e18c226cc6e51ab912c61628034811f023c42344938d023f6a00fc337003d122e2b78528801b003423f8606868322cca00861709b20d0495e448589ae007407cc0f9030a3852239c8b30bb1117e5698e2116310f368e788fb0d962cfa1e3c01d101614da1dfce2116950ebe6428e7d167d0e6e31b807885473ce49888374813b027445441e7912e0efc329406b89aa189c45988590fbe164403581e711da0fac28282a300a50e4e275853885f70bec47f889127190e3e45990150c250e2e9588b6286e71d7c3b68f6886df13c412d92b3065a07b423942998ff20a62183c3491bba0252178c8a30eda1dac7e34203914a377407f416d89ae20820a4c36f11460d242568792824f02c45d140f9849e3d740c3401581f2049c0b6821904fa0524116837304060cbc183838d019e1fe418a8323092238741d7888504e20c4c49e857d002623ec00a84d30ebe1bfc93e8eb1246905b67a88202829303e40a481df014a0e4a0a4c127040603e41838133090a0dcc245820702920bc43a380f9060e080c1c6845f233e05b41e683591b260a5a0a4c0f90916081c1018307024e12141b9832f026605240ab87e105e2467c1e3835885e3071c36d88cd073609f20a4c0f9060e069419988cd05e224d40a442f18f2e03e40d288cd04060c1c2428373065e08f41c6838b00a21fe47a884911b8e09f417882d104c220bc724838e891703e41018307034a12140038372890b0cbc498855b0ff200921e8c03300a9093e26d824e871f0afc77e834283ef1da4723412784060cbc07c81a5060e0e3406787f9062a0c8c4dd812709223874442900104e20c4c49e838f0b1a077c010927d00aa3abc0f8c005040d00863fc83d1126a01e40fb8020824f07c4093446b91461dac0c383e4836340044e5416782ce135c92a801d0a72076c0d843d9857a0f641ac85250cb50f8e275835887871a2c34383fb05d226f21c9c0f900a90e2627595290efa0f0a1bcd0370eca3d7440d84eb09b6135c1ac801906234a8c01a41ad869a)) (q (ReplayFast.packedGroup 6 0x171a076c031002629445c18b7516c61f2c3a492df03e60ccc2fd8899250e1b5c62692b709da3e4c34582b6805300040378029045a00cc78f859701da0d04009803123462dea076c031066a4e52014c00100de0c040148005106201fc4bd80ec80ff224c3a7807e81db004c7d988991632165c072c54f05b500a60188013060200a4000943d0fbe01bc5c18b6301ca0b5c26a81252aa62e44572939711322a641678a33045e08dc28184a906860f0c81740e58062004c5b18b8326be09945a44029800250f4037802912f60ae4009883125be132c21c807f8e9a01fc07240298062004ca1e8b6306ce2bf4a0c92df12520d6c80e8dc525424ab4076874d1f36191401482d908ad0c06000833300dd0ae63e8834715e61104577406f9612004c0188b130d1203bc58a902f11ca2c2c41882db256e28a42208b0505ae156c58681f30f6e0c7c2014001802a0004037814f034e0ae40ab87cd1ea20a1215cc157029e0ae4180437789da1f5a180c03103be20c401881df034a0c041aac01312c50c06018801303be08f4180859b0b3220bc16992df07650c060098faa83e7004c42292ae8073004c96f88991062258c1aa400180620004598806f166600e459c8b0303e60c042bd8b3a86bf004c8a28df3106220bc00286db282a39f415b87b70c0e0ddc23f85fc860300c40098b390f9628c44188037009e225c0a3835e842f167c2d080ac83e72c0c18085ee828f004c1fb8ed911c902b603282b7139a0ddc252932c809f004c5f7400180260004019806f1cda08b42cb8bef01dd0006037846d009e00045a0803116da290405681330fee13ca056c03100262db44b18a4115ba03ac51380ad0ce6096c16d85cf05a21ff434140ad8a16251c9fa40018062004c5b68b67148216544b183eb0ea61d540008add06024b2c82d806508ae273425385ca8003004c4b18595073e50d4965905b0001013e037804f028e02b43e587d103e502b6037846d009e051c10b8301015a2ddc3a4801314aa152e96f882f1062258c15b84ed17dd02b6009830100de253c4188963015a07cc266c749006e0d7e98587b683e719042c88af70ff201440f98507099a34bc01f421780622e0c5ba803100261d243e58a510bd60c0409992df006e0ccc44c859b0a064c2c1af414788da013c18086410b2201bc0a3854b0f92085c9484301860253440f983231006467a2a5c01325be253c056854b0e92132a2a5c6410b222bdc3fc821780a2085c7c44147802600c40378b750e924ebc5f7846c809f11b40378015009e3d44948404f828e00c40098a5115ca2dd407587cb0e920ccc44c901d25be293c2cc8f7b09da08d411b83b312ba013c9ce82d30b024d1a0a3c94f028d13fe313859127ea1d143988040828f004c418896325be132c44988950e9201fc8c9814715bd132e009883112c620bc15b84ed06aa2262236c03116162c540378b0d09962c4c23684f30cfe165c018801314522c4c07987b089e7142ca68446d80de2c3458584cb08da3d44037855b0c4e164458693871616014c24d9471128e12fc41b84ff110e2e541938d2f0add132e0188013162628a4582860120ae4ffc36c82208947004c7d9406f8baa01ba1a0c013000a4f0c44c406f80de13e427940ad80261f4411a92df1062258c41792ad056e11444ac406f80de0784056428980261b642f9426380260b3a056c0ad068201bc09985290b6d02b60188b49275e00c41a084a3002a2e0c426876500de04cc3ef86410b22098c02880ad0a0d098e018801306662db4528836715fa506444c92ad0c8a132c4ae804d0512098c17344a3868201bc0188a2902662c4c3fb85b6868311b400a806f09460b6c1a045298ba61fda1a0c03117062dec0928340882b142c26086168683004c0188b6d14a218ac1b38afd082a16d4593850b09820d02251c2db006211b45a4955307d7004c83a41e1a5a61f7c0f088f507d501be037803309e608b402b803301de165c16d80310026554c7e88b2680df01bc25182d709e700c497944a380de0b5c251806f05b6004c0189553066622642c985970a162e7a251c06f05ae11b21fcc50b0a51051e25182b680df0054037814f034a069c0d0894700aa21340a383f8850710043094147866608d46e2406f8062152c42684f300de2cec56a8b391656046c0028b171df20de2037c03109e600540378a4116da0a0c5b7406f89e6152c0a38ae7052a01bc57f4147802613cc2a5884d002a15b42e989631062051c07585b8828f004c56b92cb09b2051c83a45b9944e16de4a3884d0eca1f7c2c88ea513de2434193807904b607e464c81710a4115b60188ae501d60ccc01889291f122bf2279c54b002a28a45858b1516062b44582860109b213cc4908b010a9f21341bc454b88da0b6c2a5428395ba2d042ca811b0505128e075912109da172c2b684a28a9700c40099553275e2fba295c03114b5143e0c2820b22a2096a27cc84d09bb251c45644a380262264966833706721142236c0312159004e0188012882f046c77c403194ca00c220ac74b25be16dc6c8422b86b200640fa846c822f0cec1338e5b172e4c8c08b883b0cda1b9c1e780a584560a1a018d1ad006202940188054843f2f4422840319a8200c209fcaf316be2d941948b5c806324f4638813f0c62087c09f803117ee2f6c20b84150a9a) (q (ReplayFast.packedGroup 6 0x2ddc57f9291000a2ca44a787fd0b7a251c11b80cd02762d2a066c013046a1d248b0882f10621674a0a8899056e03344cb8c371091060e05681f702de00b400080132522253c4a381c504ca1d2401b82771c2a060a13bc0130c3e20c40dc81f50dee1edc39f941509dd01fe4a38e151102220c2c4807e84cb07144a3800502762c820e2c0132522253c00282650e9200dc0e28aeb15de09dc11b41c580264a444a782650e9200dc1808013046a426c24e882f106216f416c941500720adc16986e1139e25e447f800f0c2207142f68658860308d484d849d2522253c13b82d989de0c6c31985de84ef004c3a4859d11320ce41af4265800a2bdc590823505ea099411b41f782de02b40168001270e2c340fb8b0104ee2c1400082c1928e04ea13bcb151be6004c5808a29046e167444c849b1d260cfc19e8532846f251c18d84ef0a9247fc09c85130e6200620fbcb15005a2c34a268ae883db09dc03c4183928e033a0b7c2db015904ee27f925f0d560cb406781ed138a3852067c591279213fa066d4b9127502b6018802d15fa4a44067803116262bf45ba9419213614fc3fe80ad0062294406685f6819f00c45ba874917064efc6c040b78062004c2ce95531af900b601680330062296c05b857b005902de0168f0d006200b40778afd016e033478f8b26819b0fb47de40b780620d9c07780332aa650643c08b7b1052209c528822d000216f4169897906662aa425240ad94a20c02026c4250772435a016c031009a2e0c1608031009a02b45c1802d01ca4e3a056c031009a2e0c16080ac80bb187c0fb404d805a0004026805d016e00c416c8b6d0a86033a02ec04d005a033402e8001016e3d4400280cf80261f8416d80e50eca2c7458c944b059a356c65880cf02dd02de3f088bb1b52135462880b7030616ea02ec02d009a3d4402e803116c604ec000405d8062033419787e116c62d249af82fd1dc2004c01888fb106e2c9c528831d0a9e2214121823716f615f42a0863d0e42066c15b404d80620004016805d16da013445e80e5163d0176056805d12f600c445e802d019a50640188b2714a2153c18a413b8fbe188425e8da918a24a7c1f3867311c1017605688bd005a03341a0801310621e5c16d8825105e21341bc8b1d1632408ca258aeb18aa39446ad80a10fa20b944db8a0705e60414423805d19a204ec64443418062004c05688bd005a0334a0c935f11f60c760188837164e29441bc831596f6209c180c33305ed02b60168001009b13bc056402d806200b402687e116de2db419782d916b60ae636582b885b300c41418b6c809b00c4016804d17060b0614a82da83ef1f842d788b3109a37e41d881f725aa010489d8616809b0134016832f0fc20a0c3cb897b00260f341d788f9057220941438b3e8573004c33c8242850f004c2ce86db239e32bc36c80a1011d0a0e3f082db109a47a210fc0350031013601680311ea22d8c365832f0fc238ac41b88850afa00c45b18001019e2b94710871b169219cc45d8c510c421282016c02d16de00c45b6879700020b6c3fe82d7033200c40098b410db616745b68b5b0cf217fa016c0cd000200b41a3801300622e0c57f882516fa20bc4188a55282a0afc4af82e5136e0adc11a82f3009a0b5c0cc8cf316962d9432280c08363251ca6f8040805b004c0668797000206c4016821f106220bca0a8263057e0994985834303322bcc33c902e84cb004c4189415105e0b944db831d05a60afc4128235050e469c985825f11c60d0c2f686df0c15087e0098031005a1e5ca0c83332616066445e8b6305ee1b2c413853f0a8241ec30541b180620d9c3e8877305b620bc51282d703322bbc0608af28333251c3ef80ad0b223cc2066cb15019a06c2092c1f9050503360188125065e1f8458a8b0b14522c4c16d882f1bbe21342be91e916120334365801311ca0bf438f81990c3104960928b15036300c40098b0b16261e5c16d8825109a0de458082cd084a230c16041258062004c5858b1514522c4c00082db105e049447284f9117a2c2430c813d8d963942092c0310ce602b406640ed85860e4a056c7df0c6600fc9d6805311ea0bfc752807f864e006203dc0130b2e04f201cc0130f35009e0099338800300540138001034e00c401c815703be09f40d2814f00fe0a143fc832f00f6068418a805106460eb42488e1d036209c4189822724fa30741038eaf05b501ee0a7827d01d601ec018801303be09f434488e507ea0d540a7823d22420dda03fc0130e921a2441882350f9a407444b833706720d5422885c6807306940a7803900df0b5c02a40398062004c19981df04fa1a2462181c6805300c40098b6317063bf4528935f0a462d22013c015004e00045978b310062004c59c8b0304c220bc5188831057e26d41698961056e001458b804b15da4dd43e882f3009a33cc322878110e202b2013c03100260004037802914822db49a58b5b28ba239416d83f50ffa009c4088b6f259614fc81f92b7205e2d042e782d701d62d9c119847c805300040378029007208b401982db0062004c2cb8b6316f619d48a288290ae6087c2e340398062004c076883112c600e4a1e807f024a1f2c5ae940516ee20bc95b902f230602fc07588090e450496009854a8073004c01889631062225444b8337067200e422887cb280a) (ReplayFast.packedGroup 6 0xf22054c03116d902260188afc80db00c4593405f80263bf2021c5a9008603e41ac84e900d900b601881a503e2077a008c83108c5000e018800316da15ec009800300be02245a0859d16de1b6c008802d16ce290447d88431ea22bd49768e93021a2262044c03100062db416d80310022251c0018b6d16160004002813b163d017e0088003005a2c2c0008031002613bc4a38b6d16de001458f805928be219c47d4059863603e402183e3003901464a3816e802300c4009800316b62db45b7802d16ce2c2c520800100224d3c5a08d5b26ca20e40028b1f11fe500c20f80ff008616742324043853a03e4951865b07c20af41a6807909b6149c00e40118062000c5ad8b6d16de00b400887c925220cbc15c801300062dbc0168b6716b6000400887c9252201447248add0f9e16a42f58a410a56010c44988950f3228cc0ae838680a318841978051075a0c8c2d68162808700c4009800316b62db40168b67161600042de8005163e0a7407c92a325da2264782803100262db41308e490466230c1a182eb284a25f44ce906f0476322405e80f10b4e11d481f834d026a09dc1f040118062000c5b68b6f005a2d9c5858a4104c200440da9047102214ec8bd40118062004c0018b6f16da00b45b38e491616001458f80010b5217ac520852b053a03e49518ccd25da004411988c30e8e1d4c3aa8343079e02d409e815a802300c40018b6d005a2d9c58580010b7a4bb400883f505be469a008c01300622db444c8e490466230c175906f068626744be8261284a1a3429d80110476322405e80f10b4e120438d903f06021e8a008c05f0e35000e01680030022099200fc3330e920b4c17285ed136208bc10240118062000c11680ef00660b6c3a4804f0b3a05945a44003806202b401680010022000c3e5894f1062010c02c8b6504c220bc0448b4b26e20b9450382d30f961d242de87fd042e004c44c8c470152007a044c7cb129e0ccc04480ab9dfe09b40ee4089806220c4130882f05ca281c4e182d3000a4dc400987490f9622642d485eb16521ff4044841f06b20e0c331855104d6030c4248e23076502263e58089085e0e0c331826b018617b41d980f9053a11d40d640898ffa30ec3a480891092535c3d140598f9600b44a780130f9620c419981470999010e009801100061f2c3a480ad106200b44a780010b7a2c5458480371be6010c2c98897015617ac02c8ab90d1e2c0416d88e507d2047c07c8ccd11860d0c1758121133a41bc14082390f0211ec2d380b508a604f626d86c505b9048644b8ae90936099c1c384810186169a08fc013027902ae00987cb0e9200dc4178b09106202ac728803900ca31348494043802602b45848b1500061f2c016894f0e92004400088990662010c2d4805915721a3c58082db11ca0fa41e2810581f20f846f183590b7601b627582dc80b32c54418801316121f2c77e80388087004c58487cb106202ac5828e510db200e2001c011005a2ddc009806d112e467400980010b7a00b40568b0d000617ac4188a4516ba20bc13082e900da010c3e49291065e0ae483780050fa20afc50089a304de209408280131642291415f898505d2225c08f8695157a2dc420f80f9070e030c09085a708ea33441a6813507c20fa47bd4043802617ac1678013106229144178261057e280402188250209010e0098831148a20bc13082e9000a0afc50082b71316010c83789a3136a01641378985112e2af41c380c3024240bc668813511c60d72021c0130d9638ac41285a50cf20284423855f23a2010a02cc013046a209417991a705ea04140a9805880db00042de802d015a2c34001806d16b9058e248827102c501b62d48013148a0014417826110622c8415f82b7140201b419988990e8e39b43a5864501f204140ad86d5059e2af20adc01311f6500c41b80b509b6208c16e82c30b7501b600986cb104a19e4082860a8007004c5228b5d26ba2d0c728882f1062028415b806d112e1dd4117800306b6106c0a9c8e3205d01b600986d90d5100460188013015a00b400085bd16262dd45b18b830f961d2401b81f302a617ac17b8897250e01b41db818311860bac182808d20de27744d882ad02b61ff400840618b760b72008c03100261f2c3a4803703e6225c461830513fa0bac83789bd13024a1c528883500c2150429d83fb06ba02f411f8011090240fc38d8ce1060304d447c866282b700c40098b8316f64efc0ad84811add060e00980310f9607cc3a4803716c6411c77e818280db00c40098b750f960bdc44b928703e61d2401b8b63164e3bdc175808d132226c4a068fe513663c74642826b00d9060e2d1818285ef004c01891dd16e9054e018801317061f2c0f98749006e29445a481530b3e168474981d705b317c4745415380261d2444c91450672054a14ec52f0909054e0188013170629445a481530db214ca13bc41f0cc502b6056803305b63d4401880ad005a03bca0c803115fa00cc5bd82650e9220a4413803116f62944116804f112e0d6c17b83ed13060a72132c0310af62dd211bc0130dc210b447f41f7802607141f98964838b004c41887cb0e9200dc3db84251ea5060e01880130e921f2c5288305064227f400f8899250e17b4117932482df13bc28591fe815b3d4405640cd80264c2a056c1f702de02b401680010306))))) (q (q (q (ReplayFast.packedGroup 6 0x3b440e419d8bd60edc19782b90d12327c260845702be08bc12183e905c21b140608143161e2c343a88f1d105608cc1bd8725060a32fc0ce89d519d2173a0a1c68902be0b841178457193e51740a18049193e1a24408853f207e08cc2e780eb08f9030607c82dd09b613ac1a682b28043000c0608021025207c458181470413110458241f1866a001409080bd060204ec82881ad0f3a128a094cb1700da110458c40c1961204340028b1c804300840608b0d16023ffc58740c1818200140908163059e3c72060c06d017f28b404fc0491645008619780010fda000c0108b03028e2c3458086890572115c1f18427011a0bac4d88991013d0086000875f0ffa008419a8005024204ec23c83e31dee109c1758991059e26cc762897507f50086000875f0ffa1fb458b82df1c721e346828479093a09342e7925501d613ac26b8ad3075a0082001c003000205cc02a404984c202fa001c003000201240948b7701e22d9452a8b4b271e05cc5be8751105603043f58b89113607c2094c049000622f400080f70412043402681290636016414e83d90a4e01e2104c0010006012425c87eb1c72088c10485d3161a2c1457491fd053d088e5ae8b5f06522bca104c00109721fac71c8003117a012407b818d061207c4301839d0446050c19985b128f907c63f584b9063640c43c588a30ec21e540c38a7104a60ffc1f240f7a89606b40b994c28093000c00080f700924e3a07bc003117a03da0ddcdf702c503de000804901ed050e1308b71017f20b441580bf056d04a6365875f190a06b41a0841f106e48ac05882530d6e33941a6840107c101262d484b90fd618841d48049171249d4791903119a6228c26884890f2903de5908aeb065205cc591404d82420c049a98162800700040018b15028e2c240268b051ab605cc8fe404d8006013204fcb0d028e2c041669367084a3f944d987fd1a2e0fec02ec26b055d01362d48b15000201743108b0109560132001c001000603c4090809f06024d4c0b98162813f000c09080f100021fb404f805d059d027e25c8e391e3a058a04ec67902521fa2024c62507b9000e00080030fda0a0425c89351c720174184804916ee2d945738b7d16961ecc3a8811b1aca0ccc1c3821706ee09ac2d081ba80930004001805d0fda12e471c84b5126a0cbc04e804911461d843ca8187049a1e3c17d81ad083e20dc1f088850b1a4a8a04ec2b92096180a02ec4b518d624d43f68621171210f422683a909561d8488a8f5f04d2185c04e807906b214bc123856080070cbc3f684b91c72000c1848005163a2ca459180f71631000e3f68621087a113400183ef04d22c745948079057214ba001c1430ce6057a000c003000200cc062404fa456082200fc6330b224eb401f91ff00a615ac2ba8f3503e1001e04f885109f500060018055003e000c0038001009e054c1418198809f000c0a781570e92071c0d2805d0b3a013a0f8c9470c6647fc2c88139275a00fc7a681f91c2a014c1dd93d480bb000c0a98007034a0004277805903e1007e00180550006080400080070c3e16a400181a502a6251c00f805d0eca21340028207206e3d74058922b008213ec12b925f08b61cfa00fc001000e000c02881a5003e0b041468152803f053c0ab874902a620bc41887fd047a1a1400283330536007c10b40118dc2435a003c00307a2000c00881c70432080413e814f061e001c103815300aa03943b2884d0cf216741cbc81b0a1205ba003c201000e0692187c1a502ae054c4178831047a098415b829b07c607cc18f42b5904a0842008c003029e0004008806f02ad08e631e831f0856060a05fc05f056a06b40c186d5072d0046100827d00aa00440d24007800e054a008c153000a081c02186cb02a619e411e882f1062098400883e3014202fc1a182390e3d095e3b288b304ae1f1c1e9843b25aa0d6401a401380260c3a23ac01309c51176009845c889f004c227403b802600ea057c013015d0dee009837a85cf004c173429b802639020f3c01303cd0036009800c8487004c121403180620a6a1cec01307390e2e018838a862f004c18b446d8026505221bc013086d1196018856888c700c42ac41238026048a005c0130015072e00981ca88af004c95b425980260962228c0130ff510e600987b08837004c9de440380262e921fdc0130db90fde00993fe844b00c411243ed8026467200bc013002d00de009803687c7004c72443cd80261b621e4c03124710f1600991fa8787004c64843b980261572050c01301410ec601893ae873f00c48554377802645621b3c0130f590d7e018955286bb00c49bf43418026500a191c03125110c76009887e862b004c6b7430180624d7a17bc03122c90bd601893be85e700c49eb42e9806250c216fc03128a90b3e018940c857b00c4a0242ad8026510a13bc031261109c6009869484df004c311426d80620d9a048c031012109960098cae847f004c527423b8026230a11cc013189908d60098cb8845f004c817421780262262102c0131ca107ce0098e9283bf004c65841dd806229420d6c01311f5060e00988fc82df004c327416380622dea0aec0131205056e00988fe82a700c40ef414780622c4a09ec03115c904ee0188b38824300c45ba410d80622d8a078c031170502f60188b48816b00c436140ad8026) (ReplayFast.packedGroup 6 0x67401081af013e1dc40dd8115027a02f41d8808905ea058c07587cf0ea2089410b8277189e0ce4a5c853d088d0456000800301c6067401081bb0122027c2c881af128e1dc411381c90f9e313c1948b4515c216549658da117ba19cc5238115088e04c4a5c41c9835e30bc57790ff048d06ee4a394d103f600fc289851904b60ed400c41af95da0ca459a419d8ebe03e41c48359033a183c70a84c90a9213c41ec825a81c7038c0d5c2c701e1038e04f8091000600040d5814702420ec403681a902c61d4407141a9928e1fac2c8807f065607d428c832d035106ae4a380010fd616440d58a2916062c345808b050c020fdc1e684270be60b44416825b161e01fc0fa85190e8106ae0029383164228b458c8247162d06067a881808353096c3a04181800a2c8457583291645027e00180010137251c28593f506560cb412d4091800601ee0f7800080430cbc05d8947254606aa001c0210006000404d802100f6069c048827d0402054c00080030faa0cbc1264091804200040018091013703b402a40918002027c02a40218042000c04d8090819b11b41bf8263019a18f418f86df0359026e51e810d161201240a18b2e812300845b28a3d021a2c2400080030faa1d7403d8b2f000a0d5458e818101da026c0488b5e830304340028b1d165e0d5451e87d50eba027c5af8061012320b459f8e6704c60a22010c02103ba03c4048807b0276031e33a80b905c50246010814701e2077400080030faa1d7403d813b018e22f403680ed0136058c05e8301076202441e280a1079a0c841998259023a0ddc1d940c7827603c40ee87d50eba027c0b180c700da098c1998061017a0ec4048837705ce053612c858280c322cc52c85bb00c1031e05f8edb017902fe26084a880933fd4000402180061e5c03d8021025e2cec52a8269162900860008003004202fc076807b0faa1d7404d804916760e7c58a8b7d1c3217240af882b06a60b840638216809301241048b02809304dc2e98048826f2cd42208b44813722cc66b8a6906b2053404d851f00c104be33c86cb073a06b40508457045e016c04781cb08a502fe0008003004203b445e938f017e44a2076c1810fc9008600080030faa1d7403d802116760e7c58a82951bde057ca2e83f510962df4594882b04ea04bc07690130a5104be52a8e19169606fc12c83770f5503b61f380608043000419787d50eba0ae404f80210096174c344844104ea090c3628061168a0124582406199ae13041ac8019030a0b7429b81a90a8e02d2010c02116022ae4030402198aa008204fc84d06f21594803407b80023fd400140618ba600845808b0f1dee0aaa010c005013d000e0008003004222f403d8201034e0154103875f04fa054c34480ed00c2071c18b82811ab503b62cb86cb035a20dc1cb4061898203e4076840125460a3c26b885300c103b626081c901820c9c2dd407b8042000c000877100f62ddc59d80f116ca29541cf8b1515fe4e3c3e7835502be0b841f4884b01da2df44158a3b26460dfc15f84ed093226d4990407b804222f4001800100f604dc5ae8b09021a28f458e8af30f9e0d54111875f028649dc11980cd025e0ee40f8831f056e4b2c59f41438cfe165c6a787f6826f000c010807b000204dc17b8147024202243e781bb0f9e0f8c0ee87fd0ebe11e4199826727d603341f6841f060a06744ea8837053e06ba09bc003004201ec00087710d12327c220815f07d204dc0a18b0d15d2114c58283290d8a1b2c58784c10181050e344815f07d20b8464f877104c203b43b88142844f03ac28b81eb86522b3a09bc68902be0b841178457193e22f457594c116021f3c1948261102214fc81f85c70b9e224c075835722c211f203dcb03027628c45978b3315da1f3c13083e3283a08cc066812f10020c7c15b86e713260a2c81f813703d5008600180210402069c0d2800100f60154197827d02a61fb43af8333049a089c10c8317035a0a0620f8837033909a680987f6849b1b2c3448242844f1d7c26081c907d24a8c1ad8485044e15343ca41c9898203e40608ccd09d216ec269835910a60c6203dc27d02a61a241464021800600043b8802116ee2cec0788b6514aa0e7c58a906717a22ca4a2e815f05c20fa442580ed16fa1d441bf8785147626a44eb84ed00f61664135838310020724217808b107a0a9c18a40ed8ffa204429d853f0e36171c36285930b2e030206fc13b000a2c5a010c0030042012c0768c2f01be2d74584810d167e399c123c3cd06aa08cc1f5905b0be5087e33f8d530fed037e00180ed0042012c19780010fda1dc406f804d0882050c58240df985e1ff423c821f024202f4180809101be02841be8366843f03e4344815f04860fa43628ccd09920302076c0210006012c076821f16be412c51e810d16122d742fa8eb306aa20ac41682b7066608cc51d8511083213b210fc04b01da28f40868b0916ba00043af8333046603340f8867f0b2e14a450d8bd104dd07c62f584c101f2005c20f819d10a616ec1c981f10181067607c860f103a206c147824f058613ac200821e81db17ac19780010fda1dc40ce81dd028e04841f180ed02c61d449a98f1d0dae0ccc1f6837b042e0c1465f859913aa131a076c7fd0ebe11e426080f901da1b14060853703e30b742a392a281db06b412188370ce6)) (q (ReplayFast.packedGroup 6 0x12e421e81b30a0e1634232400180060f4401e800301de001400080bd004a17540904025845a1674199803480030014001800103fe001401e800301de00cc11680250b560b5401f8b3320722b7a01fc5ab010e2cd481c8ae0804b01ec002c03d000603bc019822d000200942d58005017a04ec0b1810d06661b1c273812110aa22bc8388ca6800b00f400180ef006608b400280010ee2000c116803301de00f401f80250b56022c0228b32811716ac043c33309cd011633f8d4f0a5100960008025008a3fd40904045800603bc199822d007a02f42ce80358066022a012c03d000603bc019822d004a001678f8004804b00043b88003045a00cc077803d007e00140128a451686005c5ae402580021dc4001822d006603bc01e803f0ea2174c012846d0666139c2ce8b3f15de1f3c99182671b021e9c2b1809c804b12d421a87eb045a0ccc273859d167e19e452b83e9004a4bd401a403f96be29245a286790d8e167410281b502de14d4408403d82ca000a016cadf09ce2b82002c00518aa2c745918b19002f1b1c2bf4003805a000401f80d9007e2c5400b803d012216ac59d8087000200b4001804501da2df407980f10cfe0ccc053403f810e0edc048803d005a1e5c00b803f0b5605742e986db04ca0a1c1e68e7d01423be475d800d029a0d0a01fc087002e00f4048802d0006000402280ed00aa00043b880cd028e02f409d81630db60ccc01f8673086e128a066c1330ba614a458180cd1669029e10b880702dd021e048803d005a1e5c00b8087014e0b342d5815d0db60c9414340878002000c016809f002e00f40488151035604cc02a85ab010e07740a3806d017a04ec044845d02c5021e294808716050546000800302a200b20aec5ab017a2c1456b90391655050e73e80bc814f03c40538b14825b473c7a240eb8b22189c26a8557259d00f60008003005a045401e4087800a28b40a18b16807b251c3ea83d711661d7422a402d807a00b400b80030002021c0488153034e19fc0e381a501d6354c0d040eb928e53440fd804501d6076c02a84330fd6183c2708795096e12b418840eb8fd603aa01ec02d002e000c000803d162a021c5a5812d0326167407885910fd607bc59d867f1b66353c24e8ae703121494a68412d81e207bc59d867f1fd203c40f78b3b0cfe1fac2c88b4b29a201142b58575031212746d94087805a057400b403d805a005c0018001010e051c586812d0079057600180210001021e0018947005a0edc00b80010b221fac0f7808703ba048409d8021017a1b6c0ae807f1ea217040dc8089106e1f3c86c90d1297212fc22781890ce6127401f827682bb000401080bd0db607bc09d85970242077417a81631ea202243e784e71d761314261834f08860572010c1150041021e0018001005a005c043812d800604542198001032607d43f58947024a28dc1f4846f0b820cb47c78de1006a094c2568794824b07bc4a38b2b0db6170441b81ac810f07bc010803d148a2ccc10f8b42807b00843f5807f128e3d4409891cf168a0ca457740218fd6251c0108087024a014c01e80bb18de4a8a092c0210c4e07bc3f58591128e14148f784d108c6006419381248177251ca6881fb236e0102043c0210c4e07bc4a380bb065e3e2423181f919660492016c02d0356021c00b8003025a2c042a28b05022b07d44a38591022904b60438003002e00040968005128e07d42c88115017a04840ee8f510b82022441b829e825b07d44a3806d145a01ec58b8591022a087c58c41158dee367a043c087005903ae03f805481bf38548894087800600040f78017010e03c458a8b29214e2cea043c0030002005c043814700da07bc09d8597066a04843f5807f0117139c0b140878006021c0458b0d00022c0451487eb0ce601fc58780df0f9e0e1206fc15f07e6109c3dd408b80021fac03f8180810f021c001800103de1fac00b807f007e022c58a8b0528f2473a045c08b01e2029e5948ae715922cea045c5ab01160cd4002812102c61d44053408b9632530c8e7408780060004010c6270b22251c39d8041064e0caa00bc0010042000c00b808387f206ec04181f50a3210cc0c2850f03c604b41a64083928e1f5447a808703f2020a043c9470faa23d402480839102220c2c793728093251c27e840102e2020a022c94701764a8c4364017835600840018049002e2c145808001013e2c3c022892115a101165828147145200040758b030c0220b41fb83cd0be610944208eb2802f00043ea875d0e2e17ac0228ad116020b3421283ed1466005a024c00300920082022c4c1116618ac022404987f2012405e8087027a0b3c89f40878b22251ca68803f0a32096c47a9112809301241fc8001013e001406f8c2f06aa2c8c9c18b19105620b415b8289010e022c11c40eb89de251c3ea91010a323a8a071c23906fd01165fa80450829027e3ea87e529fe0db2010c02101c6000c000819d00a9008607180910006000404f8b1501e22ddc3b8819d16fa00843a88aff0f9e026c5a58e1914760cdc19c9323188e38645a580f116761c5c0dd8ae71fd203ac5ee86910382111c3749080813f038c0018001013e2c340ce8b0f00420ca4574409f81c602440018001033a027c522812116e22ccc04d8b430b2a4b2c1e28355105a0f3411c82b6813f024407180010006) (q (ReplayFast.packedGroup 6 0xd2480093d30552418411880410f1a177468a8b690e7903860008015007a01142ed93cf01b3033c93b8fe4819f027406c40ad806a005202ed4ed03860cec2128fe5015a345c02e4045813a005403d80451632033c58b92cb01c20b2c51b40e1819e00040948b1d1642176c575832903522c8a067c1ef01ed01ee0008b210f9e176c5754045945a011458b807b014b19fc51b859705c21784055407b802a011404d8b1d05be057c22b809d16420f8c10d8233063d011600080150b52011458e861f15222ea40008077081e09442ed832d24321adc5f48349012a4f4a022c09d145a036401a403d80020e9431284e4806b000425c83a9010e08c200ac015006a048403680f1015202f43a4833b09ea085a01cc33b0236085c2d0859f178e472c89a842304d6075c29987a31ee620ec04940358002005401a8b6f163e2d04490800915b900d600a803516ee29545a58b290e920cec251831d1676085c57f88310b2616842ce859f05b209ac3ba83b3135a209416d882f01de0adc1f4815f032a0ab201ac015006a038401a8039002a1f2c4a788311be607dc02240358072005401a8b2116862ccc26c833b084a128c3a583ed04e100d601c80150e921f2c4a788311be600dc01a8717007a011658c938300f62c5a01ac7cb1be620c44a78015014a00d40224039802a00e406780e1964215145a140cf8002005401c80cf0f96253c0fb8b1906ca1b6c7068ad2819f027430183af11f24f8c82f83030cf2114a01cc001002a0c6c01c84ef28c6033c5908b4312422b7a067c039063613bc38b87490f96253c4188037019e00f6061803d0f6e0fcc0a3815e819f0004a31801516322b4c31981390bc607948e940cd800218cc203403980020c6c00a815d074603cc01c808da6ba4f3201cc0151d8a20c418d818d0f960c0c41c8039006a2d7a032c69307e6057a022cb3f165e399c03d4015808a00542f5812100da03c4054808d02761d2438b833b042e165c06140458bd6011438b806516ce2dbc58f8a41019a030e212833b019e0bf2032c045002a030c5bb8b3b16521d2419d82170b2e0192061c0450e2e00542f580e1148a2c8459981131062030c3fb41139642109419d93cd019f0fb411a80ce81c3011441780e10f96253c0fb806481c31f2c418894f008a005458b80650157027451b820d144d01a6000850b128e07ec1d2862b06de1cfa032c0010a160b6c4a386270b22045427f8743014e11841b74045813a00540328b6716de2d6c58f8a4127ca2cc49a5842700be0f8c19d8fe5136620e40af84690c1a0112032c01501c22ddc59d8b6514aa2ca43a487cb104a2ae4417833b1062019415b80ab042e282403484ec81c300540708b2116ba2ccc41886891572017c417822f06760542070c0150bd61d243e583031be620c401b80a502b200d482f833b019f08ec35e40c38b2e19fc513841b01c2006a053c2db1c2a221a052c09d16422c7416f8b1f1be60f8c0af821b08ae0c7a00ac11f002a048403680f101120b3ca594015823e4a444a7801516ee2ca45b78aff090e0cec3a4826710622e5c05583871b02085c21185630902030c3738321014a0eca00ac11f2522253c05385eb002a033c00880cd15ee4f34228833b1d8a3f944d986df07da023c12f811302f30d0c55483ce819f045406740158002187c2d485eb09de142c7bc82db002a14dc0bc840707b64ec412282bb0eda4242067cb2115d6251c1948b231c2a033a0c1c0010496090492f839a82df000419783a30c3e4b244e08c790b1e1aac30481f51a2a4e8c7098298823f3d4405340cd802207dc50d93e5067610947f2800b07860d8a053c5eb011a0334948894f02ba029c5908b29163a2c7c50d883100be047c3db415da522253c0ae816f16ee2d944a98aff090e1d2419d882f157220c46c08b97057e06062b1866c82df4a444a7816f16ce513457a416f906205bc5ae93cd105e2ae477b833b07da1b5431a416f906200d4a268af282bb4a444a78b2116522c7458f829b106220bc02f83e30f6e0c7c34789df0816057a046c1dd024201b407880a9021a0b3c3e5874906760a6c6428183046a3c7477b8fe513660234175800b06c626c44c8840307f644343c040cd8b5203cc0a680a7088a1f2c52280cd16ed029e0538b6f209e2d6a053c94f014e0fc41f9815916ee1d2419d882f104a02ac10b82d305ca17b4503806882b307dc5ae86cb279905360008159010f14bc89640398ffa253c01c8b6716b6109c1f18ef706763f944d98425068609ac68b898d1356021a01cc0010ffa16f4418814d07d20fcc17888a7066200e45ae93cd105e3bdc36a815187da2af201cc831047600e20a6c83102be15040a68ab9006a0b949e68a070daa0cec1f688471d89053624a8147832a1e42079cb21145a2ca458e8b1f0e921f2c418803700be1edc347815f05b60fa408f80ef80020e8c17880ef113e285c04c84d7202103be00083a305e20cbc453870f0692134c26d9011053103b604e8b6f16b6036633c85c4819b07dc0978b5c814f057c33c868516ba28f45b281c516b502761a8800081230ffc78a408ba53a095a008c4290021021e15783fa80f70fdc1444045822609ba01fc5490782006201ec6e50852435a00ac4c10721000600a8000806b2ae477b8038804b19e4597400580a6000e3f586210752) (ReplayFast.packedGroup 6 0x59a02ec0010eba546a00bc017000a175402e406780021f7c3ae951b1d3201e427e806a80bb00040028017001200e42c8805d1ce2014c07a806680d700043ef875d2a363a6403c81f9128e082c0b888f500320c9c1d3406780021f7c3ae951b1d3201e4959851503f2251c01685c11d4638b48038837093a09241b58175036e19cc12d85ab025a171c59d405d800a005c27c82da80831f7c751403d80023e240b4916680731f7c08a80eb00d60102016cf510331005e0008005002e00cc05982da802f000400287df002e00249e7805d005a00e401e875d1ce2019c03a892116ca487459d407586762d2c59f8b451d8a28cc31e845880cf1f7c42687e5200e38e418684090dc6137c158403d807a24845b28b6f16760e7c70c8d8280bb000400287df1166135416b82db0eba2e4c8054017800200143ef8ff50012005c9e7802d007200f408d892116ca2dbc16d8ab9239609744268295091e53b441784bf04be17e43ba8176807b2d2c59f8b410c2a20c477b882f157210941f682bf046a0d0a01ccae715b63b6c56b402d96522b4ca258b19035a36b47b98837097e1bbc2f840179fea25ea002c01702420014036802d06763d4401c803302c608b40f7803c807302243e7833b00ba04f401981630ea2077411688f3007202f4033803c80bb00040198163045a0d9401e402d802e00140368001021a00cc0b18121045a023c09e802d0bb6014c19d803d0006388405e403d832204ea016c121011e04f4019816303ba08b405487cb005a0224414849f0b4a168c08b402d800224c40198163045a0cbc03a8323016e0cec4e08c79017a139c20881fd03a2164c2cb8f651c22188409d4017800202340028033045a176c01e87c900f6023c00b81ef0b2205942d5802d00ba2ccc19d867f045a07bc0b285ab042e171c3a38ff080bb16ac3e487cf15da2bbc33f8092802f00f40028033045a01743e78a4516e22d7400b816516850176000808d0bb60014019822d15e6289457c801702ca2bba01ec08d000a017403f8001007a2b7c2ed822d0fd607bc2c88b3302ca16ac33f8b430127046c6d9849d1aea062203fc05d000a00cc5b88a45045a2d7400b8093168500f60008931074a00f40fd8943020211c49bc8e870b1642c454688730f1500f6099803316e229141168b5d002e2d0c3fb803d16650176000800500ba023c04685db006608b40f781650b5601fc016894b016900b619d802c816b2be45a2833b0b6101fe62b85ab00fe2c6202ec001011e02342ed8005006608b404980b500ba2cfc2ce80d280bb4f3c002822d1572030c3028017092e2bbc133805c81872b8400b8ad6816b117c58e409382ca0012047c009000102362bd800480ff2c8c58b926f015d019e30f800118522a441b2893111621bd45088d3318ba103c196841d138e019c933812b08962a0203ac7f91a410116000875f049e0d2445384c90492407a00ace2b0219002e09d80f1021a411c23c4005800a01b400a80010242176c044944d01e10016000804500162ca452a8b77002a1dc42ed8aff000a01d44a3807f169604c414f407f86762cec2cb807f09ce2df2002c001001600542ed8aff008a2ca45bb833b000a07bc5a5859d14aa2d9414f82170f3a3fe2002c0010bb600f40778004808b00040058b2916ee00543b885db15fe0cec02280750136386451d81a916f901d659d826706761f3c52a8b6507924fac0af842108460fcc1f8805d102214ec29f871b0b8e024c923405d81fa4d840c0938a808b00042ed830b16ee2bfc133833b14aa2d949f584210846472c01a8b4b023a1c6418e400b8002002c02280150ee2176c02e808d00ea16ac62b801101b219fc0328a370b8e14fc0614075800200540c6812d106e023c03a8411020e1abc24180ff0bce12cc1a493d30f0e229a047c001128e023c25d84b303da0d243c493d30bae1e0a047c001128e087404790610bce179492f87332225023e000821d0f26094492f9088811b10941d7405d808a01744a3801502623b1202ec001001602340c680150bb601143f58009279e01743af878d01aa38d412484c90169002e000800b0002130404787c9008a00543b885db0136002405680d9279e01944d98111016a04fc77b868902be030c415853f207e2b8409a85ce81870fc415b8811084a18f475940b580021d7c1b08e391d321e3425683d5016a092407d817d01b502b60008b8920c20ea2047c001011e002e0568045002a176c061800b00a60364032867f146e165c1f880f3128e1fac313859106561704282832709ed03ce3b887fd279e1a0c2e340d99666438c5c2407f8fd6045403f400b802217ac099800a818700042ed85eb0186016c06c40c38022002a047c5eb008a023c38b80c280bb109c09f8ab900b9002e212800b1d89038600092b300f209440a48000811f00040228009279e03845ae93cd15723bdc36a833b1d8a0fb41a180fd011d038600080ad002a011400493cf0bb6014c3f584c1084e038405a818f01e604fc02ecef707c60d0c4c689ab01fa513402e40f3800201cc3f584c10ebe38e43c684ad07aa092407d817d2962036a070c7eb096e3a642c68e390e8e140425f8726816b00049598079016a09441b0951b0f2a228ca8983c6815b005405680e101df00042d4861f15222ea403b840f04a2251c19686b705de)))) (q (q (ReplayFast.packedGroup 6 0x32c20b80bc801b00bc02c808902420014133808f008600cc07880a9027a07741db829b1d160ee411b8417064202f461d82c1021a1b2c642800f098e17b400640598066001403181cb0309010e01980050086079418d80590222029c0608531182100be2bd802e811710cc2874087822e378c051853680ef153c00240018636001404788b303a2078c62880870ece4a8c00040758eca2134915925f1eba0332017c2db00ee03643cb80050ffa1d94426922b011601d400e802f16760a1c59540758116023c03a805300ee03640028091042603e4058c12905fe0d62045c07500ee21340028765022202c47ae808a80eb0364002804b005e005c03a40d981b20b6a081c0050222023c08b87e101320cbc66181b706b2251c0f683e081b3001403b80d38eca2134027d22b024e3d741ac81b9020e013a065c765116616a40cc81c880ef15ec03b82da816f2cec0d78b32814f0c6c08b8111031a078c0ea8ac1020501de03b80a7016e023c0178ad51676105c59540b7800a036426480f9011e029c05b8111018204a4362841f02b62bfc5bb8ae71696099c1d540a7800a044405b8077002e02440d8894703e2023c08b81150b22189c70a8019014e1d0c7ae871308c2032a048c02f1462034c59d4077816e00140f88111022e01dc0c68f390306385400c8f5d01fe02540ea813303722b04048881f0ace4da20c1c111030610cc2584085811e09fc59f86db16c901de05b8005129e0edc00b808502be0b04076882f0286063c3108077037502163398621037501de23280770a8e15343be8084837700140dd8f5d058a060c70a40b785b600cc16d8005038a079c025802f00eb001404780fb022201d407c80c102521b1405b41e783ce0b6a003c32f000e08aa0f8c4310586065a0f3c005038a012c0f3802f8b2e19fc00283b702be171c170802f015714fc05541e7802e00120e2c2db0066079c16d800500c606160848185037206340e241ed9cd204aa0f3c2db039716a40028063022e044407d8109013206e40e981cb095e1474a4e41e58636001408b829d0131051e2978527028e040403c41e3822e0c6c45341038eda11aa000c103000107861b9800083b7080c00041d98b6600020ebc36f000107561518000824f049c00041d385e200020e8c4730001072e18380008297052c00041c99e4200020e2c1d90001070e0ea80008383083c00041bd93820002068c0d1000106ee203800083730bb4000409d813a086a0dbc1d3000106d604e84528367271c00041ab86ca00020d2c09d087104260848000833317640004197919e00020cac4830001064e04e82ca810b021400041918a2a00020c4c5db000106161148000830706f4000418186c200020bed061000105e61b4800082eb2f3c0004171990e000204ac095000105be1a4800082db29740004099813200020b4cf6d0001032e065800082cf16fc000415d940a0002031c06300010566552800082a34fb40004149a90600020a3c40d0001050e04e861882833adc00041399eee000209ac70f000104ce54080008263390c000412d99020002095ccfd0001041e083800082532e8c000411f86ea000208ec3710001045e1a2800082271014000411187fa0002082c36b00010406128800081fb092400040fb8746000207bc3a5000103ae0c680ea81e700041a2875f04f616fc79040eb800203642648e3e81c300048458cb481b72bb43e78b32803b096c00e40d795e61f3c5ae401d80020d1400e403f95da1f44598401d81f20364264801d007e135c06b40d9800203e41628ccd0eda05b484540d5a6961f2c15e4093800a005c014407b80020cbc1fe8c87086a24c4a174017800213041fe83450209002659987cb166100160028009011e3dc2004c0010bb600240028033008e0352004c001000a024c0008017011a00141c6800901b2213403d40d9800a035616d80c280f7000419787e1143a4acc06a807b099e37e42478293142d01ee19787e1143a1d9404b808d00f60f2c7ab407b80024acc03d8a1681ab00043f0903b0542154c3f24097800209cc04b4047808e0002069c0cf165d032604483a10279005e0028017011e030e1cc813c8147144c29040178002001400b80928047000419789470b52187c548818302de0a649cc83130146008c0fa81410521005e7a88001000a005c049c0091ee101ce000931300e6038200bc001002e00142ed8009032e024c05fc39915b5024e1cc8ef715722b7c5108add07c60882036c7eb1d8d00e62c388511109005e84380048023078401c4005802200141a5801700da004419d803306be085c116859d02ca02f2008c001002e02fc0028ff5027603c403681dd0f2e0e0409e80c30022165c167833b0126032412c823507da05e2061c0f100ce043476d8ec50b0a02f205fc001002e030c09d80f100da001405f80d300120b3c01c814281a7165c054810d0d9619d41718c850e96079c10b40bf827602fc2db83f906be02f419d84a2817f04ec05480f1017e00a2061c01700da001401680f105fa1b146d48300816f107c0ad9422816b02740af820d0b9d02ce59d812f165d009633f802480d700043b2806b103a093c560834927a6041c359809481270cec21283ed047609c2046ce71000101fe2e6800080f7092c12a4075800213241208a6c80d70c6c3b280770a5e) (ReplayFast.packedGroup 6 0x1408880010f92023c08b808b007201fc01a816b0992061c043403983f20122017c003001e006c00080050262036c01d83b701ae1a2400a805b02be0b8401a802f01564322017c0050222045c0178195023e061c0808158805f0014088808f022e042c01781d9025900d63b0806c805f00043e480dd020a32b200dc0010006001409881110f921d7c0f8818104f63a640b3806d00f206440c1817b003204a42248038801f000c00087c9011e001409881ef015a035c017801b1ee2005402d80348013023c9e78001000a1ff4009867f0fee432451b800f0a7e1dec170881080070004948800500063d4403d4003809a0b6c000804d000600249488005076e001c06a80570aee36cc0af853f0325015e0268003000a000494880070012035400b859700e243243bd80ec809b000405487cb0241000e00092910f92001408b8169021203ec04c8059037203fc09c858d012a067c209807b000601340784003800207149484001800a000c21a819702e20444000808f022e00cc0b2893100ae042c0ca811f02a23a4410a891d236e42ec4604057800624c40198005086a065c0b8822d0002023c00581a3039e39a42aa818b03660204164809502a1002e088811708de46dc1968eeb042a047c0838ce48007000c031800100161f54047813d01e2001408b8021082e019c05e40218276023c09e8005022e039c02f80bd060236fa005c08f000604f4031812101e20004002813105e6015c0058417004202f2031c0011fea000c000800502620224090826702e60d7202fc0830009000e00180010077001404781311ee1000e0318003000a045c000805f0faa00ec59d803700cf0504701405f8006000402f80631676001408b80e716961d743ea921d00ce2d9202fc0030002019c001800100c6001408b80e700be023c9e7807d167e2d7c59781f3078a0fdc071407d80021f543ae808f026e01f422086d11ab6077c56a81551b5a3dcc3e28ef280fb20ac0478001279e00141db8b2b05d220b4716849d0169018e0018ff50001017e0008003004e001201bc08f1656105c56a4027811a1d743f287d5109a0c3471c854f1036123c7728b950915000e000808f000a04c400185bd00be00549e78063004e2ddc57f8b7d16963864133807d015d009e00080050262000c02f808f002a4f3c031803b0122251c38b8111022e00dc5b88b4310560fdc1e284d91b7e08e43628993056e009c16890f504b603743e0811d08c20caa01bc09726a61d442968f1d006e07341bd409795f22d141338dbf053e23e41d54091827e16f40488b7716fa2d2c0df8e19015d02462de813708824a9ca3d40638006000401d809b00be00040028131027e023c00080050262000c02f8015279e1dc41db868902be0b840318b7715fe2df4133882b27164d840a180b5107611dc0f484670e45018e3448005076e115c117809116e220ac11c814313be018a048c689045e115c00283b704660c7c04e405f80060014000803b00af005c075403b811e4f3c00283b70149007629f8142800700040028131011e4f3c00e80b7002a000c017803503de021201ac0cf077d00be18d818d03c6070c0be81470bcd000e00080050262007405b808f00a603bc0018035000100760478001279e001400e8b3b005e00ec5978125033900ee00280cf01d500be0008005002e033c0108b2e80370014098801a803b05cc000401b831a03ca00ac08f15ce2b7c0f58ae0801f165c2494001805e000400a80bc8003023c017813d000204ec002800f0066058c116859703ba3edc0578e210242015c0864015811e00bc09e8001027600140078033045a165c0b18259015222c41de810d071619d4414848d2191004e00e81130029003e017800f007603c4009801b005e023c09e8417002202f200dc717005e0d7c0b1808f000204ec05480c3047e209c41483f9011e04f409d81dd017a0ec412c801b0d2e066c07490f4802700bc05480010276003c0b18827021a03c4047813d03ba017c009823913be20a415b868b00c707a415240618222045c3f080fb00c2025c3b3812d030e0762007c03b0eca00140f88111005e03c4047813d109a003c00a80071eba09e420b80bd02da461a01dc02f024200ec0b180f105ea018c7a882f280c700bc054874901e2000409d81dd021a00dc72d93531e3a1b5c1bd403b800a00bc08880f1011e04f40078015082e00ec05e4007928e07c408880fb000d00ee0178001000a251c09d8111002a02a43a487fd143608dc01d867309fd005608b80f905f20072007c7fd005e03c4000813b0152043423c8092801b107c0ef40018002003c017800d02c6001478f802d005e03c4054808f027a077408680150d96321433d8829085a10fa000c02f011e003c006800102060324044822d02c600b401780bd01e2023c09e81f303ba043418080131b5a02840878f72801f003c0178121001a058c047813d03ba00140888063086a24c40b281bd017a02242ce811b08ea0a7c2fc833d067e20f408c853280c7003c017800d01e20bd400a82f3000a044408b80fb02d204e40ed819e802b00bc00a400f805e003411680f105ea0484054800f237e0222007c005022200bc006822d01e20bd418d8163022e03ec0848099023a14bc04a851b0a721b14689400d811e00bc09e8005022e00cc0788043001a)) (q (ReplayFast.packedGroup 5 0x15348a9400f80020024005800d000e003c0c680550b22045c4a3801f1e72497c0c180de801f00041608054800f00040038054801b00040048157029e1d2400681a70b2e048a006c001001200340e3859d02ae053c3a48122801b000400581ab0342081c0ab820102c2109400688bf0509003607d802280170004004814f040209f4005800d022e0444007850d034d003e000827d0d9605240d081ad106e174431085a9001e04440f8804f11361dac0e9817903062b0400c81c1103d003e08880fb03a6013c70a84330252073c095400d8002002413e82010d960512005c001056a000a004c00100120034000800b034e00240ab814f0e9208041038161001e0a1400884a3038d0046000815700aa0004212806907bd003e000805501f600244a381d7041638547c4400b80020024005800d80260152005c001001213bc4a3820102ae081c005821110ce1ad2005c00900a20634277831b026a0332004c001040209f40048001001603e400b8129001a071a005c00100a90026000827d02ae08041038009034e000c000814f105e0a6c77b83e3063e00040018005029e01940bb400980020584103827d0402055c0058285072a06840ae800880170004103827d04020534004cedb038d0016000823c8007054c000c00b00021f24001805d0eba002400281311d3201e4088808f00a6003c0ee8ff502763c7c078802702c602e4086859101ea06444a39007065603f4224817b01c1002e0078009000a000c78f80f102220774000826d001604ec01e80c70219003e00280031e3e00240078ff50041003e00280031e3e0444004800104da02a4005813b007a00a404980608013000c0028f1f00021f24004800300ba1d7474c8079031e006c00a8011001e16ac00283b718ae009433f85c7003a28da012c0371675005604780151ee2003c00180090f2e009405990cb1c59006e00087c90012000c02e875d1d3201e4007808f002a014c002811701ce017c0bf82130161003e0048ff5000500262bd82db002a0004015803f011e000c16b83471ee2002400d800e80570054000800305ae0d1c047800500863dc403a801a802b000c046857b000a000c005804b022200f400a82db0006023c0028117052a0b5c00d850d017d006e0018797025e021200ac00501ca000a007c0770005002e0818003801e0004019800500061f240478117022205c421a81651262065c005810b023e06540a882151d220c9c76a8ea51181002e047800503de39a4005400f80060004002800f02421f3c0988088801f003c0008003000a04c4017803501b619fc2cb801b076e172400a802b01d2432400e815e806b) (q (ReplayFast.packedGroup 4 0x71a002c001000e031442684dd0002000c00280c50066080400481a7001619fc2cb827d0d960692005c0010012069c00781c70b2a002c00387df0b6e0a5c00881750082022c09140119ea2002a007c00100aa001c26088b30eca213440d84db02de229a005c0010012069c00581a10b860036000806f000d002e00080050006001c3ef8009034e09f4344822d040203dc023814b001608640da400b8c5e130426a838e8013001c7fa800107a2000c0008009029e001c41280d304210026004802d000d0026000800904fa081c100904f0002001c062884d00d50026000800701a20152003c00107a2000402a80070012002c0008003034e19fc3f590cb1c71002e000805502e6001a004c00100aa00040058837000e002410081a9000600040e38d5b04f9002e0038009031a0112004c0010012005c02a400980020154000820704023b1400080070ebe06241428201106e011440d889f09ae0004103842502c2055c1ef80f700e5001e000814f0402055c004800b001a001c14287cd001e00440098df70421004e00081c70db6069c0098dbf0341004e0f885910222045c4a380f71ff6534411580310af215c40f0881a80230024007800b001a001c00081110176014c02a8627022a1644088894703e206c427f80190e8600c426881f900f2) (ReplayFast.packedGroup 1 0x8055000600140038027013d000e00080030012069c13e8007000a1f543ae800d243a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458048 : (runProg 6 (evenMask 217) (s2458048,get4 s2458048 0) p2458048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h54 h58 h59 h64 h91 h96 h100 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458048 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u54 Z2702 54),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z795 1),Z3820,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1510 96),Z2202⟩,⟨⟨(R u7 Z292 7),(R u120 (R Z2906 u118 118) 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z951,Z3966,Z951,Z951⟩,(R u1 Z1655 1),Z2336⟩,⟨⟨Z459,(R (R (R Z3236 u59 59) u64 64) u191 191),Z459,Z459⟩,⟨(R u7 Z1129 7),Z4049,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1848 100),Z2421⟩,⟨⟨Z618,Z3417,Z618,Z618⟩,⟨(R u27 Z1339 27),Z4166,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u100 Z2038 100),(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2751 u118 118) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z835 65),Z3903,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1545 27),(R u100 Z2251 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2942 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3984,Z1003,Z1003⟩,Z1701,Z2360⟩,⟨⟨Z496,Z3291,Z496,Z496⟩,⟨(R u120 Z1193 120),Z4084,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1889,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z653 6),Z3495,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,(R u57 Z2080 57),Z2613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2821,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,Z3925,Z873,Z873⟩,(R u96 Z1614 96),(R u100 Z2267 100)⟩,⟨⟨(R u1 Z382 1),(R Z3100 u122 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1043,Z4006,Z1043,Z1043⟩,Z1757,Z2380⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R u120 Z3307 120),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u54 (R u6 Z1925 6) 54),Z2485⟩,⟨⟨(R u7 Z695 7),Z3610,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u157 157),Z2124,Z2643⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2844,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z902,Z3944,Z902,Z902⟩,(R u96 Z1630 96),Z2311⟩,⟨⟨Z425,(R u54 Z3167 54),Z425,Z425⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4027,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u100 Z1827 100),Z2398⟩,⟨⟨Z576,Z3353,Z576,Z576⟩,⟨(R (R Z1294 u58 58) u154 154),Z4144,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u7 Z1976 7),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z732 71),Z3690,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),Z2165,(R u120 Z2680 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u54 Z2707 54),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3825,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2211⟩,⟨⟨(R u7 Z296 7),(R u120 Z2910 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z975 u148 148),Z3970,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1661 u161 161),Z2341⟩,⟨⟨Z468,Z3244,Z468,Z468⟩,⟨(R u71 Z1144 71),Z4055,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2427⟩,⟨⟨(R Z627 u69 69),Z3427,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u120 Z2045 120),Z2583⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u54 Z2760 54),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z847,Z3907,Z847,Z847⟩,Z1550,Z2255⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3026 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z3994,Z1019,Z1019⟩,(R u100 Z1720 100),Z2365⟩,⟨⟨Z513,(R u120 Z3295 120),Z513,Z513⟩,⟨(R u96 Z1200 96),Z4089,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1900 u69 69),Z2464⟩,⟨⟨(R u70 Z668 70),Z3517,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,(R u121 Z2093 121),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2830 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z880,Z3929,Z880,Z880⟩,(R u96 Z1618 96),Z2276⟩,⟨⟨(R Z391 u137 137),(R u57 Z3106 57),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1053 u69 69),Z4012,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1769 u36 36),Z2384⟩,⟨⟨Z556,Z3317,Z556,Z556⟩,⟨(R u121 Z1252 121),Z4130,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1944 70),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z703 7),Z3633,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2647⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2849,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u27 Z909 27),Z3948,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u96 Z1634 96),(R Z2323 u125 125)⟩,⟨⟨Z434,(R (R (R Z3206 u118 118) u122 122) u125 125),Z434,Z434⟩,⟨(R u70 Z1095 70),Z4032,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1832 100),Z2406⟩,⟨⟨Z580,Z3376,Z580,Z580⟩,⟨Z1307,Z4148,Z1307,Z1307⟩,(R u71 Z1991 71),(R u121 Z2529 121)⟩,⟨⟨Z752,Z3746,Z752,Z752⟩,Z1481,(R Z2169 u122 122),(R u120 Z2684 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2726 u181 181),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z814 u145 145),Z3895,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1519 96),Z2216⟩,⟨⟨(R u71 Z302 71),(R u57 Z2925 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z979,Z3976,Z979,Z979⟩,(R u65 Z1676 65),Z2346⟩,⟨⟨Z474,Z3255,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4060,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),Z2432⟩,⟨⟨(R u6 Z638 6),Z3446,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1378 27),(R u120 (R u100 Z2054 100) 120),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u54 Z2771 54),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z856,Z3917,Z856,Z856⟩,(R u96 Z1562 96),Z2259⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3037 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1028 u5 5),Z3998,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1725,Z2369⟩,⟨⟨(R Z526 u91 91),(R u120 (R u96 Z3299 96) 120),(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1216,Z4116,Z1216,Z1216⟩,(R u6 Z1909 6),Z2471⟩,⟨⟨(R u70 Z676 70),Z3524,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1420 96),(R u121 Z2102 121),Z2632⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u120 Z2835 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z889,Z3935,Z889,Z889⟩,(R u96 Z1622 96),(R Z2298 u173 173)⟩,⟨⟨(R u65 Z405 65),(R u57 Z3116 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,(R u100 Z1777 100),Z2388⟩,⟨⟨Z563,Z3321,Z563,Z563⟩,⟨Z1269,Z4134,Z1269,Z1269⟩,Z1958,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z717 71),Z3644,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1459,Z2144,Z2662⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2891 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z925,Z3958,Z925,Z925⟩,(R u96 Z1638 96),(R Z2328 u125 125)⟩,⟨⟨Z443,(R (R Z3210 u118 118) u122 122),Z443,Z443⟩,⟨Z1110,Z4039,Z1110,Z1110⟩,(R u100 Z1837 100),Z2412⟩,⟨⟨(R Z601 u5 5),Z3384,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1318 u122 122),Z4153,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1999 71),Z2541⟩,⟨⟨(R u96 Z771 96),Z3757,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1490,Z2185,Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z828 65),Z3899,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2220⟩,⟨⟨(R u71 Z310 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3980,Z999,Z999⟩,(R u65 Z1685 65),Z2356⟩,⟨⟨Z481,(R Z3259 u125 125),Z481,Z481⟩,⟨Z1158,Z4080,Z1158,Z1158⟩,Z1881,Z2439⟩,⟨⟨(R u6 Z647 6),Z3472,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1385 27),(R u57 Z2072 57),Z2598⟩⟩,⟨⟨⟨Z88,Z2817,Z88,Z88⟩,⟨Z866,Z3921,Z866,Z866⟩,(R u96 Z1570 96),(R u100 Z2263 100)⟩,⟨⟨(R u1 Z373 1),Z3086,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4002,Z1035,Z1035⟩,(R u100 Z1733 100),Z2376⟩,⟨⟨Z533,(R u96 Z3303 96),Z533,Z533⟩,⟨(R u57 Z1226 57),Z4121,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),Z2476⟩,⟨⟨Z686,Z3598,Z686,Z686⟩,Z1431,(R u121 Z2109 121),Z2639⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2839 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z896,Z3940,Z896,Z896⟩,(R u96 Z1626 96),(R Z2302 u173 173)⟩,⟨⟨(R u65 Z412 65),(R u57 Z3123 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1786,Z2393⟩,⟨⟨Z569,Z3327,Z569,Z569⟩,⟨(R Z1290 u154 154),Z4139,(R Z1290 u154 154),(R Z1290 u154 154)⟩,(R u7 Z1968 7),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z726 71),Z3663,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1466,Z2154,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2895 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z945 u91 91),Z3962,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1647 1),Z2332⟩,⟨⟨Z451,Z3231,Z451,Z451⟩,⟨(R u7 Z1122 7),Z4043,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1842 100),Z2416⟩,⟨⟨Z610,Z3390,Z610,Z610⟩,⟨(R u27 Z1327 27),Z4159,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u71 Z2004 71),Z2551⟩,⟨⟨(R u96 Z781 96),Z3810,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1502 u32 32),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 (R u100 Z2692 100) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u54 Z2703 54),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3821,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1511 96),Z2203⟩,⟨⟨(R u7 Z293 7),(R u120 (R Z2907 u118 118) 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z954,Z3967,Z954,Z954⟩,(R u1 Z1656 1),Z2337⟩,⟨⟨Z460,(R (R Z3237 u59 59) u191 191),Z460,Z460⟩,⟨(R u7 Z1130 7),Z4052,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1849 100),Z2422⟩,⟨⟨Z619,Z3422,Z619,Z619⟩,⟨(R (R (R u27 Z1344 27) u59 59) u155 155),Z4167,(R (R (R u27 Z1344 27) u59 59) u155 155),(R (R (R u27 Z1344 27) u59 59) u155 155)⟩,(R u120 Z2040 120),Z2570⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2752 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z837 65),Z3904,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1546 27),Z2252⟩,⟨⟨Z315,(R u121 Z2943 121),Z315,Z315⟩,⟨Z1004,Z3987,Z1004,Z1004⟩,Z1710,Z2361⟩,⟨⟨Z501,(R u120 Z3292 120),Z501,Z501⟩,⟨(R u96 Z1194 96),Z4085,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1890,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z661 70),Z3500,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1412 96),(R u57 Z2081 57),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z875,Z3926,Z875,Z875⟩,(R u96 Z1615 96),Z2268⟩,⟨⟨(R u1 Z383 1),(R Z3101 u122 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z4009,Z1045,Z1045⟩,Z1760,Z2381⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R u120 (R u96 Z3308 96) 120),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u57 Z1235 57),Z4126,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1935 70),Z2486⟩,⟨⟨(R u7 Z697 7),Z3611,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u157 157),Z2126,Z2644⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2845,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u27 Z903 27),Z3945,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1631 96),Z2315⟩,⟨⟨Z428,(R u54 Z3178 54),Z428,Z428⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1828 100),Z2399⟩,⟨⟨Z577,Z3372,Z577,Z577⟩,⟨(R (R Z1295 u58 58) u154 154),Z4145,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u7 Z1977 7),(R u121 Z2523 121)⟩,⟨⟨Z735,Z3696,Z735,Z735⟩,(R Z1478 u125 125),(R Z2166 u122 122),(R u100 Z2681 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2712,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3854,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,Z2213⟩,⟨⟨(R u7 Z297 7),(R u120 (R Z2911 u118 118) 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z976 u148 148),Z3973,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u65 Z1670 65),Z2342⟩,⟨⟨Z469,Z3245,Z469,Z469⟩,⟨(R u71 Z1146 71),Z4056,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,Z2429⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u100 Z2048 100),(R (R Z2588 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u54 Z2761 54),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z849,Z3908,Z849,Z849⟩,(R u27 Z1552 27),Z2256⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3027 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z3995,Z1022,Z1022⟩,(R u100 Z1721 100),Z2366⟩,⟨⟨(R Z521 u91 91),Z3296,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u120 Z1202 120),Z4113,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1901 u69 69),Z2466⟩,⟨⟨(R u70 Z670 70),Z3519,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R u121 Z2096 121),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨Z141,(R Z2831 u56 56),Z141,Z141⟩,⟨Z882,Z3930,Z882,Z882⟩,(R u96 Z1619 96),Z2280⟩,⟨⟨(R u65 Z396 65),(R u57 Z3110 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),Z4013,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1773 100),Z2385⟩,⟨⟨Z557,Z3318,Z557,Z557⟩,⟨(R u121 Z1260 121),Z4131,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1946 70),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z704 7),Z3635,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1455,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2649⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2850,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u27 Z913 27),Z3951,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1635 96),(R Z2325 u125 125)⟩,⟨⟨Z437,(R (R Z3207 u122 122) u125 125),Z437,Z437⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1833 100),Z2409⟩,⟨⟨Z590,Z3378,Z590,Z590⟩,⟨Z1309,Z4150,Z1309,Z1309⟩,(R u71 Z1993 71),(R u121 Z2531 121)⟩,⟨⟨(R Z760 u32 32),Z3749,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1486,Z2170,(R u120 (R u100 Z2685 100) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3896,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1520 96),Z2217⟩,⟨⟨(R u71 Z303 71),(R u57 Z2926 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z980,Z3977,Z980,Z980⟩,(R u65 Z1679 65),Z2348⟩,⟨⟨(R u27 Z477 27),Z3256,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1153 71),Z4061,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),Z2433⟩,⟨⟨(R u6 Z641 6),Z3469,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1379 27),Z2064,(R (R Z2592 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u54 Z2776 54) u56 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z858,Z3918,Z858,Z858⟩,(R u96 Z1563 96),(R u100 Z2260 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3039 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1031,Z3999,Z1031,Z1031⟩,Z1727,Z2371⟩,⟨⟨Z527,(R u96 Z3300 96),Z527,Z527⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4117,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1912 6),Z2472⟩,⟨⟨(R u70 Z677 70),Z3545,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,(R u121 Z2104 121),Z2633⟩⟩,⟨⟨⟨Z188,(R u120 Z2836 120),Z188,Z188⟩,⟨Z892,Z3936,Z892,Z892⟩,(R u96 Z1623 96),(R Z2299 u173 173)⟩,⟨⟨(R u65 Z408 65),(R u57 Z3117 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1778 100),Z2389⟩,⟨⟨Z564,Z3322,Z564,Z564⟩,⟨Z1275,Z4135,Z1275,Z1275⟩,(R u7 Z1962 7),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z720 71),Z3645,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1460,Z2145,(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2892 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z928,Z3959,Z928,Z928⟩,(R u96 Z1639 96),Z2329⟩,⟨⟨Z446,Z3211,Z446,Z446⟩,⟨(R u7 Z1116 7),Z4040,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1838 100),Z2413⟩,⟨⟨(R Z602 u5 5),Z3385,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1319 u122 122),Z4155,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2000 71),(R u54 Z2542 54)⟩,⟨⟨Z772,Z3769,Z772,Z772⟩,Z1491,Z2188,(R u100 Z2689 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2747 u118 118) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3900,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2221⟩,⟨⟨(R u71 Z311 71),(R u121 Z2936 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3981,Z1000,Z1000⟩,Z1687,Z2357⟩,⟨⟨(R u27 Z484 27),(R Z3260 u125 125),(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1163,Z4081,Z1163,Z1163⟩,Z1883,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z648 6),Z3488,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,(R u57 Z2074 57),Z2601⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z868,Z3922,Z868,Z868⟩,Z1575,(R u100 Z2264 100)⟩,⟨⟨(R u1 Z376 1),Z3097,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z4003,Z1037,Z1037⟩,Z1736,Z2377⟩,⟨⟨Z538,(R u120 Z3304 120),Z538,Z538⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4122,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u54 (R u6 Z1921 6) 54),Z2482⟩,⟨⟨(R u7 Z688 7),Z3599,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1434,Z2112,Z2640⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2840 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z897,Z3941,Z897,Z897⟩,(R u96 Z1627 96),Z2303⟩,⟨⟨Z417,(R u57 Z3124 57),Z417,Z417⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4024,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1789,Z2394⟩,⟨⟨Z572,Z3328,Z572,Z572⟩,⟨(R (R Z1291 u58 58) u154 154),Z4140,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u7 Z1971 7),Z2511⟩,⟨⟨(R u71 Z727 71),Z3665,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2156,Z2677⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z2902 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z948 u91 91),Z3963,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1649 1),Z2333⟩,⟨⟨Z453,(R (R (R Z3232 u59 59) u64 64) u191 191),Z453,Z453⟩,⟨(R u7 Z1124 7),Z4045,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1844 100),Z2418⟩,⟨⟨Z612,Z3412,Z612,Z612⟩,⟨(R u27 Z1333 27),Z4160,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2005,(R u54 Z2553 54)⟩,⟨⟨(R u96 Z784 96),Z3816,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1505 u32 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u100 Z2693 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u54 Z2704 54),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z800 1),Z3823,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,Z2204⟩,⟨⟨(R u7 Z294 7),(R u120 (R Z2908 u118 118) 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z972 u148 148),Z3968,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1658 1),Z2339⟩,⟨⟨Z463,Z3242,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4053,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1850 100),Z2424⟩,⟨⟨Z622,Z3424,Z622,Z622⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u100 Z2042 100),Z2571⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u54 Z2758 54),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z840,Z3905,Z840,Z840⟩,(R u27 Z1547 27),Z2253⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2944 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z3988,Z1013,Z1013⟩,(R Z1715 u36 36),Z2362⟩,⟨⟨Z504,Z3293,Z504,Z504⟩,⟨(R u120 Z1196 120),Z4087,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1892,Z2462⟩,⟨⟨(R u70 Z664 70),Z3501,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1413 96),(R u57 Z2083 57),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z876,Z3927,Z876,Z876⟩,(R u96 Z1616 96),(R u100 Z2269 100)⟩,⟨⟨(R u1 Z385 1),(R Z3102 u122 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z4010,Z1048,Z1048⟩,Z1763,Z2382⟩,⟨⟨Z554,(R u96 Z3309 96),Z554,Z554⟩,⟨(R u121 Z1249 121),Z4127,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1938 70),Z2487⟩,⟨⟨(R u7 Z700 7),Z3613,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1452 u157 157),Z2135,Z2645⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2846,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z905,Z3946,Z905,Z905⟩,(R u96 Z1632 96),Z2317⟩,⟨⟨Z431,(R (R (R Z3181 u58 58) u64 64) u190 190),Z431,Z431⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1830 100),Z2401⟩,⟨⟨Z578,Z3373,Z578,Z578⟩,⟨Z1301,Z4146,Z1301,Z1301⟩,(R u7 Z1978 7),(R u121 Z2525 121)⟩,⟨⟨Z739,Z3703,Z739,Z739⟩,(R Z1479 u125 125),(R Z2167 u122 122),Z2682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z808 1),Z3866,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,Z2214⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2923 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z977 u148 148),Z3974,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u65 Z1673 65),Z2343⟩,⟨⟨Z472,Z3247,Z472,Z472⟩,⟨(R u71 Z1148 71),Z4057,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,Z2430⟩,⟨⟨(R Z631 u69 69),Z3443,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1375,(R u120 (R u100 Z2049 100) 120),(R (R Z2589 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u54 Z2762 54),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z850,Z3911,Z850,Z850⟩,(R u27 Z1553 27),(R u100 Z2257 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3028 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z3996,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1722 100),Z2367⟩,⟨⟨(R Z524 u91 91),(R u96 Z3297 96),(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4114,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R Z1902 u69 69),Z2467⟩,⟨⟨(R u70 Z673 70),Z3521,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1418 96),(R u121 Z2098 121),Z2623⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u120 Z2833 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z884,Z3933,Z884,Z884⟩,(R u96 Z1620 96),Z2283⟩,⟨⟨(R u65 Z399 65),(R u57 Z3111 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z4014,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1774 100),Z2386⟩,⟨⟨Z558,Z3319,Z558,Z558⟩,⟨(R u121 Z1261 121),Z4132,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1949 70),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z706 7),Z3641,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,(R (R Z2142 u58 58) u170 170),Z2651⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2858,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u27 Z916 27),Z3952,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1636 96),(R Z2326 u125 125)⟩,⟨⟨Z440,(R (R Z3208 u118 118) u125 125),Z440,Z440⟩,⟨(R u70 Z1100 70),Z4037,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1835 100),Z2410⟩,⟨⟨Z596,Z3380,Z596,Z596⟩,⟨Z1312,Z4151,Z1312,Z1312⟩,(R u71 Z1994 71),(R u121 Z2532 121)⟩,⟨⟨(R Z763 u32 32),Z3750,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1487,Z2181,(R u120 Z2686 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3897,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1522 96),Z2218⟩,⟨⟨(R u71 Z308 71),(R u57 Z2927 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z3978,Z990,Z990⟩,(R u65 Z1682 65),Z2351⟩,⟨⟨Z478,Z3257,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4062,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1876 u5 5),Z2434⟩,⟨⟨(R u6 Z642 6),Z3470,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1383 27),(R u57 Z2067 57),(R (R Z2593 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R u54 Z2777 54) u56 56),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z860,Z3919,Z860,Z860⟩,(R u96 Z1564 96),Z2261⟩,⟨⟨Z368,(R Z3050 u91 91),Z368,Z368⟩,⟨Z1032,Z4000,Z1032,Z1032⟩,(R u100 Z1730 100),Z2372⟩,⟨⟨Z528,(R u120 Z3301 120),Z528,Z528⟩,⟨(R u57 Z1223 57),Z4118,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u54 (R u6 Z1915 6) 54),Z2473⟩,⟨⟨(R u70 Z679 70),Z3546,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1425 u91 91),(R u121 Z2106 121),Z2637⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2837 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z894,Z3937,Z894,Z894⟩,(R u96 Z1624 96),(R Z2300 u173 173)⟩,⟨⟨(R u65 Z409 65),(R u57 Z3118 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1065 6),Z4021,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1780 100),Z2390⟩,⟨⟨Z566,Z3323,Z566,Z566⟩,⟨Z1277,Z4137,Z1277,Z1277⟩,(R u7 Z1965 7),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z721 71),Z3651,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,Z2148,(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2893 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z931,Z3960,Z931,Z931⟩,Z1640,Z2330⟩,⟨⟨Z448,Z3226,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4041,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1839 100),Z2414⟩,⟨⟨Z607,Z3386,Z607,Z607⟩,⟨(R Z1320 u122 122),Z4156,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2002 71),(R u54 Z2547 54)⟩,⟨⟨(R u96 Z775 96),Z3773,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1499,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 (R u100 Z2690 100) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2748 u118 118) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z832 65),Z3901,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1532,Z2222⟩,⟨⟨(R u71 Z312 71),(R u121 Z2937 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3982,Z1001,Z1001⟩,Z1693,Z2358⟩,⟨⟨(R u27 Z490 27),(R Z3261 u125 125),(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4082,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1884,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z650 6),Z3489,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,(R u57 Z2076 57),Z2606⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2819,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z871,Z3923,Z871,Z871⟩,Z1576,Z2265⟩,⟨⟨(R u1 Z377 1),Z3098,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z4004,Z1039,Z1039⟩,Z1744,Z2378⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u120 (R u96 Z3305 96) 120),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4123,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1923 6),Z2483⟩,⟨⟨(R u7 Z691 7),Z3602,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1436,Z2117,Z2641⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2841 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z898,Z3942,Z898,Z898⟩,(R u96 Z1628 96),Z2304⟩,⟨⟨Z421,Z3158,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1798,Z2395⟩,⟨⟨Z574,Z3351,Z574,Z574⟩,⟨(R (R Z1292 u58 58) u154 154),Z4141,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u7 Z1973 7),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z729 71),Z3670,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1471,Z2161,(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z2903 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z949 u91 91),Z3964,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1650 1),Z2334⟩,⟨⟨Z454,(R (R (R Z3233 u59 59) u64 64) u191 191),Z454,Z454⟩,⟨(R u7 Z1126 7),Z4046,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1846 100),Z2419⟩,⟨⟨Z613,Z3413,Z613,Z613⟩,⟨(R u27 Z1334 27),Z4161,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z2011,Z2557⟩,⟨⟨Z787,Z3817,Z787,Z787⟩,(R u96 Z1508 96),(R (R Z2196 u59 59) u171 171),Z2700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u54 Z2706 54),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3824,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2206⟩,⟨⟨(R u7 Z295 7),(R u120 (R Z2909 u118 118) 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z973 u148 148),Z3969,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1659 1),Z2340⟩,⟨⟨Z466,Z3243,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4054,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1851 100),Z2425⟩,⟨⟨Z625,Z3425,Z625,Z625⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u120 (R u100 Z2043 100) 120),Z2577⟩⟩,⟨⟨⟨Z35,(R u54 Z2759 54),Z35,Z35⟩,⟨Z845,Z3906,Z845,Z845⟩,Z1549,(R u100 Z2254 100)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1017,Z3993,Z1017,Z1017⟩,(R Z1716 u36 36),Z2363⟩,⟨⟨Z507,(R u96 Z3294 96),Z507,Z507⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4088,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1895,Z2463⟩,⟨⟨(R u70 Z667 70),Z3505,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1414 96),Z2086,(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2829 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z878,Z3928,Z878,Z878⟩,(R u96 Z1617 96),Z2272⟩,⟨⟨(R u1 Z386 1),(R Z3104 u122 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z4011,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1768 u36 36),Z2383⟩,⟨⟨Z555,(R u120 (R u96 Z3310 96) 120),Z555,Z555⟩,⟨(R u121 Z1251 121),Z4129,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1940 70),Z2488⟩,⟨⟨(R u7 Z701 7),Z3632,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2646⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2847,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u27 Z907 27),Z3947,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1633 96),Z2320⟩,⟨⟨Z433,(R (R (R Z3205 u118 118) u122 122) u125 125),Z433,Z433⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1831 100),Z2404⟩,⟨⟨Z579,Z3375,Z579,Z579⟩,⟨Z1303,Z4147,Z1303,Z1303⟩,(R u71 Z1988 71),(R u121 Z2528 121)⟩,⟨⟨Z746,Z3706,Z746,Z746⟩,(R Z1480 u125 125),(R Z2168 u122 122),(R u100 Z2683 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2719,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z811 1),Z3868,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1518 96),Z2215⟩,⟨⟨(R u71 Z301 71),(R u57 Z2924 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z3975,Z978,Z978⟩,(R u65 Z1675 65),Z2345⟩,⟨⟨Z473,Z3254,Z473,Z473⟩,⟨(R u71 Z1150 71),Z4058,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,Z2431⟩,⟨⟨Z633,Z3445,Z633,Z633⟩,(R u27 Z1377 27),(R u120 Z2051 120),(R Z2590 u118 118)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u54 Z2770 54),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z854,Z3912,Z854,Z854⟩,(R Z1558 u32 32),(R u100 Z2258 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3036 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z3997,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1724,Z2368⟩,⟨⟨(R Z525 u91 91),(R u120 Z3298 120),(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4115,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1905,Z2470⟩,⟨⟨(R u70 Z674 70),Z3522,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1419 96),(R u121 Z2100 121),Z2625⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u120 Z2834 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z886,Z3934,Z886,Z886⟩,(R u96 Z1621 96),(R Z2297 u173 173)⟩,⟨⟨(R u65 Z403 65),(R u57 Z3112 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1056 u69 69),Z4015,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1775 100),Z2387⟩,⟨⟨Z560,Z3320,Z560,Z560⟩,⟨(R Z1263 u91 91),Z4133,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1952 u118 118),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z714 71),Z3642,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2656⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2890 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z921,Z3957,Z921,Z921⟩,(R u96 Z1637 96),(R Z2327 u125 125)⟩,⟨⟨Z442,(R (R (R Z3209 u118 118) u122 122) u125 125),Z442,Z442⟩,⟨(R Z1105 u118 118),Z4038,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u100 Z1836 100),Z2411⟩,⟨⟨Z599,Z3382,Z599,Z599⟩,⟨(R Z1317 u122 122),Z4152,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1997 71),Z2537⟩,⟨⟨(R u96 Z768 96),Z3756,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1488,Z2183,(R u100 Z2687 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2742,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z826 65),Z3898,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1523 96),Z2219⟩,⟨⟨(R u71 Z309 71),(R u57 Z2928 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3979,Z998,Z998⟩,(R u65 Z1684 65),Z2353⟩,⟨⟨(R u27 Z480 27),(R Z3258 u125 125),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1156 71),Z4079,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,Z2435⟩,⟨⟨(R u6 Z644 6),Z3471,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1384 27),(R u57 Z2070 57),Z2594⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2806,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z863,Z3920,Z863,Z863⟩,(R u96 Z1569 96),Z2262⟩,⟨⟨(R u1 Z370 1),Z3052,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z4001,Z1034,Z1034⟩,(R u100 Z1731 100),Z2374⟩,⟨⟨Z532,Z3302,Z532,Z532⟩,⟨(R u57 Z1225 57),Z4120,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),Z2474⟩,⟨⟨Z682,Z3550,Z682,Z682⟩,Z1428,(R u121 Z2107 121),Z2638⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2838 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z895,Z3938,Z895,Z895⟩,(R u96 Z1625 96),(R Z2301 u173 173)⟩,⟨⟨(R u65 Z411 65),(R u57 Z3122 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4022,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1784,Z2392⟩,⟨⟨Z568,Z3324,Z568,Z568⟩,⟨Z1286,Z4138,Z1286,Z1286⟩,(R u7 Z1967 7),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z723 71),Z3661,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1465,Z2152,Z2675⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2894 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z937,Z3961,Z937,Z937⟩,(R u1 Z1644 1),Z2331⟩,⟨⟨Z450,Z3227,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4042,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1841 100),Z2415⟩,⟨⟨Z609,Z3388,Z609,Z609⟩,⟨(R Z1321 u122 122),Z4157,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2003 71),(R u54 Z2548 54)⟩,⟨⟨(R u96 Z777 96),Z3793,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1500,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2691 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2750 u118 118) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z834 65),Z3902,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,Z2250⟩,⟨⟨(R u71 Z313 71),(R u121 Z2938 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3983,Z1002,Z1002⟩,Z1698,Z2359⟩,⟨⟨(R u27 Z493 27),(R Z3263 u125 125),(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u96 Z1191 96),Z4083,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1886,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z651 6),Z3491,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,(R u57 Z2078 57),Z2607⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2820,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z872,Z3924,Z872,Z872⟩,(R Z1586 u91 91),(R u100 Z2266 100)⟩,⟨⟨(R u1 Z379 1),(R Z3099 u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4005,Z1041,Z1041⟩,Z1746,Z2379⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R u96 Z3306 96),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4124,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u54 (R u6 Z1924 6) 54),Z2484⟩,⟨⟨(R u7 Z694 7),Z3606,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1440,Z2122,Z2642⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2843,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u27 Z900 27),Z3943,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1629 96),Z2306⟩,⟨⟨Z424,(R u54 Z3166 54),Z424,Z424⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4026,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u100 Z1826 100),Z2396⟩,⟨⟨Z575,Z3352,Z575,Z575⟩,⟨(R (R Z1293 u58 58) u154 154),Z4142,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u7 Z1974 7),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z730 71),Z3689,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),(R Z2164 u122 122),(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z2904 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z950 u91 91),Z3965,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1653 1),Z2335⟩,⟨⟨Z457,(R (R (R Z3234 u59 59) u64 64) u191 191),Z457,Z457⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1847 100),Z2420⟩,⟨⟨Z616,Z3415,Z616,Z616⟩,⟨(R u27 Z1336 27),Z4165,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R (R Z2034 u36 36) u56 56),(R u54 Z2560 54)⟩,⟨⟨Z792,Z3818,Z792,Z792⟩,(R u96 Z1509 96),Z2198,(R u54 Z2701 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458048 ok2458048)
