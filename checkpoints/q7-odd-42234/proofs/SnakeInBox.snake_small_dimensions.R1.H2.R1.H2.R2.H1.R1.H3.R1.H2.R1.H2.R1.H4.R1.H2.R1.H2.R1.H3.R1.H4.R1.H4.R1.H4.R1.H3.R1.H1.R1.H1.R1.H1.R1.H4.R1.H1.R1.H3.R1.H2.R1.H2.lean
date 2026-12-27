import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304358756543) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 11275395112) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 139103053766861)) (node (node (lf 1695889) (lf 3490077) (lf 1695889) (lf 1695889)) (node (lf 101716168335497) (lf 138548666662936) (lf 101716168335497) (lf 101716168335497)) (lf 11953868503918561476612) (lf 6778806307)) (node (node (lf 10268893331) (lf 3162439) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 139653010145376) (lf 16040452263) (lf 16040452263)) (lf 5436448843) (lf 1908967)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 105015777091735) (lf 14765695124) (lf 140203773485231))) (node (node (node (lf 873787397950718084) (lf 17249018081) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (lf 8523341879) (lf 53332690034767)) (node (node (lf 1712273) (lf 3227943) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 116560312827956) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1468229558850871302) (lf 1876069)) (node (node (lf 88520954929301) (lf 3424597) (lf 88520954929301) (lf 88520954929301)) (lf 3959873587) (lf 7449747535) (lf 7449960523)) (node (node (lf 2080595991) (lf 3539325) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 189124053827608) (lf 1007715))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 12215001142) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 140202833862815)) (node (node (lf 12013756563) (lf 3227955) (lf 12013756563) (lf 12013756563)) (node (lf 368683) (lf 136351656640566) (lf 368683) (lf 368683)) (lf 15638077637) (lf 1892455)) (node (node (lf 32437539397651) (lf 3375457) (lf 32437539397651) (lf 32437539397651)) (lf 1482805) (lf 16040845519) (lf 8389484645)) (node (node (lf 8191210140627843104918) (lf 11274616837) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 121510733373595) (lf 140754200363192))) (node (node (node (lf 1286277) (lf 3522835) (lf 1286277) (lf 1286277)) (node (lf 6715398561535624495238) (lf 16644186232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5570601027) (lf 141302345490653)) (node (node (lf 117110136283283) (lf 3440955) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 128657088397396) (lf 4228259887) (lf 4228259887)) (lf 12175256455500821782594) (lf 131407143297191)) (node (node (lf 837756402579759250) (lf 3457387) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 6107586579) (lf 69826438291503)) (node (node (lf 2617548835) (lf 15435874309) (lf 2617548835) (lf 2617548835)) (lf 8389107771) (lf 53332555767885) (lf 17181941980)))) (node (node (node (node (lf 548883) (lf 140754602934462) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 12214919222) (lf 29139809902627) (lf 29139809902627)) (lf 851282596235411612) (lf 123709890928797)) (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 102265856147496) (lf 128105521160357) (lf 128105521160357)) (lf 15369543875) (lf 7181459523)) (node (node (lf 100615985488019) (lf 3162443) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719401) (lf 138553766936676) (lf 3288719401) (lf 3288719401)) (lf 630853) (lf 15638257833)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (lf 855785096552530086) (lf 14966907031) (lf 17248936169))) (node (node (node (lf 303109) (lf 3195139) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 16644104312) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 69825498701855)) (node (node (lf 3422724115) (lf 3522857) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 126455917625396) (lf 129204227498147) (lf 129204227498147)) (lf 15503843527) (lf 7047258181)) (node (node (lf 101715094462601) (lf 3277145) (lf 101715094462601) (lf 101715094462601)) (lf 3959840787) (lf 6375989319) (lf 7181262891)) (node (node (lf 6375858207) (lf 3441023) (lf 6375858207) (lf 6375858207)) (lf 1116994424628740264) (lf 51133398278171) (lf 811059))) (node (node (node (lf 11342651529) (lf 3195149) (lf 11342651529) (lf 11342651529)) (node (lf 88858040197222780681601030) (lf 14228267092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1144019321196232862) (lf 140202699612367)) (node (node (lf 46732801122323) (lf 3391797) (lf 46732801122323) (lf 46732801122323)) (node (lf 368677) (lf 119859250413626) (lf 368677) (lf 368677)) (lf 1044949476048404616) (lf 61029808365607)) (node (node (lf 10404224882845128286226) (lf 3375461) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387141674136125460) (lf 14027448525) (lf 8389484589)) (node (node (lf 2214830105) (lf 12214255621) (lf 2214830105) (lf 2214830105)) (lf 105015911276715) (lf 999920078253801626) (lf 8389615675))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 8486322024707295297670) (lf 17046839422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97322144410151951708749891) (lf 141302345490593)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 123159932829786) (lf 7449468971) (lf 7449468971)) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 5704933445) (lf 17114718443)) (node (node (lf 3422871587) (lf 16643981317) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 68725987057693) (lf 16980345020)))) (node (node (node (node (lf 1335429) (lf 17249067261) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 14228185172) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022027194524) (lf 139103053717661)) (node (node (lf 1187857) (lf 3457315) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 125355600674856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14295867589) (lf 15369789635)) (node (node (lf 6715326495144419672198) (lf 3178833) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702697) (lf 138553901154406) (lf 11879702697) (lf 11879702697)) (lf 14832738507) (lf 16712016101)) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (lf 855784546461073558) (lf 14899789974) (lf 17248886993))) (node (node (node (lf 1351813) (lf 3326211) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 17046757502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672815) (lf 15101321435)) (node (node (lf 3422773267) (lf 3260715) (lf 3422773267) (lf 3422773267)) (node (lf 129205167055019) (lf 139650057355316) (lf 129205167055019) (lf 129205167055019)) (lf 15503777987) (lf 128108474425541)) (node (node (lf 6789122479188201341064) (lf 3440987) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170915) (lf 14027448519) (lf 131407411962027)) (node (node (lf 12819112095) (lf 57349) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 50033349713947) (lf 1851570))) (node (node (node (lf 630801) (lf 3326221) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 15033573472) (lf 127004935774371) (lf 127004935774371)) (lf 175926021685296) (lf 9371954918371161129118)) (node (node (lf 46732801187861) (lf 3522869) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 13208337187768711561254)) (node (node (lf 120407194837147) (lf 3539301) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447603) (lf 15101206733) (lf 1639378441197944876)) (node (node (lf 123705863954589) (lf 14227767301) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844221098) (lf 53332555817045) (lf 8255266907))) (node (node (node (lf 385041) (lf 3277079) (lf 385041) (lf 385041)) (node (lf 57727649128485) (lf 102264782405656) (lf 57727649128485) (lf 57727649128485)) (lf 13624729795) (lf 1153045214564941984)) (node (node (lf 7822230220957885309060) (lf 3522881) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (lf 129206509461699) (lf 57731273498665)) (node (node (lf 6241361947) (lf 3309935) (lf 6241361947) (lf 6241361947)) (lf 1396149973036711958) (lf 6241820741) (lf 16040911055)) (node (node (lf 87650737709102135901454371) (lf 17046683653) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8389107765) (lf 105181121531399715324264476) (lf 69826438225983)))) (node (node (node (node (lf 1597575) (lf 17249067233) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 15033491552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341791) (lf 9298167940976811278492)) (node (node (lf 663569) (lf 3227941) (lf 663569) (lf 663569)) (node (lf 58827026554915) (lf 138549740404776) (lf 58827026554915) (lf 58827026554915)) (lf 8412670172895966150788) (lf 15504007331)) (node (node (lf 2214797335) (lf 3162451) (lf 2214797335) (lf 2214797335)) (node (lf 3691421747) (lf 139653681234026) (lf 3691421747) (lf 3691421747)) (lf 990906280989769924) (lf 16712016041)) (node (node (lf 2214846491) (lf 3416479) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 8120868889) (lf 130857454665904))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 11275477032) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 15101321423)) (node (node (lf 10403094675) (lf 3244337) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (lf 13356277897) (lf 127558718603428)) (node (node (lf 828750302635278472) (lf 3342685) (lf 828750302635278472) (lf 828750302635278472)) (lf 12282388627) (lf 14966972619) (lf 130857656139946)) (node (node (lf 14966579355) (lf 1089553) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550600218) (lf 104576584816600607743361050) (lf 17181909224))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 15436226662) (lf 100617059360931) (lf 100617059360931)) (lf 175925887369248) (lf 6510338081)) (node (node (lf 99516071190675) (lf 3473719) (lf 99516071190675) (lf 99516071190675)) (node (lf 846773498580123812) (lf 119860995244116) (lf 846773498580123812) (lf 846773498580123812)) (lf 50033081278531) (lf 128108608643239)) (node (node (lf 102815008776339) (lf 3457383) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447573) (lf 6107603027) (lf 61030076833839)) (node (node (lf 1008894837821505680) (lf 15033171973) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 855786745484361882) (lf 68725718605909) (lf 8389615677))) (node (node (node (lf 647215) (lf 3195163) (lf 647215) (lf 647215)) (node (lf 10920940892388331929608) (lf 125354526933016) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1613893) (lf 1859683)) (node (node (lf 10256524826167014998022) (lf 3178821) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (lf 1053955576194228418) (lf 136904835916005)) (node (node (lf 4093878293) (lf 3391859) (lf 4093878293) (lf 4093878293)) (lf 105015777091763) (lf 12544200348022960848916) (lf 140203773485287)) (node (node (lf 15235063971) (lf 1187975) (lf 15235063971) (lf 15235063971)) (lf 68723570810909) (lf 123709890977949) (lf 1720444884026638398))))) (node (node (node (node (node (lf 286727) (lf 140203773386943) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 12080021511) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 139103053766813)) (node (node (lf 1302663) (lf 3522845) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 139648178307096) (lf 128105521160359) (lf 128105521160359)) (lf 11953940561512599404548) (lf 7181492323)) (node (node (lf 100615985504407) (lf 3211591) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 15638257833)) (node (node (lf 10537361557) (lf 3375481) (lf 10537361557) (lf 10537361557)) (lf 101717107859607) (lf 14295793812) (lf 140203773452495))) (node (node (node (lf 1089541) (lf 1157564759124410592) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 15704342535) (lf 125905692565667) (lf 125905692565667)) (lf 8523341871) (lf 69825498701915)) (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (lf 1630403) (lf 7047258211)) (node (node (lf 84122774184073) (lf 3490133) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 5302214727) (lf 7449960491)) (node (node (lf 4228112411) (lf 3359103) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 1794139) (lf 1007699))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 12482723857) (lf 56628540153895) (lf 56628540153895)) (lf 860289795624386718) (lf 14967070927)) (node (node (lf 801725406134829203) (lf 3277107) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288703013) (lf 138550679928886) (lf 3288703013) (lf 3288703013)) (lf 14027366537) (lf 61029942616163)) (node (node (lf 50031738724379) (lf 3408225) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834773) (lf 8781650092566125297862) (lf 7181475917)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 122610245001371) (lf 8523849851))) (node (node (node (lf 1417349) (lf 3178773) (lf 1417349) (lf 1417349)) (node (lf 8486285992611741450374) (lf 16912449553) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644342851) (lf 123710025212065)) (node (node (lf 99516339658901) (lf 3473723) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (lf 12175328513094859710530) (lf 1071984270166999238)) (node (node (lf 981871590655615122) (lf 3539307) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 12470404363979179180050) (lf 13503516619794991923246)) (node (node (lf 2885984291) (lf 15436128358) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 68725987057749) (lf 17181941948)))) (node (node (node (node (lf 548899) (lf 1153061708313116862) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 12482723847) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913260) (lf 139103322218701)) (node (node (lf 1695903) (lf 3244321) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 116559507521576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747289283) (lf 7181459491)) (node (node (lf 10671546515) (lf 3195211) (lf 10671546515) (lf 10671546515)) (node (lf 3288703017) (lf 139653278580836) (lf 3288703017) (lf 3288703017)) (lf 761933) (lf 16712016101)) (node (node (lf 12684894365) (lf 3473785) (lf 12684894365) (lf 12684894365)) (lf 855785096552530070) (lf 1818822) (lf 16040927441))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 16912449543) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705591) (lf 69825364451407)) (node (node (lf 5570207763) (lf 3162411) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 128654940913716) (lf 129205167038635) (lf 129205167038635)) (lf 1892551) (lf 7047258149)) (node (node (lf 88520954912905) (lf 3342681) (lf 88520954912905) (lf 88520954912905)) (lf 92484965266054652776169490) (lf 7449731143) (lf 61030076801067)) (node (node (lf 86441664369572614550798358) (lf 3473791) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1116994424628740248) (lf 51133398212635) (lf 679987))) (node (node (node (lf 6198790635083801870468) (lf 3244301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 14630469649) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019320927797406) (lf 140202699612319)) (node (node (lf 29139004497941) (lf 3424565) (lf 29139004497941) (lf 29139004497941)) (node (lf 499757) (lf 123157785346106) (lf 499757) (lf 499757)) (lf 127556637982856) (lf 61029808136231)) (node (node (lf 10404368998033204142098) (lf 3391845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387137825643986964) (lf 14027448525) (lf 8389435469)) (node (node (lf 6509830173) (lf 12214902838) (lf 6509830173) (lf 6509830173)) (lf 105015911276699) (lf 120960977551514) (lf 8523833451))) (node (node (node (lf 1679533) (lf 3293461) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 141302345474257)) (node (node (lf 6641530511650192507012) (lf 3375425) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (lf 129206375243971) (lf 1071983720075411622)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 34638307680295) (lf 5704933397) (lf 16040943823)) (node (node (lf 6644097059) (lf 16644087928) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 68725718556749) (lf 140754468700348)))) (node (node (node (node (lf 1597573) (lf 141304359002337) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 14630469639) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 9298167940976811344076)) (node (node (lf 139273) (lf 3522851) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 126455112319016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15369609413) (lf 15369789603)) (node (node (lf 1253401) (lf 3211601) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 139653412798566) (lf 11879686313) (lf 11879686313)) (lf 14027432133) (lf 136904835899561)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 14899789974) (lf 17248886961))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 10200743953) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216672799) (lf 123710025195727)) (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (node (lf 129205167022243) (lf 102266795671606) (lf 129205167022243) (lf 129205167022243)) (lf 15503843527) (lf 125909316706469)) (node (node (lf 720660063086346376) (lf 3490139) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170899) (lf 14966989007) (lf 131407411765419)) (node (node (lf 14966595743) (lf 1089543) (lf 14966595743) (lf 14966595743)) (lf 33539064422427) (lf 104576584825608357357961290) (lf 2039929))) (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 100617059377319) (lf 15301640209) (lf 100617059377319) (lf 100617059377319)) (lf 175926021685280) (lf 1843297)) (node (node (lf 83417800140907063963435012) (lf 3359031) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 136351925076026) (lf 11879686309) (lf 11879686309)) (lf 50033081294923) (lf 13208364209916567142438)) (node (node (lf 102814874558611) (lf 3359079) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740197) (lf 1712333) (lf 1639378440795291692)) (node (node (lf 123705863954585) (lf 14228168788) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221082) (lf 53332555817037) (lf 8255266875))) (node (node (node (lf 647185) (lf 3424537) (lf 647185) (lf 647185)) (node (lf 10920688686960707141640) (lf 116558433779736) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15235342531) (lf 9445746397716005126304)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 138553095848026) (lf 11879702695) (lf 11879702695)) (lf 129207314800843) (lf 66527500754985)) (node (node (lf 2214830101) (lf 3342703) (lf 2214830101) (lf 2214830101)) (lf 1396146124410372118) (lf 6241820693) (lf 16040911023)) (node (node (lf 11208532131) (lf 17046741118) (lf 11208532131) (lf 11208532131)) (lf 8389107757) (lf 123709890978005) (lf 1720444884832075870)))) (node (node (node (node (lf 1335443) (lf 17249050873) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 15301640199) (lf 95119098552483) (lf 95119098552483)) (lf 8523341883) (lf 9298154428528259072156)) (node (node (lf 1187977) (lf 3309861) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 139649252048936) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 15772442819)) (node (node (lf 18143619751945) (lf 3227987) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (lf 1695823) (lf 1908905)) (node (node (lf 2214846487) (lf 3441021) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 8120967193) (lf 140753461969072))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 12080021521) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866543) (lf 17114603743)) (node (node (lf 12013707411) (lf 3260721) (lf 12013707411) (lf 12013707411)) (node (lf 3288703019) (lf 125356540198966) (lf 3288703019) (lf 3288703019)) (lf 15638077639) (lf 1044961022799544484)) (node (node (lf 828750302635262088) (lf 3211615) (lf 828750302635262088) (lf 828750302635262088)) (lf 12550824099) (lf 16040714443) (lf 130857655943338)) (node (node (lf 12819095703) (lf 1187973) (lf 12819095703) (lf 12819095703)) (lf 94905178115550791936065562) (lf 104576584825607806998102042) (lf 140754200363192))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 15704342545) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 6510321697)) (node (node (lf 117108257235091) (lf 3522871) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (lf 58829174300739) (lf 131407277777063)) (node (node (lf 120407194820755) (lf 3539303) (lf 120407194820755) (lf 120407194820755)) (lf 101716973625493) (lf 5704933443) (lf 69826438324303)) (node (node (lf 1008894837821472912) (lf 15033475168) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1548349) (lf 51133398294557) (lf 8389369917))) (node (node (node (lf 9961593105864873607174) (lf 3244315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920940892388331913224) (lf 126454038577176) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 55530505150531) (lf 6913040483)) (node (node (lf 10256632915856673923078) (lf 3195205) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819226795) (lf 128657893703776) (lf 12819226795) (lf 12819226795)) (lf 1053962173398221003) (lf 15638257893)) (node (node (lf 6241361941) (lf 3424627) (lf 6241361941) (lf 6241361941)) (lf 101717107957927) (lf 121510330671253) (lf 131407411994831)) (node (node (lf 11476983971) (lf 10200743943) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 121510733455565) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 548871) (lf 140754603065566) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 12080701492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 123709890928845)) (node (node (lf 1433735) (lf 3522847) (lf 1433735) (lf 1433735)) (node (lf 97318121808009) (lf 98967321215016) (lf 97318121808009) (lf 97318121808009)) (lf 13758931139) (lf 6913024067)) (node (node (lf 10671562903) (lf 3227975) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959783715651750) (lf 128658162139236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 630859) (lf 16712016103)) (node (node (lf 12684861595) (lf 3408249) (lf 12684861595) (lf 12684861595)) (lf 105015642841239) (lf 120960574849172) (lf 140203773452463))) (node (node (node (lf 73733) (lf 3162371) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 15704580202) (lf 125906229436579) (lf 125906229436579)) (lf 8523341855) (lf 53332690034719)) (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 123157382692916) (lf 129204361732267) (lf 129204361732267)) (lf 15503777987) (lf 57731139264549)) (node (node (lf 101715094462613) (lf 3178841) (lf 101715094462613) (lf 101715094462613)) (lf 3691405331) (lf 6375989323) (lf 7181459531)) (node (node (lf 6375596059) (lf 3383707) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 52233044189211) (lf 1007667))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 12483436602) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196298414) (lf 17114587355)) (node (node (lf 1220629) (lf 3309875) (lf 1220629) (lf 1220629)) (node (lf 401453) (lf 139650191573046) (lf 401453) (lf 401453)) (lf 127557309087940) (lf 57731273482279)) (node (node (lf 50031738740763) (lf 3490145) (lf 50031738740763) (lf 50031738740763)) (lf 29140480991253) (lf 1712209) (lf 7181475885)) (node (node (lf 2214846489) (lf 12080021509) (lf 2214846489) (lf 2214846489)) (lf 103916399648923) (lf 122060556427466) (lf 8389615723))) (node (node (node (lf 1679493) (lf 3195157) (lf 1679493) (lf 1679493)) (node (lf 8486322021408760414342) (lf 16912621692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5033746499) (lf 141302345490641)) (node (node (lf 117108525703317) (lf 3506491) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 138552693194836) (lf 3154468903) (lf 3154468903)) (lf 120410416455883) (lf 1071984270166999206)) (node (node (lf 981886983952629915) (lf 3178861) (lf 981886983952629915) (lf 981886983952629915)) (lf 846776247694688404) (lf 1744981) (lf 13503584176538449985582)) (node (node (lf 6644080675) (lf 15704342533) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 53332555767837) (lf 140754468700348)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203706269886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 12483354682) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429913244) (lf 139103322218653)) (node (node (lf 1695919) (lf 3277089) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 119858042454056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 15504023779)) (node (node (lf 12282159251) (lf 3244363) (lf 12282159251) (lf 12282159251)) (node (lf 11215841098488869093392) (lf 128658296356966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14027432139) (lf 1908965)) (node (node (lf 14832378013) (lf 3506553) (lf 14832378013) (lf 14832378013)) (lf 828762948696850582) (lf 1818774) (lf 16040927409))) (node (node (node (lf 1122437) (lf 3227907) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 16912539772) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 69825364451359)) (node (node (lf 1812127763) (lf 3195179) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 136351522422836) (lf 102816082649251) (lf 102816082649251)) (lf 13893165251) (lf 6778560549)) (node (node (lf 101715631349909) (lf 3359067) (lf 101715631349909) (lf 101715631349909)) (lf 12282405043) (lf 7449862223) (lf 109412288176132714901618730)) (node (node (lf 10805829787) (lf 3506559) (lf 10805829787) (lf 10805829787)) (lf 1116994424628641944) (lf 52232909905947) (lf 1666398938913718322))) (node (node (node (lf 237585) (lf 3260685) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 14630920282) (lf 96218610196643) (lf 96218610196643)) (lf 4228358193) (lf 17114587343)) (node (node (lf 46731190542357) (lf 3473717) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 125356808634426) (lf 11879686315) (lf 11879686315)) (lf 127557309087880) (lf 13208364209916567371846)) (node (node (lf 10404369013426501148690) (lf 3424613) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11363464594523139899412) (lf 1712335) (lf 8389435437)) (node (node (lf 6509830169) (lf 12482723845) (lf 6509830169) (lf 6509830169)) (lf 105015911211163) (lf 122060489179290) (lf 8523833435))) (node (node (node (lf 918828892453732484) (lf 3211543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 98966247473176) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 1153045214564942032)) (node (node (lf 7822122132367603810436) (lf 3408193) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 1908841)) (node (node (lf 1946378261) (lf 3211631) (lf 1946378261) (lf 1946378261)) (lf 30239992635415) (lf 51132995624981) (lf 16040943791)) (node (node (lf 3422904355) (lf 16912449541) (lf 3422904355) (lf 3422904355)) (lf 4094074925) (lf 68725718556701) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 17249067257) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (lf 4228341815) (lf 8265136760400524181660)) (node (node (lf 270353) (lf 3178789) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 128654135607336) (lf 1400875) (lf 1400875)) (lf 15369674949) (lf 15772475619)) (node (node (lf 18143619768341) (lf 3244369) (lf 18143619768341) (lf 18143619768341)) (node (lf 797232803100295312) (lf 136355146301546) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832771277) (lf 15638241449)) (node (node (lf 8117414157133615939732) (lf 3375485) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 8120967253) (lf 140753462165712))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 10201735192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309487) (lf 140202833862875)) (node (node (lf 82814444134824463330082835) (lf 3178801) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 116560447045686) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027382981) (lf 128108474179749)) (node (node (lf 828750302635278484) (lf 3539291) (lf 828750302635278484) (lf 828750302635278484)) (lf 12550856883) (lf 16040730831) (lf 129207851638955)) (node (node (lf 10671579287) (lf 1106053) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665770) (lf 104576584825608357357961242) (lf 25233924200))) (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 127005338443943) (lf 15302008932) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969645944864) (lf 6510338141)) (node (node (lf 83418980732527781374738436) (lf 3408183) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 138550948364346) (lf 12685025453) (lf 12685025453)) (lf 50032947060803) (lf 13208364209366475784230)) (node (node (lf 120407060603027) (lf 3408231) (lf 120407060603027) (lf 120407060603027)) (lf 99517816152213) (lf 15101206733) (lf 1957999)) (node (node (lf 123705863938201) (lf 14630469637) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 68725987057755) (lf 8255135803))) (node (node (node (lf 385055) (lf 3490073) (lf 385055) (lf 385055)) (node (lf 10920940892388331929636) (lf 119856968712216) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15235375299) (lf 1153045214564843680)) (node (node (lf 30238247673875) (lf 3424579) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 139652607492186) (lf 12819243183) (lf 12819243183)) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 4093911069) (lf 3482023) (lf 4093911069) (lf 4093911069)) (lf 1396149973036613654) (lf 5704818709) (lf 17114718415)) (node (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 8389107741) (lf 123709890977997) (lf 1720444884832075838)))) (node (node (node (node (lf 1597587) (lf 141304224751841) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 15301927012) (lf 99517145063587) (lf 99517145063587)) (lf 4228309039) (lf 9298167940976408625308)) (node (node (lf 1319057) (lf 3162407) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 100067638165556) (lf 58827831861283) (lf 58827831861283)) (lf 56630151012419) (lf 15772442787)) (node (node (lf 2214797333) (lf 3375445) (lf 2214797333) (lf 2214797333)) (node (lf 3557187619) (lf 139654620758136) (lf 3557187619) (lf 3557187619)) (lf 5436465227) (lf 16712016041)) (node (node (lf 4228128799) (lf 3473789) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 189122443116568) (lf 1153052362061512880))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 12080783412) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 15101321375)) (node (node (lf 10403111059) (lf 3309873) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 126456051843126) (lf 3020251173) (lf 3020251173)) (lf 14027382921) (lf 125909249589412)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (lf 12550824083) (lf 14966972615) (lf 129207784521898)) (node (node (lf 14966579351) (lf 10200743941) (lf 14966579351) (lf 14966579351)) (lf 94905178124557991190806554) (lf 122610379350219) (lf 17181909176))) (node (node (node (lf 1417361) (lf 3326223) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 15704662122) (lf 127005875298467) (lf 127005875298467)) (lf 4765294659) (lf 12986944728738600452128)) (node (node (lf 99516339626131) (lf 3359035) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (lf 58829979639883) (lf 131407143526599)) (node (node (lf 120409073901723) (lf 3391851) (lf 120409073901723) (lf 120409073901723)) (lf 103915996881045) (lf 5704933395) (lf 69826438324271)) (node (node (lf 1008894837687255184) (lf 15301640197) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4094124085) (lf 68725718605901) (lf 1711436586065559612))) (node (node (node (lf 1302673) (lf 3277083) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 128653061865496) (lf 92919941079177) (lf 92919941079177)) (lf 55531042021443) (lf 7181475939)) (node (node (lf 87421443301523) (lf 3227973) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (lf 1053962173398212802) (lf 128108608659625)) (node (node (lf 6241624093) (lf 3506547) (lf 6241624093) (lf 6241624093)) (lf 101717107957911) (lf 14765695172) (lf 131407411994799)) (node (node (lf 12013854883) (lf 10201653272) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 139103053766869) (lf 141304358887647))))) (node (node (node (node (node (lf 286739) (lf 140754603065534) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 12214255623) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 139103322218709)) (node (node (lf 1695879) (lf 3178785) (lf 1695879) (lf 1695879)) (node (lf 101716168319113) (lf 100066832859176) (lf 101716168319113) (lf 101716168319113)) (lf 14295802051) (lf 6913024035)) (node (node (lf 12282175639) (lf 3342663) (lf 12282175639) (lf 12282175639)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (lf 663629) (lf 136904835915945)) (node (node (lf 14832345243) (lf 3424633) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 120960574849172) (lf 9372022478413690945710))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 16643981319) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148527) (lf 69825498701903)) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (lf 1695943) (lf 6778806309)) (node (node (lf 101715631349911) (lf 3227993) (lf 101715631349911) (lf 101715631349911)) (lf 3959840803) (lf 7449731147) (lf 7181459499)) (node (node (lf 6375596055) (lf 3408255) (lf 6375596055) (lf 6375596055)) (lf 833265998702641304) (lf 51133398278219) (lf 811091))) (node (node (node (lf 9739988966106397196292) (lf 3178765) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 14227767313) (lf 56628540203047) (lf 56628540203047)) (lf 1144019321196298398) (lf 14967070879)) (node (node (lf 29138736029715) (lf 3375413) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 116560715481146) (lf 4094009381) (lf 4094009381)) (lf 114362498449544) (lf 61029942616103)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (lf 1387141674136125476) (lf 1513254010252525584) (lf 8389484621)) (node (node (lf 6509830175) (lf 12080685108) (lf 6509830175) (lf 6509830175)) (lf 103916399583387) (lf 122060556427418) (lf 8389615707))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 8486322024707362447494) (lf 17046683665) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6644392003) (lf 123710025113761)) (node (node (lf 117110136316053) (lf 3522875) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 139652204838996) (lf 4228243499) (lf 4228243499)) (lf 129206509478091) (lf 1044962122311188646)) (node (node (lf 981886983818403986) (lf 3195245) (lf 981886983818403986) (lf 981886983818403986)) (lf 846777897163456660) (lf 6241820755) (lf 16040943847)) (node (node (lf 2886000675) (lf 15704563818) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 68725987057741) (lf 140754468700348)))) (node (node (node (node (lf 1204357) (lf 141304359002361) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 14227767303) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429847708) (lf 139103053717709)) (node (node (lf 927837191354318982) (lf 3359011) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 123156577386536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 15772459235)) (node (node (lf 12282224791) (lf 3342667) (lf 12282224791) (lf 12282224791)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (lf 13758980293) (lf 15638241449)) (node (node (lf 12684861589) (lf 3539321) (lf 12684861589) (lf 12684861589)) (lf 855785096552431766) (lf 1622166) (lf 17248936145))) (node (node (node (lf 1220741) (lf 3260675) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 17046683655) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 12913153249393756454942)) (node (node (lf 5570224147) (lf 3244331) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 138550545711156) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 13134550210374361710628)) (node (node (lf 101715094446217) (lf 3391835) (lf 101715094446217) (lf 101715094446217)) (lf 12550840499) (lf 14027448523) (lf 131407411962059)) (node (node (lf 10805829783) (lf 3539327) (lf 10805829783) (lf 10805829783)) (lf 1116994424494424216) (lf 52232909840411) (lf 1859763))) (node (node (node (lf 368657) (lf 3293453) (lf 368657) (lf 368657)) (node (lf 100616656707747) (lf 15033171985) (lf 100616656707747) (lf 100616656707747)) (lf 4094042145) (lf 17114587295)) (node (node (lf 46732801155093) (lf 3506485) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 126456320278586) (lf 11611234469) (lf 11611234469)) (lf 127557309071496) (lf 13208364209916567371814)) (node (node (lf 102815008792731) (lf 3457381) (lf 102815008792731) (lf 102815008792731)) (lf 1387141674136010772) (lf 15101206735) (lf 1639368545190641708)) (node (node (lf 87046200935750735069642768) (lf 12483338298) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 102816351084699) (lf 1810525) (lf 8523833403))) (node (node (node (lf 253969) (lf 3227927) (lf 253969) (lf 253969)) (node (lf 57727649128487) (lf 100065759117336) (lf 57727649128487) (lf 57727649128487)) (lf 15235326147) (lf 1013431976714698912)) (node (node (lf 7822230220957683957892) (lf 3440961) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 128657491050586) (lf 7449600047) (lf 7449600047)) (lf 120410416439491) (lf 66527500755045)) (node (node (lf 4093878299) (lf 3285391) (lf 4093878299) (lf 4093878299)) (lf 1396149973036711974) (lf 46734814781461) (lf 17114718439)) (node (node (lf 6644129827) (lf 16912523388) (lf 6644129827) (lf 6644129827)) (lf 4094074909) (lf 105180088500219139439820828) (lf 69827243663455)))) (node (node (node (node (lf 1335431) (lf 141304358969569) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 15033171975) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341807) (lf 9298167940976811344028)) (node (node (lf 401425) (lf 3195173) (lf 401425) (lf 401425)) (node (lf 58827831877675) (lf 136350717116456) (lf 58827831877675) (lf 58827831877675)) (lf 125908377247941) (lf 15504007363)) (node (node (lf 1677910037) (lf 3342673) (lf 1677910037) (lf 1677910037)) (node (lf 1466419) (lf 138554169589866) (lf 1466419) (lf 1466419)) (lf 14832738501) (lf 2040041)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 6510256153) (lf 140753462165680))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 11274616849) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309471) (lf 123710025195679)) (node (node (lf 10134659219) (lf 3211569) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 119858981978166) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15637995717) (lf 127558718603460)) (node (node (lf 828746454143238280) (lf 3277149) (lf 828746454143238280) (lf 828746454143238280)) (lf 12282388643) (lf 13893198023) (lf 130857656139978)) (node (node (lf 12819095707) (lf 1187845) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665754) (lf 104576584825608357357895706) (lf 141303956185273))) (node (node (node (lf 630829) (lf 3244303) (lf 630829) (lf 630829)) (node (lf 127005875314855) (lf 15435874321) (lf 127005875314855) (lf 127005875314855)) (lf 175926021586976) (lf 53332690051105)) (node (node (lf 86321931657363) (lf 3424567) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (lf 58829979623499) (lf 128108608643271)) (node (node (lf 120409073885339) (lf 3424615) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447589) (lf 1843409) (lf 69826438324327)) (node (node (lf 725166411895472272) (lf 14630821978) (lf 725166411895472272) (lf 725166411895472272)) (lf 846779546229620890) (lf 53332555816989) (lf 2072701))) (node (node (node (lf 647199) (lf 3162395) (lf 647199) (lf 647199)) (node (lf 10920940888539839889416) (lf 123155503644696) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1017924579749298371) (lf 1153045214430625952)) (node (node (lf 30238650343447) (lf 3490115) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (lf 981897982156300482) (lf 15638257893)) (node (node (lf 6241394717) (lf 3359091) (lf 6241394717) (lf 6241394717)) (lf 11437260579116744491030) (lf 51132995510293) (lf 17114718383)) (node (node (lf 12013838499) (lf 1105937) (lf 12013838499) (lf 12013838499)) (lf 68723570810925) (lf 139103322218715) (lf 1720444884831944766)))) (node (node (node (node (lf 1597603) (lf 17249050849) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 15435874311) (lf 125905424130211) (lf 125905424130211)) (lf 4228309023) (lf 1826911)) (node (node (lf 1450129) (lf 3211559) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 102266661453876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1468216364241534982) (lf 8634112179769926238370)) (node (node (lf 10330320810210796666888) (lf 3391829) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187603) (lf 139654889193596) (lf 3557187603) (lf 3557187603)) (lf 6376005711) (lf 1925227)) (node (node (lf 6375612447) (lf 3506557) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 189124053729304) (lf 140753059315888))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 140202833862863)) (node (node (lf 12013723795) (lf 3162419) (lf 12013723795) (lf 12013723795)) (node (lf 4094009387) (lf 128655075131446) (lf 4094009387) (lf 4094009387)) (lf 15637995657) (lf 127558718357668)) (node (node (lf 50029859676187) (lf 3342687) (lf 50029859676187) (lf 50029859676187)) (lf 6863008549520194945170) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 122610379350171) (lf 16712007864))) (node (node (node (lf 1679505) (lf 3490067) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 16643981329) (lf 127005875364007) (lf 127005875364007)) (lf 5033730115) (lf 123710025212113)) (node (node (lf 117108525670547) (lf 3391803) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 58829979607107) (lf 131407143526567)) (node (node (lf 120409073868947) (lf 3441003) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 6107586627) (lf 69826438291535)) (node (node (lf 1335331) (lf 15301910628) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 68725718605853) (lf 141304224522429))) (node (node (node (lf 1433745) (lf 3391773) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 136349643374616) (lf 101716705222823) (lf 101716705222823)) (lf 55531042086981) (lf 6778806339)) (node (node (lf 100615582834835) (lf 3342661) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 138553498501216) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 16712016103)) (node (node (lf 85837127663781805736280084) (lf 3539315) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015777091751) (lf 120960574849172) (lf 140203773485263)) (node (node (lf 15235080355) (lf 11274616839) (lf 15235080355) (lf 15235080355)) (lf 139100906021045) (lf 121510733455517) (lf 141304358887615))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x261c4c488ee985b1c745f04c2b837e112a614c7f70a5a1fd242ac07b0296215443cc99310f1309e4638c25907e268c3fb4c2387fe0f4a5f3c22b17cd308640f87e0983f125c0364c1d865a0e5c1c54c1b87c21f7260cc839114d305e3038c1590261f82609c7ad118e26944bb4c118c86303e27985cc981b122c2be4c0b8c3e1fca604c76f100d301e3ee8c05930a300e4cc89969803187c3fb4bff902a1ee25fecb49118d2fee31187f697f3155c33a4bf78c7616325e7cbcf114d2fd6323859297e71a345f8c22b0d712fbe1ee83b497db13d42e64beb8be6171a5f4c83d11a12f9e38786b897cb26144cc88c90695248e1968393071920ee41d892297c7248c4a388ce923f266448f4be187421efa5efc94f11992f7624a86be97b7260c5ecc9a513452f5e5d1898297ab19142c94bd38baa1f725e8c67b0d5d2f3e4ba898a979b0ce419b8020914326044504bcb876a237641f88dc97930c6c5e3c029004e0d2a5e2c49b0b1d2f0e24a84ce97831be43dc4bbf8c7a19d25dec4ab0dcd24164c0890497771a0c3d64bb98d1a2c925dbc49b0d992e165c288c8976b15644e84bb3865a0e5c1c64bb18dfe2ebe41087b8975b12ac2c74bab90fa22c64b788b097530c6c1f38346974f0c64121834b174b1b444638ba3934a254a5d0c51700d92e7e28887e0973b0c644d189a9107e20dc46388eb11ae0d24229811506e12e6e16e829e972f14fc5cb4b9985661cfa5cbc303011d2e4e40a8804971b1a640104b898cfa1cb25aacb5515f61f1457f8b890fd22e5c5c98b8916aa2bec3e58b010f8a2bfc3e88ae914a228644ed8403080201b45cc85c909ca2e344064b9996aa2bec5cb8b930f962c041e0880c972f2d5457d87cb16021f443228ae897272e245aa8afb0f962c043e28aff17261ff43f04b9397122d5457d87cb16021f1457f87d115d2294450c8b930ffe2e3429d85c907821f925cac3c50b8d2e4e5aa8afb0f962c043e28aff172320444044b8f85460f525c6c43d0876023a5c4cb5515f61f1457f87d115d2180452889db0c0601b42008b8897171a4c3d84b578eea2d5a5c4c7cb16ee2c025c3c94b170b26644c24b8394ee033c5524b8191b22dfe4ba895896b70f342e64b57902220125aacb5b16022d545ab87330e6a0ac41598a511432276c5b8808f0a6e13c429c8593004202fc3d84b71887a193c4064b5b96e22bfc5ab8b5505620acc1558a511432276c3e68b5b15d213d427984ed0042023c036815f067a180c5bc4b7d818a0d2a5b8cb5716aa0ac415982ab14a228644ed87c30f8e2c0457484f509e613b4010808f00da2dc40af833d087a2dee0c983d296f30f4c0df85c696e32d5c5aa82b10566294450c89db0f861f1c5808ae909ea2dc40108b6b82be171a4a7c839129d2d66121836e96af2d5415882ab14a228644ed8b5716b22c043e187cd15fe2ba40ae815f02ae023c5a8806d0e6e18042a085c496b32d545ab83cf16b21cc43d84b5996aa29444ed83cd0562286439b8b51101a05645b54b5796b22d5c2e68ae90f9a2c043e38aff16ef20443f14b75930620fc4a98b738d9a2db624d858a96af2d645aa82b105562d5c57487cd0f8e2c0457f8b6d0e6e1ff43f14b6d8f5e1f8c40083d296af294450c89db0b962dc458087c315fe2d5c301806c96b32d541588a5114320f1c5ac8b0116da2bfc3e38ae90b9a2dc63258649011d2db65ac8b0116aa0efc5b64b6f8d2a1ec25b6c8110ed2201a5b5c64d011d2d8e38e87b896b32d541e382ab14a2276c3e187cd15fe2ba42018b6a96af18042e54b5594a2276c5ac8b550f5e0f5c5b18b5716021f0c3e68aff15d2100c2008b6b8b962da6300806c96af2d8c5ac8b550f5e0f645288a19087a2d5a5b1cb5916aa1ebc1eb83d914a228644ed8b5b160210f421d808f09ce13cc5b44b55943229445b18b0116d62d5439c4b6b96c62c045ac8a1913b610f41ea83d906760cf4010873d14a2276c27a84eb16d32ba43e38aff080610040364b6396b228644ed87cd15d21cf427a8b5b07ae2d7e19d833d00412d6e3e18aff08062d6a5acca511432276c5b1818516be05740af8b510e722d545808b5b16b12d7e5af8b6394a228645b1815f017a0cf40ac8ae907a21f34580843b011e2d6429b85390b252d9e23c858296c728644ed8b5116ce2d4c010833b16c52d9e5b38163030e2ba43e387e915fd2d9e57487cd1602276c50c843d037206d41e88b5906760084238859296cb03142c14b6387a21ce40db8a5114320c0c047853b16b12d7e57487c715fe2d6452889db030a1004036851116bd2d863b4873896bf2ba43e38aff0f9a2c045aec8110fc12d6e52889db0f861f3457f8ae9080213b40364b5994a228644ed873d0e761a6c34e802102be056457487cd16aa2c025abc73b16ab1e043bf808e90932154415c05910562122412c82500192d4e34d84f50e792d4634d869d00412d3e0068059104a26444234b4d86de2d2e4c18b49934a234a5a3c853132224425a2c4f3168719242e24b2d8f5e2cb25a0c42b0fe92cfe255858a967b09141238b3b801a01ec414899310a92ce642a807a966f20dc4cd4b3588de11b439b4b33873204e2598c1070b1d2cbe2558b2d84ae1b9a595c347040e1af2594c48f0d792c9e0708582964b125435b4b2381ce160a590c02f0172060c0b0807d00d9) (ReplayFast.packedGroup 6 0x205402d805f0fbe18745288a6507b629846d380e71b11369e4a985cf101a36663b7876914b229743e287dd132e20d44c287b50dde36642c14d97813a026c1d18d969b4b1ebc39b4da38df2355634686b89a9b1f241f387dc98371f2460d4bc38142026c5e14d458f4a0dba697cd2f14b933a63b7876914b21a0c52e49539a9a254c6a28a6514d2187c6208a610f86028404f8ce90dda1ed46aa89829b4319ec6824d9f8fba084c4d08be9068d35366a689531a8a187c2e7808100fa198432885bf14ca290453487c300fe01f42258c97134620fc4ca87dd07b60fc41f08a3d148a367619783d29b37028404d86ed0dea133c6ccc49514a9365e073813a9b2b32743ee4d4d9b2e353453080a1013e1ed4376879f1a9a254c6a28d949b2f254c6a28a651a9a29a43e1861f0142027c4c1883f13461fcc3aa879b1b2b19844114d4d9a9a364e38b87be9a9b254c5348d4514ca1f0c30f85cf010201f402e805b072e104451e83f10fba265441f89a30fe61fdc3aa84130836291419a8d4d104219442df83d29b232dbc52c4d8f9806250a6c6c09d0136041c1ce81389a8b3514040807d0bfa181c3284d8b80422e3419b87b09b13166c51a4b998d3a2e625e2c0f31789361e18c83469b0b0cd41e84d2d893634b26c0c0c516cd34c6070836492a7016c02f863b0c8a186452880a1013e2044698879f0f361d543b78a5914ba360434186ed0b3628d438d8a390f6a260c41f89530d9e1b34121849b166229026bfc3a901ce0eb26a6c0a1013e1e6a6a2c05f00b6351431d86450c2935166a28a491a9a35fc5284d8384261aba6bfcd831afd1cc639883d89b0716546c0c71714c135fe050809f0f3e206c6b84d7d948a290419a83d29af7206c37f879e9af3028404f87989aef028404f881b0dfe1e726bac70b0f3d35ce2558a589ae316545304d6f8142026c6b6c4ab0e0a13326b5c0cf069535a612186ce9a9b19846a68d67988229826b2c421192e358e1b78d619352357e4c488d69abb26a46adc98912ad35366a68a689ab31eb44bb883f118e25241a585750d5d355e39b8a5c9a9b18c452687cd14921564330861f0b9e028404f8d4d1aab20fc4d187f31aa71d543cd4d518d2a1cda6a7c83f1346325a6a6cd4913062474050809d01361ed437684cd099e162423c8133018a15e26a5c107027135262cc8a349a8f016c4dd8107021a03b26a2c05f00b61874318861a9a87006c00e869e9a83090c51c4b8d93f226ec34b8b8c9a7f0cb469ec68d0f6134ee3778a549a730f6c3ee4d3784260d3a69ac2011a67080c3d84d318142027c697c7690f3534b63aa86cc9a57027c04d839b19ad34a62fe85c49a4f0f6c3f44d2584ba1baa691c25d0dcd348627c85cc9a3f106c5fd4d1d8d3e1ec268dc9af11e3114c41ec83d11e134663ab86cc9a2f0c841b84d15872e0cb41af4d13813e026c1cd82929a231d5c3674d0f8b9e1612686c36f1a1709b42284d09882a0dc2683c4790b09341612186d09a07203c3f04d018bfa1f8267fc7550f3120a64c9882899fb073422c4849909201ea163c2c70586116267dc31906e133e6396850509c132963e58757194933de0e3841f08ad33d6065834899e70f742294cf184721b3a677c31b07ba0d1a676c7090dc533ae423805899d3028404f879e904f1dbc3cc4825904e2092673c3f10fb93396067834899c71d0452a4ce180f61d8c42d893d12e1337e14b829d0b6a16cc0a1814709be135c5a7490993222422206c46d0a1e1262205c40d00ce102a66ec67b0cfa2c3c3b38b1499b71f0c3ee8995107e268c5a04cd9817e044266bc2570521335628986b699a71dcc12d86e499a32e7c27b4caf896632ba667c4b1199a1b8c2c987730ee2043c0474ccd803e12c437186e70ee60982665c517093133263b9879c998f1a3435d4b698c062da2662c4a90dc5330e38086e4914f08e413b4839914e20e4468c98b0f692176468885d0f69330624486ba997f1f3464b4cbd8f3e0bdc3ca4cbb843e32e634986b8996f09341474cb5849e0e32659c6391963129c2c84caf8ee21b8a656c7030f3132ae24786b698cb31944f24ca985ae01b2653c049026d329621087f4994719e411c86e499430e8c3de4c9f87461eea64ecbd91329326e1ed87e299330fc45e94c9788421fda649cc9313c1325632c845699272f444ee4c91880a1f8a647c68f0f611f9e2fb87e6991b17f43f44c8b84561c3c644c68f0d7114861f083b68a3f147c2904c8789561332642c6070fc1217641e898e906701ec419885c99070f9c1db4c818f5e1ce263fc15f0b9931f63af87f298f70c641a54c79872e1efa63bc3ff0fd131d60af83d898e71bb43cf48a9907a22a2452c989114931c61cd8c6f8e3a1efa636cb370fb931ae4d1883f12921aba5e8c02b00522f4259bcb37119531a633d86cc98cf19ec3684c658e822772631c33508720f4a630c94b1145317e253858e98bb193462dc7831009316625586e298af1fcc62acbd91281314e17f808e98a31c2c3dc4c4f8dfe1ee2626c3970f79312e46488ec8a4314843f948c993322322624c6310b19311e2ab8c458e361e7a4a5c999129521d64a38874988730bc3da4c418e2e1ee261fc61f187b12ac2c84c3b8eae1b5261cc4910af930de46989a511d530d641b898698671fd4618c6c70f6921de4c88876985f)) (q (ReplayFast.packedGroup 6 0x193c4044dd59452023a6e5c1bb0b25372633d867d16193186630827690a726444294d9788da13e26c4c02f006616126b3c31b068d338e21c839096bf173c60d4b51866a0e424d1c2b30e7924864c48920929b13d439b48739312253241ac98910e5209e4138a61106a206c4138d66906b268c5208a6512a6173c2c680f3106a28f45a88b5f148a1f2420a8b8c96bf173c4238a4112a61634079858b137627e45af84710b9a0f2c6c48a690f862f362108b8c96a3211c4138a6114ca268c4a9858d179a20d44dd89f91b2e04043d88b5114ba371c6714d978b1a027c04d807f00fa01744dd89f90102017c08880b70b06163400d858b0f62379c3478695046a09a425b828d19d30e9c3df4835908e2f342f98a51104e29844a9858d134601fc03e89f90102017c6cb8a350222336405e8ce914d21ec46f385cd0e5e20344028835088533a62c680bd1482020402f8dc9082610ac6748a449b93163405e80f314ca29043f6807f00fa020402f844b039a33a452283e10642362e2298c3706e133a66cc83d90f6230ce39a85cc979b254c4138a610142027402d805f1b9218725c6c31919d2339a4d1c82714c2254c6e58a65104e29844a9805b137627e402f85cf0c3a16342c58d8d021a30cc5348d8b01d6160c2358bcd0f622e345a884b714ba1efc3e289a29b17211c4a9882714c2162c03e805b137627e4040805f189a0cb441a87b102c22d442398d20986729943e18d8d1b16364c4d1ca5900b626ec1cb839b147a03ac51c8ce70b06266c23c89891b8e253452a89878cf61bc46c148db979a1ec2413cde1104e211c4a9858d020e28d42cd859914a217cc52448d38f121cda413c953167e29044138a690842234a46bc6830eae35a2469c8d301e6378a469ca591482209c5348a650f86254c03f807d0b9e112c2c688d71482377c52287c30142027c3ee8ce707b628f46ea898706ea234c46d89a511e6260c4d787b50fea1bb467f498794b2027c04d8239048628e41cf871b0521235e4cd89951312269446b8987134630cc1ba4ddf98360c84674c99b1abe0dc25b9c8f311b5265e34786b6904f211c6ef882712a6028404e88190ce9209e4a9805b00be187441387b5131625d44ac89970eaa1dbc6748b7314b1379e00e80bd1a41265e4a98a6500b6017c30e88270f6a26144cc89970b9e201460d8de6904f028404f86ed1afa209c52c4d7d8dde35f452a4def8f961fd26f6c73507b136264a98d89101137ae03e805b018205825e6c9bb13f22f326f4c3350f61362e4dd89f90962362a6f3c835148937963a08a5c9bc7254c2c64de1908e377e2fb85fd1b5229426ecc3710f4a1fd26eac07d13f2044466c80bd07a5211e4a980a1013a016c02f88470c2a36e430d484792a62cfc4234dc190222e4e3b78804908f29646ec8dd514c22e4c52a86ef108e181c5288a4d12a61f7c4088a690c4629343e68dc11bb7370c3fb4dd99baa298452c8b9314aa19ec37788470c0e294452689531bb229a440287551bb5377619f87b09bb737545308b9314aa19ec377895316eb2dd43da4dd98f9a188c6a987f3135226244ab8b729b4f369c2c64dd59baa31026a9c0a1013e354a6ebc0f30b19375640d88469ba735743f9484792a6028404e805b00be186433a882114c2211c3768a65172629543778a591ba3028404f87410f321d9c52e484792a6028404e805b00be186433a88471b232084530484792a6016c02f86191726295453285cf0142027433a8a4d0f8e27d404889b70f6a26144c38999131220644cb89a914d2339c3ee8c1b147a1d343a5874107b60fd4522805914ba0cbc42389911b82214c3fa87f70a5a18b403d87611b21373e60d8c050f692e4e5c9805b00be186c3868bc29b9b0cb43d84dcb814202746e4c8210ce9371e3888bc29afb1bb45e14d798826108420d8d7c97272e4c3868d789b8b1fd46e1cbdb0f6935ce6b984cc9b83104c03e805b0842106c5208a45066a0f4c0b180bd0b1936fe26887369b7b0ccc3d84b9392a6028404e805b00be2e4c3478db90c2a36ee3868b249b73207c33a4d758142027c40d8d749727028404f805b00be2e4c34686f70d6e1e7c40f84950c2936de51c839f14792e4e050809f00fe02043c38811172536d620d87f49b670f7418d834890af215c03d4db18d1a34ee37b86b69a6b326c2294c738142027c6394b938e1a1e7a5b2cd6106e125164a38944906b017c02d88351032186241fc68f106f0cbc3d84835903229946c489530b9e27e402f805b1376187441a87b1062e2d7c19783cb147a17341f884f508da29743e287dd133620dc4658b65069120d602d805f0c3a362421c8a410ffe104c4a980a101362e4c53088350f6a1bb42c584ab099e296424a8d3a906b29943d7805b00be18742e789f91376261441a8997107e29743e287dd0e820f6c52a8d350d261a441eb815f004120fe4c28835132e260c41f88d30f5e29944a985cf13f2017402d89bb16a2057c2e6873507ae0f6c20887dd01c21e946d380c29b3300740af8d209b1320546c4895300be016c53088111032299430e8d991b5f1da44064d9992a6173c52e87c51a6a0f4418b832f101a28f467383f11336366441b80c511960d2269ac07f00ba34d415b4dad84021ec26d5c48708ed36a62ca8a489b4f03cc1b84d898fbe017402d84111032) (ReplayFast.packedGroup 6 0xc8433e823b04160a741b981f111b13a6e2c0857d01d2365c74cc1610b9539160078011067d385657b859b14f1380657b85d515d5333e55d8a051539333651886190af928c62c181910af928b6086838a94531f1c3e48ac8944b0b3439c4a21923617544bb4a1d867e00fc020838e943301a40b04a15806200bc1b34a1180860104375499383ea264a506ca6d073a2a72504c68f0e721ae41008992940b084c5d44a0195760e7453c49fd8b7a1cda4fcc36306c20b5c11849f78e0a1efa4f7c31b136b084c1a349a5882a11424ccc4f508ed264e167822e93230c8420a824306de30dc22849898d2e333a4c0c697199900864e9802092fb272c4be497b93de25ea4bbc9db12ed25d64f5897492df27cc4b7496793ce259a4a3c9c7128d24f64df893c9267278c499492f93be24ba496c9c31259249e4e789269237275c48d408f9376023a48cc9bb123123a64dc88e8807b00b401e497f80623912025c02d0095009604980350049023e4da808e803300640474017802e023a00ac015011d0086508802092fb2824010497b945a00824bbca19004125d6514802092df28c40104967944a00824a3ca05004124f64fe802092672884010492f943a0082496ca010041249e506802092372854010491993f20082474c9f70041021604280208107020c010404380860082020c041004100f601e8020810f021c010403f807e008202cc8e900b10036474800c80f724f403d486b927a21aa426c96f109920c64b78830905f25bc41748bb92de22ea447c981111d22064c08880905b2604416490b9302249a44cc981113121be4c0886e90cf260443348459302211247bc99312cd23d64c9890a915b264c45648979326225a432c99310c9158e4c885629107264444148ab932222aa44ec9911139224e4c4889288d3262423448f3933238020bfc99902fd239e4cc892e91bf266446f4891934a224242fc9a510bd23164d2892c90c323cc43041ab91e606aa42dc8f310b502d647980b4918723cc4734885928e221242cc94710b121464a388509183251c49941f192ea07c23d6c97f0f5922fe4be87ac912725ec3d6489192ee1eb22b1c9190ac5223e48d856288d323d4234488591ee11a2195c8c30655220e45f832a91032304195487f918a0caa0f8c89103e1218644981f090bf223c0f841ab910a06aa0bfc87f02fd216e441817e90b322040bf40b590c202d2428c85f016901ee42d807a909b216403d405990a20162425c84b00b120c64268058801b20c4006482f905e0032416c82d0019337e3e98cde999f00646674ccd8032333259ec03916792f5e33d8bd698771a0c61d4cd3866e3852611c32f184531ce4088c7296831a6466940f9806e03e2186c0970619073e04a81ce81ab009c06a44a18f9e2d0210bc029042d0866014821881f700dc07d424b8072092a124c0390491127e01d849e890700ec25044818056120a023c02b0901009601280468a8f02642a340d3804e034a74bc7c30fe93a5638887be9c8b0b3c7224d2b8e0e34aa665c0331995336601f8cd881d700bc07540ed805e03b2077c02f01dd0c5604f831483af02740eb41db813a076a025c03d0095077604e81dc97370aec5cd4b9780862e5a088c03f0221099e020826684c3010413040f1805e03c211bc031046d076604e81d884cb01041324269808209a2131c04104c512660198498846b00c411a4231806208c2119c031046508be018822e9c8f00bc7234d978a1e365a206c03308193a4e0e684529d23064c30e8e8f80d61042746c4f30b893a2e32185c4977712cc3754979933225e45dd4e898f2e14d43cf4e878d1a32ba742c04909993a0e253858a92c325d44b04e818956131273fc049027539f61a388cb9312232a73dc2290d7125764cc895c9cf31bb43df4e77891211da73ac1b907a539ce15583d090a7214c03d4e718c762022737c6cb06dd39b62f48e6b87f21f72734c2ef05da0dba733c4331ccb18a43fb4e6381960fe41a44e6182f60d22427c059127a213a72fc5d515b1397623887369cb7123435b4e598e261efa72bc67b15b920a6414800c9cab03cc729c49b0b21394664083d091fb260447e4e4f85c20b7c1b74e4d85620f42725c3db1c9303141a448fb932623ea723c0b9030603ba722c1f50469390e0fe81fb07a139063d7868f0d260adc1e84e3f8d22389a71ec2cf07a138ee3aa880c9c731d045704e378e121efa71ac2450d0e1b3a719c4930d7d38c63ab87f2968f2d1c03d4e2f85660f42716c4a30b1d38ae19783d09c530f6c10383469c4f122435b4e258c3e162a711c4a30b153886322880c9c3f1c643dd4e1d895a162a70dc4930d6d24064c889009c33095c1c449579312255c3674e17864210ac1db4e1584ba0e426a2c1bb088f06fc2c64445888e02242224d238d32348a4acc95712b226244ba89a911b235143fa4e13970a0d1a708c6110c1e01b2306c60b0c1a01b2144c289050e133a707c06900d6102225fc4bf0b1d38360df844897af1bbc3da8bd70da1382e1b1835f031e03b2704c3e115a1381e01986ba9c0b0c8420a836e9c070c5c3d84e0192f21eb26ffc1bb0b1937f640a8c409bf720546274c538082314a6fcc7770876201a6fbc3110eee1e726fac02f0066160a6f9c70b0d7d37c617a87969bc70bd43cd4de186360c645594ddf8882))) (q (q (ReplayFast.packedGroup 6 0x2a2c2e885590c4627fc4e0831b08360f743fb89a9134e26bc6af889311be239c41e83b7076a16cc7498147028a07bc2338a6b105221b43de80f9073a0dc454341239df2048c2b18a8f15d22bdc5528b7513ae2bf25bac31b151e2c043dc8b7515f6106c4f783dd184e231c46e8bd9076e0ed43fa85ad052a1d5444886790e712dd6376831b151e084c33e8d81134e2dd269ac61f1bad2dd6580841b0fea1d5c77f456382463be45ba8563150a2a9c5578aa30c46106c3fb89a9135e357c41e8d35155a1bd47af4d358f7a34d40e68a0d1dd2090c6278aa89b371584416456396ea048c77c831b0ac6366c4eb8aeb0c46106c1ee87f7135226bc4658c35107a0d1c7a1cf430f69275e37a89d69db71d4402c896a9b373b6c6cd4ee184da3ba276dcef9184e0c6c30f862315e21ef42c680f3083627bc1ee88c711922d2447683711d262adc1ce8a748ac7158c18d8b750246159477c8a91151a2a54311841b07ba1fdc4d489a7135e232c6af8c3511be20f41db83b51d26050c0a38edb152e1ed437786ed15261a5479f4edb94d60f7418d87bd073a11446b38349150e0b0c727820d01aa227e15088b110d1158e5ba81231df2158c5488a39151a227c37687b9152e1bbc5498b3f175a3cfc0de86970d321944770892c913f188c7b18a970f7a227c6278a92913f19f44ff89c106361d5c78b87f30ac2157c4d489a7135e357c6ad8d81107a3444366820d093620a42c7889f01e63c645438249073a0b7c1ee8eda9ec7188c7b18a931eca166c5358f67820e2eb27b2ca870f6a2f6c7584f638c463d2a2b1cb7502460c6c2b18f630c3e188c5758af10cfa084c3dc858b0dda126c6c089551a32313c5764f638ac63be46138d9a9ec3295c50f88489b37310458345638636159477c8d9b0c462bac4ea8a4b0cfa084c37a87b5130a252c46488f30d5e0d1c1a580ab0e861d1423083e50ac633aa6cdcf610dda1bd43798d9b16062cfc5d68f3f037a1a5c34c8651125e3b86770810100953d8677c8f5f8f6a3d764c18bd91d6d3d6e1098d8096eb048c5588b7518822c72799ccfd134a2a0c1ce8ac49b03252c46486af1b020d2a5bacb0b15363b444ebc7b5130a23244f741239df23144091861f13ae2c0450b8aff13b2293c4ed8a51151e2ba457e8aa51e6618ac3168afb167e3d6c57c4a4d820e16324ebc1230c3e31447ae862313ae2a345268af315e23ccc5778b3f15da1bcc3ab868316e93d76091861f18a23be44f98b1d13e228bc5338a6915362c7c57a8ab11e6618843128b19167e2c4c7adc6f30f6a26140f8898a9eb31a247aac55f11e507c65bf831b0d0623cc2b0855f1e7a1b3c3ac8857105a0a7410481f09e7b090411e8b3a824731440918b1f15623cf47aa4f5787ba0d227aacb1d15362c4c37987b5130a232418d84950b0603147a9cc9b06913d361038cee8247314477c812315fe276c5288a8f15fa3ccc57d8f511e9a2be27a8c68d0dee2c92091cc511df2048c54c8b1b1e7a2c4437987b513062f643f98757162e3d3e3478dba9e7b1a3437d8f3e82473be479e8a85138e28f45568f331556048c5548f4d8de63d2e3ab8f479b861fca091c6fb0b3629b424a8bad0956160c09184ca9e7b3cf47a34f4989362cc27a3cdf5092a2f0c2be8e110d7e0b5c3f14f3d9e7a1bb47a289a9135e232c6ad8c35107a1ed41ee841b13d6298454b8f33162a11446b3826d1a213d1677c8eb69e7b3be479e841b0fee26a44d788cb186a20f479d8f298d1a0f747944f3b87ba2a4c79d8cef1e8709c42284f418d1a3cfe59f8bad18b215040de86509e7b3be4376841b0fee26a461a86fb1e771ed45874f39820e0e2a79bc3e31e6b083c1a34f339e6638443f04f338d1e1f8c16b82d10d7a1ce439e848f0a763342796cf0706912e7e34787370fc21f8c5cf8f2c9e6323844988cdf07693cbe34787e10fc61adc28b8f2d83261852795c83d135d3ca66b38f27840e1ae2792c70b0d713c8e2158b589e4326a44d389af1196237c41e8f1f86920edc749845302d6029c0cc8f1d8296035478dc86710f53c6621583709e2f1a0c3ab88f3134e1fca78ac4951e271c4435b4f118d1a1be43714f0f891e11da786cb390e8620aa785c42f085a2122784c0d5105e21a2783c3db0fd53c161ce87bc9e07051c5a74f0190ce212a77fc6ff15f13bf65268019002a005c48d4efb863623ca77cc7cf0faa2bd277bc86f10ad3bd619b82629de73ac4778c8f3134d309e20d8c2713dd3bbe43c8b3893df0f744f74eed8f9e1f345644eeb8f9e3ae2774c32106dd3b9e152873a9dcb2bf42ea8af09dc7193432780189dc314cc29e84cc9dbf3afc239858e9dbb10541f084509db72a3c67e8a6a9db324bc3a089669daf2afc3a08aba9dab06e40b14ed39602175457a4ed196161bd454d4ecf85fa0c04102425b84b61baa766cac115a63ac458e4ecb960e3b263a08b149d8f0acc39c4ec58a721cda761c7010dc53b063e487c515a13afe021803f0b1d3af60e6865c9d771f1c3e28aee9a231a0c6884eb99d663ade20d87f69d6b2c643a08b0a9d67325c5594e078062381a758c42b0fed3abe5678abd064210ac1da4da196162a6c5898da115893ab6018802f06c53aae34e8ea986621ec2753c7c90f862b5a752c69b0f613a8e24384c69d431a5c3714e9f86c20d9c19882309d3b) (ReplayFast.packedGroup 6 0x263c3fb85990f6a187c7c18a7687c73c741f18b1f1e8a3f2e2cb8a809f93156c2ae88289f8f07ec15a4f458f9e2a6418d85951636106c7e289ef1e893f1646388c917b21fdc30f858d1402041c5614a0191aa269c1b88d350fed0f8e78e812307c61f3c7b987cf14010f8e1f1831b1f8a28045418fab87ba3eaa500cfc51536165458e831b18a23c143dc8b0b158a27bc4638b4906de090c5004fc58b2a2c742cb8a831e0a3f0e20a8ac49f830cdc19c896e9f7f09742598f969f7b024c04b827a9f7304f42e34fb185c60bb413a446388c623ca5bac65908a50f8e2d183e316ea3ec4314862708363ebc3fa8fbd0c3e3ee27dec31b07ba3eac2ca8fb38636289c52f8fb3118e2d2446e83711f773bdc05683b69f670c6c7c4834901923eca686c983131e2d2441e8d0c9f67289c52f8ef71f66235277bc3711cd23bdc07c4fb98636106c1ee8fab0b2a3ede53f8fb5949a2b027d9c8df076e3cb41da4fb18b463adc7d7c9a911963cdc7c4831b178e26bc41e89a711be106c1ee8f9f08a20edc1da8d6706920c240f180c90b2a052c513887b10fa20b44588f9b0541326e5208d8d14690f8e1f183b10eaa1f8c3f0860308120b5438b87968f77052c5d582a087c70f8c64d8db487c736d41f187bb0c4e18a420d89a911963e244d388df041e0824109831b0b461f8c1ed8349076e0ed4064814b10fa21e445889af107a26a46ad820708a6114404a830904da09c459c82a11a22286c6d18a1e8f771eec21787f3135e20f47cf47bb8b460f8c3f989a9134e237c4d7883d0f753eb641387e08f77232c7c4831b178e357c20d83dd184e3a4c2288d6706920edc1da8309061609b410480c902963ba443d887d11620a847cd882d140e27ec50d839d0e161eea7cdc55b0d12224a1f1ca3913860f8c30f87e116d2180c300831b07623e6c3aa87f107ba3e9c5358fab819e3a4c7d4cc4b06913e9e2c6858b020a04040b085cd0a6e11c427c8ebf1f4b1a747d1c2a90e713e6e51c89c307c61f845b482b90c5227fc51b85a308363e6c3fa43e388361fdc4d7883d134e237c4d488cb07ba106c4ff8a370b46359c7cf83e31f353e8620d8f9b0fed3e7e1ee8f9d838e114a1f1c3e306360af420d83b49f3726a44658f89135e20f44d388df0636106c1ee8eef08a20edc1a480791f33029c0a5887d11760c327c4c31b07ca3cbe06883489ddf26bc41e89a711be26a4465831b08360f741db83b506921144053814b05ba3bba78ec1231e3a1f3c7978b1e9e3b048c6208f1d1f122c7a7cbc019002a01027cac34902da0eda7c9c59b15013e46282872c9f132c6c54c85a31f113e3e34786bc9f1b1a3437b86b89f13298c515841b1e3e1fd43fb852d0c3e18a47c487b50de62cfc5884f1d9e5e340478e8ae29e1b1d747864f1d9516283c5238f1d0c52189c7c5cf6f1f1326144c788c911be20f4790c31b08360f747904f8784261bd442e8d669f0b084c5834f8191963d761a48f53818a160278fc9af107a269c46f89a911960c6c20d83dd1e3d3cbe6808ae69e5b0ba442a4f2186920edc2288e9308a6029c0b5830901aa219c42b4f1d8636168c20d83dd1e421fda605c0a71e39158e29c8d9682473be4091856315622a845428aa5181616545564c0b954a2a8c3118aa1173f165c3dc87bd141a1c141908aa9048635922b1c1231df20c6c2b18adb16022bfc5478ae90ab23d7457e8f7f15ee2e7c4638be917b222444c786790f6a1bb4379859915f229dc62c8f830eaa302a5cfcef916020c6c7968f5315d218b4315861f15b62a3c7bf8af70ab2293c4ec8a17063603240678a771f0a26a47c187b5130a23cc7c08afb173e3cbc3aa86fb0fea2be421686850d0e2cea7c0c62d0c563d647c04f83951e1bb43798af90d1a3e0a7c2ca8f186a224c3da86790dda1bcc57c8f83895631643b986e70b221ae40f9810704c13e0634588291f022ce2796cef915b62ba45478f7f15ee3cb45808eb715b62ba42ac831b1352269c61a889311ce1ed42d986ed0e4a3cbc57d4f2d86363cb27c0c42d0eba1fd2796c5cf0ae63cb27bfc55906361bd43da898511e619e433d867d15f22bec25587011efb1d9c3714f5d8246158c56d8ae90ab23be47ae8f7b98a22bda7bcc8c3135d3d76547831b13de231c448867b189e2be22b1c1231df2158c5738af51eba3dde2ca8b1c9ebb2b9c2ac8a9b1eba3dd66288b0a9ee7165c5414f5d86361ee44f788c7112219ec500c6ff1625158e0918ef90ac628047ae86231ee3165456c45e18bca17844154f3786363cda7aec5951eb915be1a587a70ade1aba7aec5631eba3dbe3da86ed0dea1bcc56e8adf0d1a12ac62c87730dce1adc35c848903e600841308f6b86721ec2500cef914022bcc58d8623184e3d166288b0894033be45008f450c462b645788f6b1ec53db62cb8a749ed7188c30f831b0b2e29d43de858d073a03cc55b841b06e23da65fe89ee9ecb163c2c684b1095a194404482629403269c47389a906360ec45008ae315e215642e88623112616cc33c84d1184e2c1c3928b15173e1f8c3f0873d03260b4417e8615056a145c0fa86bc9ec731445754eff8ab615744124a019dfe26bc41e89a91abe232c18d841b07ba3a4c2288d6704da0dbc3dc87bd0e16280277fc213193726a44658c9b1acd158e545856316eb165454b4563951a)) (q (ReplayFast.packedGroup 6 0x16946a64f6388363dec574831b07ce0ec47538afd1f0e2bdc7ff8f631a9a40b446388dd200d3d8e4cd8995186a2f643da87f50dda1bcc3aa8fcd1ec540b61f3831b20570d2406290299a9a409e2e78580a00f2f641db85a50fed3ffe57e831b15b617642ac8d4d1336265461a889317b21ed433c87f50dda1bcc3aa8f6398b22be27a0c0050762048c753841b1f2a40844ea8a1314963ffc7a08af11ec6231c5f48bd91342401c3fb4f63a04228147b14f4187ce3e1c3da8aeb0dda1bcc7a08aeca04b063409d502394f22aec7b38b02a04317543118d4d193a1fda80bc39d1d29404e0d080ad0295261e7c38b0b07c70c6c80b400587c6001454d831b02460f9c4c3899b11960d245028b0b018a3fbc573498795ce2a6c8018b1d07ce353480988cd129e2b9c2e7857d08f23f846278b0b130e2c4a80cc67b0de21aba809c5cf1795400e573831b07ce3e1c585901907ce3e1c585900315cd2f2e18d8f5c800b0f8c2d183b102463a9c0028a8f0836215652789d9142e0c6c1f3901315fa2f2c4cd8995119623745ec8349076e1fd43fb8c2902da029c7f281a510a92f2e18d83e71a9a142c5e5901b02e205ec1db901f8692407646588e0a03717bc4188936a0272b6c18d83e71f0e2bdc80990199336232c80bc349202b03147f7501395b60f9c7c38af7200735347f5c5cf1fc100161f185a302460ec4753841b000a3faa7f8c01712593fae4e08a3706360f9c7ca8feb0fee26a44d388cb1806237c6b383491a9a0edc1da82bd03c6029c2f3884b109e20c444c88b310fa08640a5874100ea0a827f5cf9513fe28dc18d83e70c52189c809899b132a232c46e8bd906920edc1da87f5014e3cb2002c3b11d4e00125e0c01712e9223e5608ff914fd001680185a306360f9c7ca8feb1f02266c4ca88cb11ba2f645e38d671e6e0d2450283b7076a1fd43fb8209014e0ba4314814b10f621f443388b101aa0a843ab872b1126223c002900b14a62f0452b4f8186360f9c6a685cf20261fdc7c089a89f2b0c6c1f38f949fd7168c18d83e71fd6266c4ca88cb11ba2f645e38d671e6e0d241db83b50fea1fdc10480a705d218a40a5887b10fa219c45880d505421cac449888f000a402c2cd8a5e9fd70c6c1f38d4d0b9e179c5e58feb20261fdc4d489a71196237c5e38349140a0edc41880c5014e21a406a859b1fe1404e32a8d4ca0070c6c1f39003156a40447cace6d1336265446588dd1f29404652389d10b460c6c1f390110fee26a44d388cb1abe300c46f83711a9a0edc0d085e71fb540465078a4713a2168c18d9007201f300c5005003941e291c4e885a306363c7c3fb9003201640367368b371cc5402e313862906360f9c803899b132a232c46e8bd906920edc1da87f52013031c79650078c4e18a418d83e71a9a179c5e5882b109e2ce44b490070fea26a44d388cb11be3f6c1db500786360f9c3ae82e9076a1d3c47088cb14092f2e18d8bcaa00b3c0406a500386d2168c7fa861f20033c7c3fb4fff86360f9c4c289831806232446f8bd91a9a39b41db87f70bce18a47ed4ffd800e03527fdc757161d3fe630f8a4c9fef1c9c1504ff5956a3fce5268a729fe32b8c5838fef892a160a7f6c107026d3fae1f38a5f148e3e1c7f08a529fd3166c5134fe78d2a3f4a7f0c4950af93f76247857c9fb70c6c79b83491062029c43e814a87c7048c1f18b0115363dd62f18d4d1336232c2ca8a051eea2c721f1c12307623a9c20d8fdb151e3f741f1831b07ce3f843fb89a9134e232c60183490ae635327f0c31b07ce06941db88e111963dee5028f7a87c73f7454785a31fc2293c4ec831b07ce3f941f187f49fcb0c6c1f3875d0ec20ba457d8af9076a1a5437f88e11196359c50282070d722bda7f0ca8f149e276450b85a31fc13f8e18d899b132a232c44988dd076e0ed40f7872b0542014c107814b01920d327f0c31b07ce3f7c61483e39352269c4658c0311be3e2479b8d4d076e17ac1f1887719d53f7e18d83e7109a214c43e8fdf1a9a17ac2f68ceb17973cdc1608bcb118d3f7e18d899b132a232c46e83e3076d3f76547831b07ce2bf47c38af71fba26144c188df17b20ed43fa8723052a1d547e6873915f53f7657e8a8f14a2276c3da86ed0de6166457c8a770d1a2eb46578f6718b2041408089810ee6005c01f4fdb8b460c6c1f385e31a9a266c4ca88cb11ba2f641db83b50fea1fdc17486290c4e3f6c51b89ff173d3f6e4cd85a307ce0ba4465831b1ace3cdc1a483e3041215ac43e889311623f6639582a09f4f03441a64b9f967221e41f1c31b1f120d24064814a8247048c1f18ab1155e2e7c6808aa0973f2abc5528a851faa2ab420d87cf173e187c7eb8a3d138e1f845b486030c020ec47828fa7153a16343aa832109422d960798b649faf165c5364fd58b2a2a927e9c70118b13f462c680f3020e345c54e4f1d8d0219fc41443e382460f8c57f8f1d1a022b6a78ecb01151e293c50b85a31e3a3d0c4f78f7a9f9f1ae47e6c68d0d1e2be47a2c75715f53d0e1ee841b0f9e0c6c46388dd17b20edc1da87f50fee0694174852d127f20cc49f862e9e3b2a3c58083dd08361f3c57e8f8715ee3c746778f45135226bc61a883d1e853d1658087cf151e106c3fa875507ba2bf47c38af714a2276c3f087e316d20b5438687969e3b2bf44638be917b2) (ReplayFast.packedGroup 6 0xc247904f29816a206c0024f2181aa218c45588251eb20a8278cc6950f6e1b941bd87b081f715942d1841b1e3203ec5318a2b0aca1f3c18d87f71852187c314858d01e63ca45408a4d15860dc45008fc51692237c4758f209e531f3c3fb862918521fd45318a2b0b460c6c1ee90531efe23bc47688cb11be3ffc1a4900907693c6620d85a30aca1f3c78c80fb0fe93c662d185650f9e0ec43aa80fb0bfa36243fb861f0b8a171c2c0857d0a1e11b468680e501b62c840b0808b01063e946cb4d1f8a6e13e244fd03f0b8902d600280b50fae208a435c86701a902d605a89a9119630d44358a8f15fa1ed437686f50de62bdc7948af890d721ac00280b5113e2b8c54b89a711ce1f3c18d8d1f1f662bc42ac85d111e616cc33c84d10e4a309c58a8b070e7a1cdc4c987890d71347e05a886b113e2a5c3e78ae30b463eba44fc9a9186a347c2ca8f6e90d702d4828886b152e2bc482a8f19161e1f3c52f8a270aca26bc41e89a711be26a46ad88cb06363cdc20d83dd1f3e3c841db83b508a2359c1a480790286051c104827104da0354688889e9e33415453f89a91abe0c6c5d68f671e31410e2eb9042a0af2c5433e8b06a0ab26bc41e90529e3303cc78c8ac0a0a7106c79dc3dd1d2521ae05a90510b36159479d886b1519408e29e865090d726bc41e89a711be26a446587cf0636106c1ee8cef076e0ed422883490586050c0a382dd061a035443588bc9e7702d44d48c350b3626bc41e88cb0f6a1bb437a86f320a6408c55e842b1e75408e37986f50dda357c18d90230836412c1b85053935230d44d7883d11960da4811841b1e75408e5dc9022a0a307c405a504b81e62eb20f8c5a30aca03ee3e78f1e816b02d407d8aff151e2bf4816861f03e229dc526904a83e3187c57e81f120972ae42158b3f18622be20f8c61f20962ba4316862b15fa276c52789d9142e1f3c59f8af90de61ed44c2898b03e22bec2c5858d0946043475f904f866e413634e87b0a097044c2fe90498b8e411e6868580a08b0cdc5c55043828616d2820c1b9018503ee3e780fb1d6d40fe0dc85caa07b21344464f83949a29ea791c259071134360c180b901d503ee05a87cf0636187c31180fb16362bc42fe85c7027a3c8c6868f7f86360f7474983b71ec7237c4764d0d8c462bc44478d0d11922802791c61f0c462bc42fe85c70856223c56081130b1a3c8c2c040fb8b3603ea791c10d030603aa07dc61f016a03ec54c8a81149a2cfc5618b11085630c637982430f6a2d2c77440fb8c46187c18d80fb151a29ac6868a4d167e231c5f48a8715262d244c7842b094230c41b740fb8c3e1f3c79187b50de6106c07d8b3f15d903ee18d85fd1a1a171c463813d11ba03ea791c61f063626144c188c91692343453a8a4d167e2adc7918aec9a1b17f42c080c51a4e0d22290c31b1ec503ee69383b6816b1f3c2908afd1d6e2b6c2cc861f15b63434574862b0c5a1f3c5478f7f15ee156453b8a4f13b2285c18d8f830f6a26144c1898f11e62d2433c841b0fea1d5481d8af90ec21a1c36486851672215c1b7882910de051c06480fb016940ee37d8c589a1b29dc30f8d0c9e5b0c6c1a483b7076a03240d28f2c9a1b168c5268ab908562a3c5278a1706360f747a18cef13de343457b8f830f6914862908fb3205b1f3c75b4fb38c462b642ca8af09ec70f947304ecd8a1620aa290c7cf076214847b18eb11d9a3e2e2ca8ab49ec73d8c81686270c521f3c7d98a47141e3e2c5714fb38c4e18a42d187cf0b2a2b0421584a107ba3eca290c521205b165c2cd8ae29fff0c6c1f28cf49f570c6c7d54ff394120ed27b1ca971a3f165454545218f9e148475b4a09852a1ce2290c61f1fe6187c091c595149a29fa002c3b102463a9c0028ab10a422a9455185d51a3d1486002812307623a9c5588aa50b463d8c50489a9134e26bc6af88df1ffe40b454e832108561484809c3e905820ed2290c42b0bd2179c51d89c519d621dc190837120261482816c83d1e0a40bc5364a09800a048c1d88ea715623d8c552902d154a282453690399836268441e902ea0630c8478c502f88363dea504cf05153a10ac75884a10c3e28246018f749ec7001409183b11d4e2ac47b18aa1205e26a44d38c351806306c2e79030a067166c5365031955a40c45428f5f0dea40ca818ca850c3e1ed43799030a05f0014556812307623a9c5588aa50b3640ba81bc70d0d7140d61da83b90652052a818cb3f155140be536902f180640c475b50339fc22a9a818c61f149a2a74190842b140140be5528c1b205b195475b50078dda1bd43798aa717722aa25a6c6f304862d343da4d1fa00e2a8c68f8aa494131f741f483eb1411401e4d38fff9806306a7b1caa508363d8c4ca8c0317b21fdc30f8f751fad3dee1f08e929eeb293454e832114013d8e7b18aa49ecb28f400a8019002e251a504caa50c4e18a451d8a03138a1d547b28b3910561d2c3a38aa715561c2c3478a090f613d963aa87610eba2aa455586950dfe31627b1c5e318353d067748a9c800b048c0028f4115363d8c7698d4d1336232c5028b0b2006314458e4f639eea2c0250ec107071e0e2c19b83391eca287272fc5e31cbd3d06002812307623a9c7a08a8f151a106c8104f41800a0c6c09183e707623a9c7a08ae908363d8c4638be911ba2f644d083b70fee)))) (q (q (q (ReplayFast.packedGroup 6 0x207c7ce47e7903e1f9a82fd05d07692e165c28348a0bb078c15e82a0a0b7166453550598c622932828c1e5043140fe064882ca07b06941748b38a0771a14449502b8ae60d22811c8c3134140860a3814301a9407e33c86b8a02303147f1500d8be61602804c63d0c723e5a803c0350072286c801c21304ed3dd67de821314a5254e7ba809d0142254c33b4fe38c0e16027d3c67d11213e762fb87e090a3156418d80c9028e21427bac09d014219d27a0c31b07ca3e9a799c68d2075342e79587f69643181c7f043e393de2baa002c00507c62ac45428aa51e663f8c7a0861f0c4618a43138aa308361f3c51d8a031a161fd42c584ab15521d5c3b08aab16722c844d08c03107a40bc7ba8a6c964328ec4e283b118363f942e785e70bc617142e3882b154213b415c8b210b013d0620d87cf154a2a1468587f69e33196c2294d0b934e300c60d85e31542179c2e787cf07c23f944d7883d1352356c6af8873083628ec4e287171fc22a9c2be87410e9a11e4555882b1e823c6455486f10cf6406468586ce9e331c5c3b38f189e83106c51d8a030eaa3c64554875f0ec23e7459c4f1993ee1a543728f1904723d027fbc2af0e713f962f483eb0fb93c8e19b8f229fc73ccc3eb882300093f7e17182ed04f13f6e3478b249e670f8c0028aaf10363cca7e8c5cf1a4d3f060e684569e670f8c5578aa5155a3ccc2ca8aa09f2b1a1c11e86ce9e670f8c5568a851e662a9c37a83e315621f3c552841b1ebe1ed430f862313062a8c5a485fd0b8e28747e88d0c9e670f8c5588a85155a1f3c5528fe10bfa2a8c80386231ebd3b862cd8aa4930f106c74943e3816a0f8c4c34d8f9b1e19721f1ca9b16020f8c5858213140a23345f488c9129e26844768d4d1d6a173c2f18ae71dc22a0c7bd8415158a15f423c848720323f045b78b129dc32c042f18ae70b9e27cc813857d01b611e480c8b130ece1a543d88b350e72080450843e396020f8c5f489a11a9a173c2f18fe115cd0f8e54d8f95163a0f9c580831b17520f8c57385e319ca3534541899b1342357c41e8e95073a3b821f1c3e707c53b865628f33082a3b827e7c82b038e0c2459c4fc5928a19727cacb010b2a400a4c3c0b5000a2c7c40d89869e673ccc74a4f43839a03524c3c0b516022c744c38f1f8b2a2b9a4c3c0b515362c741ee8f8716163c7c4c288c9130d3c7e3da8bb98dda1bcc5dc8b12930f2a6c58e83dd130d302e0628584973f029407c4b7d840e2df250ec5fd0b0121562fe8fe081f7166c58040b5863600143e780b501f6285c4ec8a4f151e206c57f83e70836215456d8a1d0fee30a43fa8fe518162e7c4cd89951342232c46e883d1f120edc22981a51ddf40f40e74b9f8f9e106c4ec8a4f143a1fd450b8d4d0bb23d0c4f78ba915ee081c3858fce943b0f9c18d89a9134e26bc4658c0311be20f47c48d4d076e114c2ec85eb03323f6a42ac41b07ce1f3c18d8565143a187c42a858d173e03cc6a68b8d1336268455c88cb107a29341a48453023a29da50ec41b07ce1f3c18d8a1d0fed302e1f3831b19ca231c5f488dd13420edc6a681a50bb23f7a0f7c1ef1fed2e7e18d85cf0b4a16041db80c5203d2696465834881f71f3c18d80fb07ce269451b89ff18162a2c2f18d4d1336265446588dd17b2106c81083b7076a1fdc61487f5034a0ba45cf4d65980623524d2c0fb07ce1f3c18d8c0b083640847778f1f0bc635344cd89951342357c46e8bd9107a0edc3fb8c290fea069430f8fe31aca025c4d28fc49e3f3bbc3e7902115b23c7c7ca87f72022400630f8ff49ddf0f9c18d900d0f9e408477790009fc700dc01c89fb06ee40226b2c31b132a23741da82e9076e266c4658d6500f6213459c88b310fa3f8c2ae8fc9029608247d3500d8bc63394805cb371a993bbe77787cf0636403481089d1141e402a804ca4d140d3f165198a4d147d3e0659b83489ddf165c5234c0b81f60f9c3e7831b0aca3bbc311862908363f147ca8f811336265446588dd0692302c1db4fc58f9e3e047d9c9a11f4320f47bd4f21873a364a777c5650f9e106c81090009acb009c014834c943b26a44d388cb180640aa0f8c0c5204d03ee3e7831b01f628dc4ff841b07ba07c45458a1d0c3e188c3138fab14d629342c68a8701e628041b888c911be2dcc7c48f2d135e1fd250ec3dd083627fc4e08a370f9e0c6c3fb89a9134e237c47383b5052a287454685590ba2224c2d98cdf0cf2134439e8a94943b27fc51b85a306360f743e7841b0fee269c46f83b5135e20f44d488cb1ace3e7c15e8fa083e303ec54c83b103e2187c3118a8d0bfa16342e38581036a02f468680e502c107c62b280fb016a106c4ff89c313821f3c1d887f71352269c4d788cb107a414c53581f1151a3594543839d149a2874083858f1a8a408a6b2c31b0f9e0f7420d88df076e051c0a183b51aca359c1a482e503ce0af479040fb816a1f3c18d800501f6206c5158a6315ca106c1ee8fab15023ecc31186290c4e3f147fc8f8915863bbc2508a0111be3cb27d9c41b1f562a041ee87cf184e1fdc58489a9135e1c2c4658d5f107a359c228826d1dd23ebe5618f7f873a1efa7b7c39d13ed3ca620d8faa81f71f3c18d856501f63ca451589ed15e6188c20d83dd0fee26a44d389af1196237c41e8d6706923cdc1da83b720a611441048143028e) (ReplayFast.packedGroup 6 0x263c41e898316922f644c288df1192300c1bd89f30f86004c008800f062e26e44d980231e5a249c1978335128e272c1f890d308420dc41b7834708a605dc2f587f51852066c17682c910913cb63e189b91366008c20d83e11b6a306c8098c29076e0ed422981770bd620ac81e4e4586fa260c5ec837b13e61f0c0098011001e325c3fb897d08360cd4493437d86f2276c0098011001e0df46e5c9750f6a28863768a158aae43624f3c4311cd21fd21bcc0130022003c1bc49cf8b0600824e1c2b10e7125ce0098011001e173c2f18d8900410dee032800f0022004c40c89db06f30df41a8c9750b2a4352032cdcb06f627cc0098011001e2614601806512f6279c4038805037e004c008800f0c7619143268a21011e306c6fc892680cb28544f3837b13e6201c1bc8805037e0184032863b0c8a19340478df91c8a0d4485f87e486f71ebc0198031216e28540098011001e372c4c18b4917b226144648c03062e26e44d98033005e0dec4e189cb08420dc4796832f139e1f3c77584a11852069c7348b39106625cc84680210b0a435c2e78c1b12f542365a48e6906de26cc00980110046003c846892d048608ec3b18fc91f4d42364dc89b300260044011800f0e060e7c499893d048a3f248464f2d942a0df438d83a89387004c008800f06fa25d41968335128e273c6fa89ef13a6270c2cc8399137d0dee50a80130022003c6e5898316920dec5ec898511be23244f383170f5e26e44d986e5126619ec86e897d065a0cd44a389cf1bea1f3c1ee841b1b6a274c3fb8c2911e63e242ac8f2ca1bb004c007801113ce1ebc50a8dcb13062d241bd86e51266263c41e8bd9062e00b4018842106e20dbc12189c3051a0c1c22b81c301e60da41be802f005a04cc1d5832f139e163430f8eeaa1b7070c079802f005a046409989be86f70c5c11c837b1396381e210836e9b97279c0098011001e0df44ba87af0f6a1bb470389df0dde3f4c4f149e780260044007837d12ea00cc01789e70f6a1bb486c858313a616542ab89da93cf004c008800f1b9627cc3aa898b13062dfc5ec8db5124e0cd44e5842121b61fd43d090dd1bde279a86ec75500260044007837d12ea1ebc01980310ece24cc36686ef216d36d63e78db4a1b7126c5a48bd9062e10841b887f901e6187c2c94dcb8eaa004c008800f06fa25d43d7803300621dbc3bb87750ed224cc04789e70d061af44ef86ef0f6a262c5bf86cd0936193c6e58808a1b300cc01684ce942b004c008800f142a4352869c7c319cd362e2ab84ce942b004c008800f142a251c6c583db07e21f8c4bd50c7837e06e41ea50b98c7e2d5a098c02f005a074c0dd81309b17362c4f980130022003c1be8975137600cc017802d0b3216544df89db0aae04ec738863b098e074c5cb88049b17004c008800f06fa25d42cc89bf1b162e944be4d8b862e1084017802d1b1528560098011001e0df44ba831700c60184017802d065e0cb450a89cb07b642e486389f3081e434c86b89d30b3226fc6c5c13b026e070c0798d8aa1af00cc01780130022003c2c285fd0c0e246c31189daa1ab37d401050d38026004400789cb139e0c5c017802d1dd626a44d78d5f107a0dc422980f3038604c408c893ca18f434c31d89db21aa431c4df50d580260044007837d0b3625d2869c809100a1ddc3ba8dff011d43463bb8775011d42e619689cb065e273c209842b13e6201c40487770eea193c047437d86fa271c19790b9142a434403180611036103a868d0b90f79433e77f8895042d433637190cb8dce1dcc13050b9a1721edc62050b98f7220846fa89d306fa271c0098011001e0e8c85c893c86fb004c008800f06fa25ec864c81b1881431e030802f005a4302862c67f0d02209285cc59713b53fb61d287bc86fb1c5c1be4ba5805e00b47f6437d8f5e381c4ef8df513a60c5c019802d0026004400784cb099e1ee43df849b095624cc33d837d019e26fc1d2839d125a272c10986f107e2090c5d2834686fb19ec6fa89d3062e004c008800f217224b410986f106962e9c465897d13360cd41be89cf0b1a353433290c4a17337d44e983170026004400783a507360fc41a488cb133642e42e785d90bc6246c4ed86310b8e422c62450c58bc6276a861c3a3137d430609d8137035e076285fcdf50c2942f606890bb88fe11f45a750b9802600440078c1b124e0cbc4a38ce70f8620544f950b78d7a277a85ac891132942ce29c85caa16306cc0ec50af81ce0d82856c717099d42ae202840700d92e863f187e1080a101c5d04ca98fc61f8435c8193195142a65b987aca14f155c26650a584262a6a851c3d305a20f62850c2e503ce0a7a84fc7b101760cec021509d8f520d1a84dc43907a142663e48b5596aa2b2a84bca51002e00544bb50958d020c744494f7d8d2a3df2849c681063a23ca848c3970711423e01d882b210d42365a4889106e20dbc34280f501ee2cf2845c1b50221422634b869912cd421e29481a9167142161b882eb06e5420e063831f0691307e2c085830326307a840c71520ff0124265507d8dea1ed283dc017003200fa83cc70d17b941de3158c7ca0eb1d9c37250738de61ed2838c2d30d7141be4108c40a0db2f7c80c4d3b892e34ea835c62b0fe541a62cc8a78a0cf15642da5065816e03aa831c9850f69321640f8c84a0c3)) (q (ReplayFast.packedGroup 6 0x18600780110026018c4e389cb011e0c844938dcb12f61e94032802f006228844f9842100c2276c1b1836512e60f6c3ee899b134230d441e8cc708a627ac0e690c2923715e42cc80d280c3018c4e38065005e00c41b283db139628844f98421001e0044009808f0642249c6e5897b0f4a01843ee899b132a268461a8bd9107a331c3fb845313d6187c0e1882117f1018603189c700ca00bc018836507b60d8c4e5800f0022004c0478321124e372c4bd85cf1b12274c2ec891b1daa27ac1d188210c62004c007801113960c8449380610ce2075c81ec15d0b8d3b5600780110026018c4e389cb011e0c844938dcb12f6173c6c489d30bd617b451089f308421e944dc89b30046331c4c1898f17b220f43fa8c290fee114c22882e3033e0b144244a21801e00440098063138e272c0478321124e372c4bd80611442173c6c489d30bc617644ed891b0c6a42dc1ed90bf12ea331c4c7883d207a206476a50bf902e32844048671087a075a81ec635207942de03189c700ca00bc0188364a07b114c0e188190ce1372e032802f006234161ff83649443004c008800f21aa023c3d28063138e01940178031144242dc4ed8063138e272c032802f0062266c4d08d5f186a20f466389eb1b960d9468283db207a0dd2510c00f0026004403189c700ca00bc01890d1011e1e9403189c700ca00bc01890b6811f018c4e389cb00ca00cc01780130022003c0188a2108261054210892713e642fc1b283db07fe25ec4b990f30fba023c3e290dd13bd43ce85f8063138e003c009801100ca00bc0188df513a6276c868c363133630d466389eb074624f62cb893c811f0f6c03280130022003c3ee87410f8e259c48d8769101a192c324808f21f60ac42e1873aa17f272c510842113e6206451089cb084227cc2098e70a0571f144bc4dcb939610844f988171da9288603189c700ca00bc0098011001e00c46e588d511b2357c5b9894b123e2dfc477898f198e27ac1b1836507420e8c1ed892d127a114c2288309061607140e681c913b634144108a21189e24cc62889df0cf643544dc89b300461b44367852b167220ac23f90190416142c7e4811d0af10de61bc893c9b97004c008800f1b9623bc61a902b12ea331e03189c700ca00bc0098011001e00c41b190bf137e0e7c49687b50dea331c4ef502b93960dbc1b880f300c6271c032802f00260044007803106c60e844968243175a278a79ac5d90f8e1f72783c81b189d372e4e5837100c6271c032802f00620d941ed903c9a0b018c4e389cb00ca00bc0098011001e00c41b183a1125a090c5d889e296cb0fb479a42c387da0d1c16184509377178c6a64127826642c42c640638026004400790d500260044007812712f6432403189db0026004400789ba824f272c09389f30842018c1f889730f861f745c689a1107a40f24ddc59512e9198e15883d886f7212c44c821886a314a4366412780c6276c0098011001e37f41a8406380c601841a081270822198c4f9863b06f626fc5b289bb1396019403180130022003c2098415124e0f44879880c96cb00bc01681d3020a04ca4ddc00f0026004433189f30c76049c4bd837b137e26ec5b287c7123631242c58105103220145cb8e7096cb272c18c800f0022004c093897b07e2198c4f98bf701e60dc45c688d50b9e23246c4902b13a5198e00780110026049c4bd83f106f626fc4e58319137226cc017802d08421f0c331837101e604cc0e1845311de23ac4658bd906921fd46148433014a3bda331c7c307e226e44d9802311aa357c60188c911de26a4869834721ea114c3fb87f518520b24285817705c6067c424412786f626fc00780130022272c18c802f005a049c4f984211a0a187c318891b0f9a198c3348c9716ca04ca331c12713e6003c00980111a0a18c448d87cd0c3e272c210837b137e0c64017802d192e26a44d78d5f107a0dc407981330386198c78384529a0b207c4e5812713e610841bd89bf001e004c00883190b1a03cc1b888d916e62dfc4c7858b093612ac4998dcb00ca004c008800f0f7a0e943dc87b1125a1bb433c8d048a6b0ac439f41318606112a093c37b137e18ec409880510120c0c09890d1024e041429a8674a1a326ec017802d026616440e98b9682630dec4df813121a13b564e5806500c2004c008800f082610544048807124e18fc32086351da943ee158843b07b143e61f88421063226a44d790f79196357c41e834706de09b487ac3f108a13cbe1f78f2e99e7105467950f385fa023c3bf82b6a1e3266c3ee50ed8fee30a449f437b8026004400790ed06f542fe6fa90bea1df03cc5fb45358a6a023a4b9c97313b543b683789db1bea165c4e94ed59daa023c17e83d8a1d7070c33850e98e2e2852873c7bd0f721c741d350e58dda1afa871c75b10a5331e01980310dda1bcc663443388660dc40d387f6a1c3029c0a450df886603dc1b850dd9f1e259a86dc6230f9a1fdc2da8413027a0f4a86cc011001e004c86a50d788be138269ccd3907a542fe2cc89d2998f331c4f150b79a720d927cfc4191f3d42363e7842f1cc940f686d845282eb115c0ba84509e5b204c4024e4587860ad24e7c63510110dee4ba8379806600bc2cc89ce80cb004c008800f00ca0dec4bd881f06f2276a1bec21507da0d1a1bdc0130022003c86a8e4506fa) (ReplayFast.packedGroup 6 0x18c43374c25866a1ec43cecc2514ca1e74528913b903e254a895c363016e2da23ced13b14c21e746d44e9b858a11423f2c8130fc91e76413914d08de16043ce869d123202dc74d858e85070e44141838a9d3744ac52a808100fe01f44138581229a11bc3ce869d123203847b286792276298434a8a590dde11e43da898512961abc1098a3900ba08d404f809b093612dc5eb823905191e7652e8e9b2256295489d8a610142026c26684ab14b21bbc24d879d229f2dfc468479da256295489d8a610dde309453286790142027c68c86cd14d21d54408879c9d37209c2c0914d2276298437684b70b1e162c05b871b14723a6c4a788d09d37453423c912b14aa309453288270cf201f404086af04261f843f48b5d147a207c32883ff1d354536413857ca28f104c749512b984a2994346868f0e1a028404f807f01021e643cf88110f0d37960e28452984b209c6124d4182be0f5a612d13b14c2028404f809d013630943378a511bca16542cd8a49146a3f8459f858b0b1a15f452680db14aa296424d8473096e0494520891903f22f5c1498d409bcb309404e80a10cde294489d8a610b0236a2612cc25228e028404f807f0102379452a868d0e1a44e26f2cde5184b44ec530914714d21f0c30f87af0142026c03f805f0d2a1a3c34e869b14b2295448c86ef184a44fc26384cf0936162438d8a3904c61ed45eb8243130629045ec912a984b451c53487c32276298430f87d700ba016c2c080b901c21ed420889831af230928a4c3f10691451e8a491470e1a29548a78a51229a15f4524514f903234ba8a6d13b1ae1452e4898546a29311bc02f91470d62295489f84b70b02163c05b89190d3a37928a3c0a1013e1e643fe879ea28b0f6c1a75141816e163a89dc827227629242be8c410142027c03f8081102a450452a868d0d1e1ac489c5141904e44ec524857d08de1c5c6208821102a206c53291410b01450e5108452a283028404f807d01021d043cc8a5d0e5e1a7448c80b9016e172c328858ca277028404d805f0aca44ec856913f88de126289ecd1b0ff144ee347868d1882028404f807f0102205438591398f0e1e6289bc15f0b9544d66ae87f4a2671f845324d2f8142027c3a08d2ea2631da452e512f9ba22992896c09d01360e5409c432b905e0caa895c39108261fda894c0e70b01449e35787a9069538ae1ff8e2aa24b0e34663838aa247007407651219ec60ed288fc32f06be44761fd83fd00d9446e19d833d12f944663838be0a22f0e841d1804aa22b419c888c8c11359443e34986bc9b37157c6cd4e8189562eb47e986e91d42040434c80409993155c38084ab1d024444664910f081a445488b90b30c7a19bc0d78590a22f1dc431c8542a22b1dcc889c6e905e61e62887ca410e0212ac2ab8e81221e33245d68b3f037a18e48598b4112fa02dc2c04cc9a222290438084ab0aae3a048878517199618245d68b3f00da06f4330863921660c3c664511194821c0425585571d02443c266868d1e6632bc3738773216618f42c881050216012c128803ca21f007c2378ea10b161b9c3b98eaca21b1f84306910b88021f8a884c8731196427435750e98aae19b286cc2550dc942ce5208017002a00644be50ab967e2eb40de811096eb2dd432a87dc96eb268441e8b74a13f0cc41998666a0f71fd46148dcb05c62ce2804c05912d61d3a7dfc6a721393e5e07080e902c53b7e85985c697430c641b7400f801e2e8275fc00f21553ab600790089c8b003c83d4ca9801e32a260fc00f183d387e007909e9c27003c7df4e11801e3e5a042c00f0109020e0078082807f003c01f4087801e021a020c00f0081010e00780429423003c5084e0b801e3b7a5d2c00f1c211836007860c96d3003c70549e3801e2da2036c00f00d9277e0c9818707a9276e28784f6938f0b4472249bf830a0582333c00f1d7d0de616782b484230c6470987b480cb0d841b283a10461018634a86ea806719ec01780311e7a2ce413a82c5105500c61208fb10d9d00be108820b169d00b60078041007e0c5c18c831b12fa338c4934023841a0c741a54013821e0e2a008c39b1c3d003e03080130022003c01189c7005a0e5c1ca837912e900b6032802380c200cc017802d0026004400790d91d5a25d42cc8595137e276c08381330046278c25585910cce131a011c03113be004c008800f1d5a25d486c8599137e01845d28399125a1bd410987b5130a252c011857520313ab686c8ead21d2276a756c0610b2e26fc1ce8eaca20f1c645d7500ba0162ea2882c6950efa270a881c811100d44062ab8798a1ff12ac26550fd903a1ee2879c3ed042a0d3a86ec30b042209d2011c03113be084c4a588c920320d3c1a582cb07de008a4dcc1c9019a216a4d9c3f50bbe1f72011c03113be26e4011850908fa26cc67550d58c5a1fda868c10f0721019603289c6a1871d5c6f750bf860e1e624d9c9b300460c7c18e8824a16f10944244ead974a0182032c0651d593b562e285410e6d37d63bf86491019372e0ce819f0fed36261c3859293d720343c4880893a7075c33a4031806600c435f89d30e2227aa663c2ff04c5288660188ec942b08e41c849d39bea274c2ca89db0e1a28524f9c31f11e5272e3e287dc85bf0bac16f497383d207841a342df85be1142047c3250aba23ca031c0a5169d))) (q (q (ReplayFast.packedGroup 6 0x41c1ca838c813b006c075409b946a027404d81330276326c07983a51ade0dcc51c824314b134be3898b2e9a5710845ce8c969a4f189c63e4d1781ce0e7c1b14b2f874a1efa534c421174107f619a8c8e812307f4130405b904e016c597913280b7024402d881514d132b62388da498e7345c51a4a5d83ea08c2048c05b14d232b4408809081430314099409194c2297451a8d170121027e07385848123299404f874100fe01f40408f6507e232b4530878918e6297451a879d0e363f4c51c8a59042608440488a40813f016c53480a1013e1d04898879898e7298402d8a690dda1bbc639912f14b132b67d68cac9a2f017c5288595104e44a45244d1381ce0d92681c24f071133c600d80ee99af105468b4cc3873e039c73f4cad94ca2cbe02d8d2f14d1297602d8a6914ba29946978815165d321e229845905c20c3252ec05b14d2209c52e8d0314c1309618c8372965f298452ec05f0b36294251ec76f198527d63b08e9705d6255a48cc74b1091236e00e80ea80bb36543fa405b80b60174413836900be29443ce8c9b0b2e29242be848711b5017602e805b00be2944530891914b21d5c2cd8a350123041c04849b7858a0b2c22c40918dde1ed44c288c91296027404d809100fe01f44db8081026604e489680c507323d948798a39042640641a7850907de0fc476d491994c2016c02f8a510b363d9c51a405d80b6246437686a100ba28f452e8a61165e29643788a390736344c4fa8234965f29746b78a6094bb1bb43ce86f50dde28e45978a58947b1bb404f809b147a298437a86ef147229641c98cd6947b1bb463c49578cf61b3a48cc91914c2255c52c867b00b60da464d8a5d135226bc6ad883d0d9e08e46128a3c948b178c6734a3d80be29443f6807f00fa29142249053147a2df619690909233016c3ce891892af016c3ce8957147234ac53089198f6a260c5ec891892af016c52e89a9186a41f4530895714ca1bfc6e84b5183e608c24abc05b14ba26a461a907d12ae298252ec79d123336d48a8405b9482246451c805b12b229646b78a6120fa260c5ec8b7c92b3108433d86f10486256436749578142027c6bd405b92ae246451c805b135230d483e8a611036354a02dc05b14b2255c3aa8d7714c2290448c8a390dea255c413807f00fa020452e8f650426349c1084a5d94ba1f3c63b8a4494bb01f403f808100be294465f8efd192e187c6f5405b80fa01fc040805f14a2290465f8efd12ae1d5448c8a3908421fb4225879d0eae090c52e8d5310361cdc39c8a6109ea321c02d898316922e847748a3d184629124abca41123228e4210805f0fda028404f8a650f861d0452e89570f321e6c38b882292af1d543b387f514b226a433d86f10486255a48cc0a1013e2d443aa891914c21c643cc49f5813e026c14981f30521246602f8a5114822d443aa8c8713062f645a48985119210844fa8091136e209c6568a590ebe1d843ab8a5d123229943e1874b1cce325c4298b7507e60fd4675491980fa01fc040805f14a2290465f8efd08421fb4225879d0e6e1ce427a805b0b8e187c64b87a50f9e0dc452280f30566308c48c8f65067a030c72583d280b701f402d8cf100360acc0b04cf180fe017448c815f056932fe3118cbe995b028404f8cac990f1e743da86ef1fa629625a8c0a101362d445308b7d135230d43da86ed0dde35ca5beca41084201fc3f6807d08961e7404087f51d2e1fe46f78db50f421f34532861f14ba291477e88270b8a171c27a815f22ae24641598e2b0e720f447b2876707b6296437787b50422262c1038b7f19e208125a8ca410842209c5a887f50f86299440d87e096a31c64520842113522d445f08a3c96a3357c4658827013e026c18c8ba116a208e4524828d16fa16025a8cd5f1196027c04d8319174208e41468291040e0e946b58a3492a7017c2cb8a50908f02ec3d8405f92a636446438a49108e0274050866f22c629a47f08a55227629943e1861f00be126c2c484ab14b235f45eb87b50472260c5ec8c971d6e1fdc5208a4508262d4202fc953190e292442380a1010245347f08a55227629943ce809b00be3a8c26684f70f121d046ab516982ee114a8b2c11908a536de1f88d7986320d22423cc87149217cc4234d4987ea351e2f687dc990f458c534913b14ca1f0c6a485650142027404d807f00fa017402d8081104e45343378efd0c3e17642ac8d47190e325c3fb8a41020e0e5409984111c8e35e2643d13b14ca35248b18a690f864594530809d0142209c337807d00fe02048a68efd0bb215646a389a9134e30d46018c870f6a339c52c86f31b6d351e30f85650142027404d813b027203146a385891482325c4d484c7124211e42bc5165a2c629a46a49165084236345205165813a44ec532916314d2209c050866f0c3e1f0c3fb89a711ce300c8b25167a1f2325a8b2c09d104e02846a4866f0c3e458c534913b14ca1f0c03f807d01023634318844b1dfa176479a8ce71836419c1ed8a3d148a04f46ce4c878142026c3da86ed190d3bd61c58ef5071d458e050809d104e18ec33751619b7e16ca8afc0cf069d45761128364a2b71d8474b515993521fca6a4cd4914c220844a94deb8f3a171c3d8832f1bd5455e0608deb067624628aac3f308a1454e27a85c497b72f6c6f751519bd229128a6c0a1013a) (ReplayFast.packedGroup 6 0x1084364868500c50b161f887c311de266c4d490f508a6339c162907b02ee3b32625cc4b068d489e1ce839b009539ce2008e728fcb181c3f25225902639c2911c39b0f7d48863e987d11591487e3f187e10c1e3afa031c3f106321fd44d489a7135e232c6af8c03107a0dbc1b88ce705860d244b9817b0a16018a6e9c7571ba6344290ecc0317a5486e4f7867b182548663ea83e10836306c22984510bba177c74d882b20f5485e15780169987070c66152158cde1e44338521387ae06dc0b152118fd2483e201840100d9483626b8848a41720445ae92098fc6481e2008ba49aff0d7c6bf8364a40b207c8864ce18fea30a46704e9b85963a6a901c3230476381a900c8df14a947fe0b1806d036e100415383d0a3fb0f348d451fb8ed61db400a51f9a3f21a6c34e892ca3f31cdc39e82fd0ed63fc25e9c5a314522f4a8fbc0db0b0147d68fa8a910de62c0a8fac6ef0dea2a4a88bcb090dea2a6202dc05b222d447e02d911ea21b016c886400f80b6003a75fc05b1d7d3ab602d8eac9c8b016c7224ca980b632a260fc05b183d384e02d8e12802f016c00b401580b6005200cc05b00313b8e02d8ee2974b016c5d2460d80b618324c4c05b1311278e02d89e28097016c0254b9780b62e5a036c05b00d947ce2ad855d167947c61a3834b0d5e05e4284884aa3df1c043b891ed89521ba28f5c05b00be005400c801700861ba26a5c3991a9547a602d85ff0bf601b28f3c18d0b01479616b8234a38b0cd45fb863b021a043c406858b0a7e3f948e282fd07b206140b151e387323ce28f0c8191ce12f0602d80191781375602d86490c9637528efc8071b8e0e428eec7a906e5476e55c824315f14766349868d04c9475e2108370a23b016c88e51d585ae474e0c9840e911321944444ff180b600647f851d180b6386c75f4e1180b60e343738e110dc9473e29d91cd8b9a2f542e291cb830e421a8e4c58d238f02dc08851c588760f4417e880c9ceb06fc73a4c6198c24062226c2430de219ec10986af129225445a488a917d20dbc13a844d068d470e3d786e71d420c0413051c180b61814304806ca37f35744ab51bd8bf6172a8ddd1b7163e1f1c57a51b78f861f3457951af80b646bc3f087e3080a0ffc5d2860d158e46dc56551b98e7a1cdc17e82b4a36f16542cb8ad3194229c28dac59714e146ce02d8017002a006449351ab8e6e46ac39d51b190ca21b28d7c05b0fc2469c1d88ef90fc6101475f8511235b1da439b873b100e46ae34e91a985f60ad28d3c05b0c023afc3f151a580b6386c65451a38a6e11c427b51a1803e13c415b4bbd8e122ef28cfc10d0721467610f8ecea3371e144065087836a421a090c1210312075a8ccc1bf2329465e37d86e4a32b06dc2e3519382ae0f5a8c8c2ab0e71463e3778aa8a31b166c552918b8c723a0a8c4c7571555374638d8dd0a30f329c09c489d8aae19ba44ac89d112946161218245042d43862dc85b3034a43828c1c77510094606187879aa2ff042c041517d8376030a8bdc2bb061945e64d384a0a2ef10ac190837681fb03f40415175800a2a7a8b9c2cd062945c60588148a2df0944147516d84be1b928b5c8f322c7269c3fd515785ae0f428a8c1ed0541453664e902ca2771d5c4ac51338e822a9a898c741155544be54f8321153944b628884f8a1372b341098a88999f333c54350918376110a845c5cd0b8a061c0b0508980ce1872843c0bd02c141de02d88091c222012821ca9d14da2a7c809c4151ef53f9602d80151c893f1e6c68af89cbf397c56d85d915d13eb625c84bd0a313d8620685cd0b8a061c28b861c9eb304142c64f3d84a60e22653c1d903b606246534f17831e1042787c39b07b207ec1314eeb85f61ce2758c43f1d613b163268eb78efe2012758c781100d392e02d8017003200544bd4e178996133428984989c2306ec5cb4deb88f2132a6e8c0490521371e180805e9b53043c2c64da58b2e29ba02fc05b00bd364602d864f1dc6005c00a90b3008200fc1c84d8d8b2e29ea05ac341016928b619c8a2c8c2f016c0c1806c8c27184c0348616984f1f3c613402f805200ba6bec7c9202502d63f680b48247165c0914d7b8f963c5a6bbc0391e7935d64f08f609ae70ec47754d718f923f9268cc7d5208533163e88f5898e715047624c538d0634625e1c7cd20ed299601d908684b71a6412d4a618f9e3ac252ac7cf1c2d268e34e89a294a31de40304a49866a426a0f7c2c103dd29063488f0e946b0be47e349c78402271a1bcc1f506f1254e05e908a90771a548444531899614c4267482780b6005c00a801912651e76662809b80b6005400c8017142102060de839080ff036c061407d80b6314a02fc0171c21016e02f8a5100b6295403e871114c2209c6d4407d80be294403e8d7314c101f602d8a5500fa35d4532407d810201fc03e8c731eca016c52a805f14a21e741f88bc30d721adc524820708f2178c4a98a3514820c646c388c7119e232c5a4883b133616543ee8a610f4615e4062809a946b2f0c5248953146a017c5288d8d1ae135ce5e18da89adf104c3fa4827904e016c7f08a549ad710ac7744bc380b62f0c52a4c7380b6295402f8a5118e629846e38a490b2e28d46abc3a31d2931ce02f8a510b3631ca5b4c01b044a2da26a9c3f11b0d326e19d87b094b30c7c06a4a39865a)) (q (ReplayFast.packedGroup 6 0x199a9a3cd9708da021a7b1c3b71ec6261a9a2c32d06c54d0e84d8a9ea313462455444ad8b1a162c7f2810d095a010a9a0c58f021a021298bd31720594cfe9298b0ca67b0224745533b962e1d5c588530f873e0d825a1cb43254e06dc745d32b0b012d0e745840d261e2d0a99cc5cb25ff057c3334b439d324bfc38b8b4308261bb499c861f26354ce620685c4a66f3b644bd4b43881a4bec5a19336a5ff3a2c2068e990b96057c1e5808508de1ec2745d2ff081a4bec99c8e8b14314ce620685caa66f006400a93359db2392a999c741125d286600c801514321262998c643265b006400a8666937f26fc3f452ff881a172c97f84b726594cbe99787cf0f962b42997cad70fa62c62996c58f210e06143f452ff881a4bfc2e2532b81724bba993cec115aa1f4c58b52ff85ea0c0c260879b0e2e200497f5325800a2b1c8da8acaa6432b942ca8afea62b2b5455789ef15314c4e9808adca5ef144c3cd52e180d201ac2074e99a5c2466400b92f726264c5474c53138d261ad49894e99a5ee4b8474c9199002e10ec95383c10fd2365c2e2861f02ae0cec21a82f505f6104c23c9321257e4c943768719264d4ca61f88aa6a64f4b549638eb50fee4c2c4d4887325b14c96248806d2647088416c5321a5ee4a9c1e087e925c2365c2e2861f2332005c21d931f88261bb498dd2d325aa4c6a98ec33b257d4c6e6ed92caa5ef4b848cc92f7002d4c662cd8a82a62f3cac81752d1a5a22c5297bd2f7262b1a7477552f781123a6400d92f7254d3a663868e98a6270cec17f9311855a0812986c43b087a005a74cce9925c2007c24c840d0a26171438b81bf002e0bd421d930d261f1fa41e085caa61b496c97f530b95222c0c5828abb2186357446b52d5a5824b52984d07d15353a663868e98a60f3a9c3e78ad4a60b2b1c981c59914e13bae1818eea9d33007c24c840d25f601a474c52d5a5aa2c7a980c59515ed10a62148ae6a5ff1e6c97ec63110454bee0df81b70b913a6600d8e98a5f3110421f8016a5ef4bbc2c052f595aa4bce56692f18e822b42977c18302c14bb60028ad4a5d70c6c64140ef826e04e40c480eea5d33eac55652e78d061b3a972cae10d062b7a971d1db151d4b8632192df896e162a96ecb1f162e374c58852db9f262bfa95ed2bd15b94b6696192d78d5e1d04555821315294b563e187cb162d4b4e58a8b0725a31d0458d4ffb9ff62c52967cb050eae2c0a966cb1d25574aac57352cb9d6a2c7a964c31510461e6a963cb0916222a645618aaf089b0c6422652c58f96374a961cdc9160a1a0c58152c18f861f1458c52bf8d321ec295ec5e315ed4aee18c8b4ca573100c03652b780da4ad62768736a32744748c952b3837606d41ec52b185fe112a957c5ff0b014ab658885d915d9453e377914f12ad4aae2ca8b00885316543188b00884f109c2148b38a55309043acc7590d9d497600b925c9a0b0cbc68252a79dbe365c2e552a58ed61db47f252a38f361e5417882cd0e1e0c528b7c21d22dd4a86154873ca53f1de4406529d8f620cc41998042a5371ebc1b152998d2a1de462c52979646039c2c08517174a3afc94ac22706cd4a4e2c5858d09664a460828fe4a51f1a3437e86e49e07050c781523d895648f2946c18502c94a2e17f8260a473193c91c4e818e023a02944ced715854a1e408921ea50b040406152398c9a017a8cfc63b1b81434607f83ae9dc70ce419b86669b2306e419a83d91cea0b4415b46e18dae193c32686e110021ff45dd8d910f5e026a5ddc64f0c9a1ffc12f8bbb0f5e0cdc93586ea9777097c1c890d10b12096a3ffc339002a097c8cf46e18dae193432786e1021a0ce400a843f23bd1b8636b864d0c9e1b84403843f17763914705809a8dc31b5c32787851dc62eec33346d78dc21b5c94246e180364964370843f0882493a370d25906722034370919e8daf1b5c406923919a649ac2c946d7887e11043ff8bbb249e1b5c0438697246a0e1c37546d79c8a1b5a942c809100a110491c8b970b214a0e19b8082a503041c2c88e71100a11045cb527f87b20be41c8527d8eee440a93dc48f0d221ada93cc1cd07e2321a93bc253072149d621f8441003103ae2c18a3101d549ce129838e965b1c242528b2ca4e319842be526f95ca49b671c8adca46b00642569234a3db1e0c8f6526b8962010a91cc10f247143468688391233e48e4934d24124c600fa868c44121a1499e1f88452a4cb371c373526389621baa930cbad021a490292fcb3f0a663a8a92ec015003225ba92dc541037e0c0c00b5259821a164a92bc3070f35495644c884aa4a71d04581525189ea46e2927c4b1096600540214bbb84ba1a6400b8783177549360c581d68daf47ac04d86d70b25384e12f8e130b253ee660d83b70b9e3ee290ec3e11ef64874476524b9fca10fc6e3880ca4931dfc4065247865a0e4c79e524580da490e24b857ca4831a6434b803ea47f1b9412f879ca47b1c24374523ba382160291cc7830f0a3f9291bc22d0d7948d67718592a46710e440642bd8eda092e188879883c3078417282bd0495315e62b865ca4630ccc198896ea1c71d74871522f9bf2201c3ba8fe4a45b095c1c6522b996601f23c9c79305b148a611c824314722aea766c5c70b8a055c276806c912b0fc416f8451068e0b0c136824b8496225410c40638f86) (q (ReplayFast.packedGroup 6 0xd940798109000a4c7c6678ad2a3f7208c9e7876d23f61dac00b896f12f6249c4bb93d7260e0f8420d8b74a79f3e943cd82cd05a60c3c16a87390e761ebc279836527b94da638d9368a79b4f4c2c053c9913e13b404493bd0b8e06f431b80c3279e4b229dec15102b64f3c03650d187220e24868803ea6d312dc9b4889f081a160432385c70306421c2c85369a7924ed438093690eaa1db48fd876b002e3fc44138bc1216624bc121914ea6d34ed43808e8d27924c7c25b80c10dda4ef4248858126d24f4c30f84f327b24f6c34e8735279a4f44132806d061e0c129e4d3b5096e4f249ea53e1800a2b4c56a8ad71d4e3d1a9efc00515a62b345449343159e1ed45c3cb8720314f5e3b691fb24ba46cc9eb8bc0a7b71ce49ec921727b60a949eed3d11c954f6e03682b501be02129ecc0e901c201b47d2896f124e25d49ebd3071ebd4f562c787b1021a1a7401f53d38b8a4f0c2e553d1802a3fc48d98bc11eca24bc1f08f86999f44bc3da89851306252c4648b49199e2b34544934320322b3a667cd09199d4f3e7d28082a79b01a424c858101d2037c89793cb926624b4493897512fa10545a653c9865a0cdc19c894712f624b4497892707c23e1c4ba53c5882a2b0a897cde1225d4efe2158ab4a76b4efc9d393b5096e4f129e3c42916394f169d393c1254e28749e1c1b926554f069d393bca77f4b7c74693bb8dda1c0430f92cb26374b4c997931b0f6a260c5ec87f3259e4eec9d553bd893210342e58069210e163a9ddc7570e822c429dccafd14fe165c57153b795aa10ac56153b58b8a4e8420653b3959a2b449a1867d0d5d4ec620d8acca75f106c56a53ad8eae36d29d5c41b15a14ea61098aaea74f17f466553a5802a05829d1c5f319954c7e56a8ac3082a4c7a9d0c5c526d2022c6cb539f962a4e7657093958b2a2bea704ced90fba1d04704539195aa2bfc5578f3b15014e2e8218aa481831c5c0604e99865e4e52060d38b091203024a4c2fb05ea0b621c2c59914f903069c58487271611bc236838501823a644f18949129f0aac39e49499d320e1406089e30bee1c6c38084c1271611ac236847908024e74376939108260bec17a843505b2081c4a48b07163a2c5454b8b0f22762b024a4d2c325564c2c3578949129e2f644c5937b20fa47de2ca8a8e9d33030428b8701070a4e2c236846b09824e7438d846f08f21bb48fb8f610b9a17e41e6806d16a60f041e692d325964b0c2098de927224c2c17a82d9040e1abc4a4894f1746262c9ab907d1d3147de1c2938b08da11ac260939d08de06fc8fb8eeb166a1dac00c539d887610f400c86490eea150a89fc1bf227d4e6e3d89399867a0cec33353978d621ec296cc94b25b14e2e06084c1096e3a349c585fd0be60e144118de327214e5619d8232a6e31ebc34e9370a7273f9495284f30e754e469c8844b037606fc2c85391886e162c3219331802e4cc29c7c645271a2e5c402538d8c8a162a84bc32f212d4e2e06093898e1a332a9c3c1bb1fc9442e88589e2a70b16f44018736a7071ec475583330105286600e84f514314e06580937f9ee62b9a9bec5f900d93a3632292de870b4b7c74686b1096e19141c2537b95c22b9c8618adea6f306440c98364a6ef0e4c9a25375860620129b9c39526894dc60618082a63f2b545618b11163630c454c4ed998362b32746ce8d018212dc96f81bf0b7a190c5a18fe50b1d3a3638b92df037e030474685f3098217f476c84491046378e1818de29db3030474685fd25be13043248803100206fc6f18e4b0032005c00a8ed8a4eb0cdc19c8086943328642e6513f811606dc6cb85cc9d1b030428b840d096e332c89f801d14323a342e69275070b11143d883850b1d49d600f801d1002192493a87e31d7e3772746c0c1199613042068e8d25be1c5c8fbc61f263d3a663a08a949d1b007450c85cd037e200440186491bc6006250cc187036e0582201c7e90802100c1df806d0a1e1cf2060c0c11d1a1ac47758a191d324dc40df848923ed425e88e83649d1b425c8cc8a1926e23a3474c848723ef4d743334e8da12e466450c80c11d3210d474684b723ee16048e3858ea6e328640608e9926df454c5b592fb807e010c2c850979432030474c840d25f644dc2e28e8d26da150400c8021010e1c5c5e086310b2a425a9b6c73b079a172a746c303166a021250cc0c114321ac47758e991d1a06fc9984e8d818228643588eeb1d32454c25b919518e600fc2c84c739d1a005250cc0c1143246649b48c731d324664998536b80863f945ea53699d16171a639ce99018228641818b35010a12dc8a04a19881a4bec5a18a190b8a31cc2a0913f00d646aa50cc40d1432172a5a1c3031dce46aa060cb4301821ac495383cb0f614d9e6ae90c2a6cb25d49b1c02126c316544bb535f96d64d1c2e2535d802a14e489b489592e622528a0d1410b014d6e3da8b1c9a630ccc6985357962e2b0c58888d715314d065698aad06360eda060c0c11d324d5c2248445168612dc2449340a6b30cb4895838c8183191406053578116365c97d535586360f741db535388d6162a09dc133070204ea9a8c00515ad2f265e489cca69f2b9c541859916394d26046844281832d0c3588e990f62171c2e280c1268d2d0e5a18e99254e057c1e59348a69b1d5c3fd534b80324cd29a4c7b108de) (ReplayFast.packedGroup 6 0xf0c23685cb012211bc9e487e8a7d72a841098a8a8123191404852fda23a0f42048d2fd01214b762108ac0a5a3325c55d46b584a60c12289caa7090b44c45574091878611b423791590b96055c44f846b0182121438186b5065e024488e83fb0a264fac00c8315266d024623783d101220bc496e4091803e024415b46b5890a0f0c236889f0b96055c23786b50e06030496893c9878a1ec2968c01f046611bc23592d100da144c6f493c927d71dcc3cd82f30dd54f2600f801904c250da968c46f01220c3c96e82d88123006499b82cd07a20cd40489436890b0f0c23685cb113e055c06092d1065e1214036911d07a20a8c166933700314b461e1846d0b96227c23791590d6a4b5423c86ed090e1c6c9e3861f25a14e5e3a092bca66f14cc2a0879aa5ef325c55f52dd85460bf497b806c8d6b055c35a848d00da190c00c82a3061e0b641e29396a2b3227c76a8e3da7ca00626f6c8151bf12e5696a92dc8d6344c455343cf879e1cf22e1c33d0ccd0f0e38b871b266e030408486b1172a170c38687011c7a1bb426083c28b87268c2e18e9887870f6c1e187af170e44dc4ba8947008200fc496892f0722084c108897c970f1ebc2e18dec878711e48ac850f241e4fac8ac85c30c3e0f0c1ec82ab05621ccc036818f170e4f249ae53378d6204240608e2f0e364cda717c33b1c5d4cde08480c1266e1ebc97f83d2a66f1c0438684b7172a1ac40848e3d0dda1fa423c933727d7360c5c353378c3e4cdc20693690b014cde89b873712ea25bc99b897a87870cf41e1897512de25ec39c93378f864faa8acc5cb078e1cf274cc33b266d360e325833d02be43ec9ae4b958e36360c71e86b102123b3415585c702ba17142798701018211e43768b9507a2394474c878d05b12e565b58b9505ae2e1c34e8ec71d9e005a5c3c975128e24bc499892d0f6a084c5c34e8d929640626c1c1090d623b341558b6b0182360c1e8833b25f5360e3588109172a323a4b3c3150f351ac638d94390212259c2b185cb02ae1c0474686b11c7a1bb43f4861f08f20f6c200806d09224f1c6c18aad162a2a5c5839159161d360e96187b5130a252ca1a87cb160a2aac6c18a94a86b1ed44c2894b25863d1ca1a91890d5e084ca23ca930eae2a52a1cc71b1d1a1ac471e89670e021bb496592d50c3e11e4968d435288e4b424b3c7011d1a04244b3833b0d6238f406084790dda17142e3944109821c6c9d3815d02ae0a9c1e883db08020b54965879b104619bc0eb8a4d2871511e3da898512964b0ca1a92d727521abaa1cd30b258e1d04a1c544595ce510e2cc8a82a88317142e3850f02ae01b2a1fc421157d1ac608486b11936259e38081090dda4d7c30f8563226e25d449989670c8a25bc3ab943d8f963d1aa1dc33d0f6150e658a8b0515562a5455f8213042150de29e85410dd550be5858a9b15621134562515984261d5c3e5910922b14ea69d48a98a68f108455e533785660f6271ec10901820cbc9a393370a2e15ec8f4911d1c7a425a985cabb08424c2a76bc4211dad4fae3aa8f46a713125c84b533782124d1c0608c770b0203a4070849509220cbc88e806d07a20a9c1559336a68f4e249a3539f93162dfc62953478e2e4d1a9b2c5e315c14d1e380942f021231dc0609347226e1bb49f5936513463a3496a85c50c3e4b2ca1a939f0e823d2e58d8f4b162150d658392cf1e8d50ce58a907d152944ee56f8a8b15c244ec55a5311a622005a9f5c10901824d1c9f554318ed24adaa17c1090d6220da9a3c32f0a1e103488e86b507a2367484b815f0c2e0aac153934682131c5c084542da54244929e9d3d3254e365ca15c08b265550a609287bca84f2c0c54989ef155141b6109906d13dd5096a098d659aca306a9a2c32d072e4d143d881f913f1508e20a8abca8432b7c9f3d3e71621507e1b2835f074603b24e7c817139d45368a68c1aa83b162c24d8c52a8373a9c3ee541995a6505e60d8c9d1b69505675387dd07c22b5c8698a9ea827090c70254118fba0f846738a9ea7970ccc9e5540f87c20fc454f41098e1a0422a06ca3914fd4eb657c93ad1595502e5688b1715f640bc53e5409835224faa03c17708b1501656f94038b2a2be2a00c7f727561d5c9fd53ff817a00fa7e1cfc315ad4ff656a8acb0bc62b1a9fdc41b159d19ce31b85c7277a06b43c4878b0ce54fe62108b749dab13cc76a53f7865a0e4c1af53f580da03a491d53f38c62162a9f8c4f30c661712150c3bb076e0b9c15053718f924dc29e5c31707520cc49e553ef80ce055404282b4842f495410b53ed882a2ad2508c3211581026e04d825b14212e165c287b4a7d718c42e253e9875a27e29f3c5e315f14f9639b82fd0e794f8e56684a115754f865678a6115794f7e3c08ee6a7b7093410253d986922a9a9ebc1d902654f063c082a50e714a0e19c9282a76b089c1af53a1a7424a9c9e18580a74f14ec6cb4109a76a12dc08493a70fc21fa43c493c10922287475f818f08123e949b453cf88422aca9d1cf7907694dc61f383baa6d3163c950c0b70ccd47ee34e8ccfa42e1ce2084ce8d276a11e437693690a2e332c2bd91e927461c6c260870123f604243aa8ccf0e5e4e0c9ef4ccf999e020c0ad85cd0c3e06f49f083330185333e34e92a0821347ec41193bd1f4a1e6c04182cd05a60b5439c87af26e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187c4c58b7f207e1fd43aa898f107a2a543769145157e29342c592df1d06163424d84a30afa04340878bd7007e47a42f98e4504720c3ca0582a7086a51f28a2c9831692262c5bf82430da239541ba503f8dda27ce3f892d6870b2b843a5898b16fe27d44c18b490e9a288c52d85a313e630a478683849e97002c11e849f0da10e1655f8c29180635244f28a2314b620ac59c862915f641641c24f0d84860dd40d3949293e72b845118a5b0fe23d2a3f3c70d0fce2c0c3a08b1129362b7c4dfd06128051f9e38687570f964b0c37687b513162dfc96b40338e1a4b0c37689bf0fae1f9c52d8a2313ca2c145868aab152a084c3da8091130a23247868ae10063084c3da898512961abc23e850913162dfc60c8031131e20f44c18bd9119227cc3af8033084a3a6c81f87510f4a25a4797884e8067214c4b2875100a60df418f8032a07f3a6c3a8896512d2214c4278dcb14cb0fbc22949f384261ed44c2894b0d5e11f44c58b7f183200c44648f9513e61e945b291f1207e0d2a4f9c7b513162dfc7ca86cd0d9e260c5ec89851e8e1fd429481a914ca35dc7e489f28fcf1c344df86ed290e2a4c5548b0304261d143da8091130a23247868adf15522a4c58182130fcd3c362fe85850fd203148a247e78f6a260c5ec89851192278450f8a570f9652cc3ad87e70fee109478680d107de0d3a3f3c75b0eba1ed44c7883d13062f643e585a30fe252bc6e5862908a62be41ed87e6a9671ed44c18bd90f963d1c6f781a9084652caa5ac1ad0302075aa59c61f0b4652bc3138af90bee52c640f90e8a95f287c52b9492a95b0c6447954878dda521aa55d0a10e59521e3da898b16fe314c24d87570f9638947a354558be643a247dc7b513062f644c58b7f1e8e1b3474b8a6508ba23ec02352d79e8e494ea4386cc9e971ed44c18bd913162dfc7a386cd1d2e14a40d49492937f4b5438692c30dda168ca2a87b5130a262c4a5895d16fe26fc5318b1116122c5c9d78f4b2676344462993a90762108c3a2852914ca1abc3a188ad11ea117485084e1171126fe376870d0f6a26144648c0312964b0c4df9253160a2aac54a92fd25ae0fc410985cf08f2302e605834ea4a71bb438692d50f6a262c5bf92530eae314ca54d4871e8d04ae5f585570be648540d681810122075c263812b0afd26fe38686ed0f6a2614601894b119252ac96a94a928aa52b419a89bea95b1bb438687b5130a252c60188c92956262c5bf92531a2208e496a94a928aa104c1c48391020e0ebaa55d2c3160a2aac54a8ae125fa4b5c1f882130aef15dc1a754a98f6a262c5bf9455261650fc3a09356a94f04342518042a94b1d1c41554a3959e1d5c568549f81c216128dcd49f05ae1a3c1128ebf09da46e2a50c9230d224a82a4fc22d13c61fa2a4ecdb5158d526e2fe9499812215f2a4bcdb5153d52564b089aa81ff03fc01f54938b2a24faa48c21f0d79523e5a98974a91b0f9c18d83b4a9170724424548989fe01b2a43c49b1c494b7696e8b1ca6bb47a42e34827887a10e421d8015104d4aee27c91369fe34d745b54827882610ec21e90b3104e2f047f892bb1ec952166af8ba0a90719248c1548187a616fc4f5510ba2161f82a3fc437086a005aa3ec33b07b20c140ae80169a830cf46a0547b98ee08b44f154799dd606fca3554778dda1ed2a2cc32f02be51645b55475894611daa39d2a10b0551c60af8b6b21460f4c2e691e926fa064ca37c5110c3951b604886bca8d700545e054698eaa3e9288dc3352235270e3b689c2a8cf3bac726537d8bea4df28abd157045d5196279876b0e6d516e3b08852a4b34964a2d5463a14647a2a30c09128bf17cc2be545d89de0062844c06b2111516ea2685928247048c57e54558f6a260c61a8bd928a951662e68511223a515e6ce83d705f60adaa2ac7f52312514c8618a57143e27841628b10a8a7296c51189e5058a2c5aa28d44d0f61513e5888a9916362b0c95d8aae92fb0b5c2084933928e25f44998975257624b2a26c6910d2600faa25cb0f18a62c52a24c01902ba1732226cb0f152e1134583543987e22ab2a0cc41b1f854f16a0c8b1c8123024496f531b9516090c55a52fd9632434c55552f785562d4a96cd097065e0b3c97e5181a78a2b52765d43915ed2e3e34186d089830b4439e4109952a090c55f40918e2e0242060caff229a2b2a048d4490982030404885bf1d96278c0849435171e4cbc2fb944b08de187c23c86ed289a1c0438d9181162a2c745878b07152e4bdc3ab89591b9a2b028c0d32f0c3e10a46e193c8971f10045c744c181223b2c4f181090c92192c40884c100321ddc8c0444d889a2b02765c0910a2e512c318861d032651242df861f018211e4376864525aa513496587010e364c6c6ce83d3066a4b1c76587b51e8e261496c92cea89b1224084544b890e0422a24c10908de02442de93e52869042604880c10212145ca24870d093151262df91e92892170c851544986760a9c1ec54398e822beaa1ac6430c8e00629ddcae527673f2c57f53659572178c55a5353a6ca2bea048c71701214bde9e48005135221cc9d943c38fe61d5c97b4091878602449a949bfa7621d049d74091878611b400e80912776172c44f89bea8671d04a1953bb8c8a4eeaa00c41515994eee1e1809108da11bc8ac848927754f26a0087f28123) (ReplayFast.packedGroup 6 0x904a5f862f15ca2b6c3e1874d0e9631f43fb84251672214c48892de8c5f18bc7d8c59516a918be411907d1e8e18bc3aa806b09da154c786d2c90f360bc439d48e98c6223a2317c67b13162dfca57898512962f444c18bd90e3e1fdc786874d0c5d23a638686ed0f6a263c41e898b183200cc1bb88e91f61451688e832f216f0f4c1e88157292523a637688e927293ec637687b513062f64816898b16fe090433d94af130a252c5e885570fce3ec45728ac70f861d2c3a68f4718fa1fdc64b87550826109455a8b39066a20ac0b4806d1f4a428c155815f20032d4c0104fb18dda19ec3da898b16fe52bc4c2894b17a2155c3f3871f1f621d3431794b69f631bb43da898b16fe19eca57898512962f442ab87e70e3e3c343d287c300622abca5c8b4d254a2b0a786c98b16fe090433d94af130a252c5e8898317b21c7c63e87f7070a18bea5c8031155d0e1660190b686ef00cc1bb838520c25014830862f1c8b47dc545462f8dda1ed437690610c5e187c7228413083610845638ab5066a39cc6674e4595b619ec30f859b228a4002317d061297a18ba4b6c59512da2a92317d0610dda16545aa898b16fe19eca57898512962f443eb871f006218bc5524b558f9e2d52317c59512da260c5ec8c290c5d25b6209841b15960cbc63b8e7313c518be376859513162dfc120867b295e260c5a48bd90b461fd478687551572187c2d1893f032e53021c2c37700661bb41c28adf16221ed4317940292773ec474b82e105d609d23f3c0911c8918be4c18bd9130a300c32987c315be278452b861f0e3e168c6a4874d254a4d1c74b8c2912da01d431787e7127525b63b1896d0fcf1d2c415438586ee1f9c5458a9923ee2a2c3298a3713fe270437685a30f6a260c5ec898b16fe27d44c7883d130a1d2c60187c31a921d341c2884f105630a445e8b39061a067c22b52a5989223ee08792a529811f9e37687b50fce23ec1bb49998d362662a60c58b0b1a129c251810d23f64bea47dc823264223eca5fca47297b165452748fb930a252c3a6874b0dda262c5bf82410cf652bc5e88c030c3e52ec56d88fb097712ec2c554bb8f86189c3148b39105652ce2f483f50fb923ee4c2894b0e9a1d2c3e1898b16fe090433d94af17a2263c41e898317b2300c2d18d490b2a20ac1c28e9718521d5459c819f24ae115a3f3c37720fa1c342ab83770c3e00cc376898b131e306441e809111f60d0472288e90fce52e4a59424184821d844ab54b988264ebc197911d07a238bc1e982ab0462185c1b254b395ca19ec30f94b3228a2b0aa5bc98f107a3a6aa59d0591e97166454047e78dda3d2c3f348e9812e024c3768279048628fc1968097012a23a422b4f4b8e96260c5ec86ed13162dfc4fa87c30cf652bc32985a3070a1fd46148755127e372c30f8197130a1bb433d898b16fe52bc4c7883d13062d242d18f0d1e95524e155806c9e97252c3a686ed0cf652bc5e88c031a92114c4158ceb07c2240c7a58eff11e6220c051858b094e128c8fd80429c8b13b42fa851891d3025c04a84130836116452183db07a238bc1e982ab02be4df48a988e88fcf260c5ec898b16fe27d4329867b0b461f9c7225169931e20f44c28c0307ea45a43ee4e458f86260c5ec8c29148e262c5bf94af131e20f4329861f0b4624fc8a281971b962ad4229858b07b60f8462484a709462b1c086803f1c8a10d471747e7948e19ec4c58b7f295e1fc43f348fb8dda19ec4c58b7f295e26144a58bd118321c7c9ca88fb155e00c457248fb8dda19ec4c58b7f295e524c47d54af807600e436854938f86260c5ec85a30ca60e14614898b16fe27d45a48f0d130a252c5e88c35058a2a7482c94098b3229b21c2c67b13062f644c58b7f13ea1fc40d489570d9a00e41c253959eea28ea47dc98317b21bb44c58b7f13ea1f0c4c2894b17a230d433d8aa1141e4fac523874b0d5e23ec3f882c486ef187c38680330dda2c0c54887b513062d241bb9061272a2b34002941315760cb43d88eab0d3624bc086858ca72b333c155840116a6350449791f18d3a0cec717946513860f5c0db8016999f278c76643778dda1ed44c18bd9161247c456e86ed1316260c5bf8b49272a4c043e18679290e168c1bb8ccf2811521e3b0947d88461fd2667c52d0a521b4c1218dcd15750dde3d486790f86187c0cb81a9034e1fd43aa86c906ee2aec2c58c49094e128c0868ccf007d50263298a1b14a624fa9cacadd2602168c3768a5314362b7432993952811502e2768518a2ab0c2c8aa54098c3e451455d905920d14e564c58b7f272947c65848add0dda2a9c8f893010dda1ed433c898b16fe286c52985a30ca6502c3f8841b159a51f4a0484311bd22aea6a3c3f91a8d51f629486d31bd2090c55d540b986a286c52989dd058947c656e93010f6a262c5bf8c351436294c4ee85a30ca647c29cac7f103521b3c3668241070947c616287f108461f9e0d486cd070b14a449f40338e1a1bb401987e7070a47c40488b2314fa517c2cd8afaa5bf20ac2a385e9039619728f8cb0d160a2b848f8906127294b5e1678a5ca3e31ed44c18bd915c24b5458b87f70fe61d8463e89e51446296c4c28c030e9a42de3a5903f9a9242da1c2c7e7161a1c3458292c3070a418457d949b0b2a2b821c2c6ed0f6a26144c18bd925aa2c5c54a86ed070a)) (q (ReplayFast.packedGroup 6 0xcc569902d229a26a42f18d5f15fa504c5608631254900ce54b8b1b0e9a1f0c376832f00662bf42f1874b122e451403584ed0aa62f043aa876b0eda1fcca3589a702ba300c69c4bc190463c3248bc5e30f86297c51389e908261fdc4d489a7135a356c60189450482352402c882b122e1f9c28d875f12b22b0452cc437086a51aa3f3cb390a8e071c32e40338aae1f9c88e9145006618dc319946b28f20ac434e869b0caf35044ba412b96361f0c048861f025613b42a985190b9e2f442e6813d06ee2b4c20d83e11836505c4ca875511ba1cec14a83b886ef268c0af89748257187c58d874d15c6024452f8a2713d21bb40958afd0bc6189c3148bd10e96195c1bb8ad31836266c4d08d5f107a504c8178fb686ef2c6c3e1914506ee35ba32bc74d1352269c6ad8c03048252ea1bbca5f144e27a43aa8761167220ac0b4806d0c3a3e945b589748257187c0198ad30cae17b42f5812b06ee26a2095c3e10836187c38f87c314be289c4f48c290fea1d8452c88d50255296646f874d109e20ac4598b39034a0ee48a883b68caf2b4c1f0861f2836266c1bbcd5f0257504c9528ac080674474197803316d6454c2e2897509e61a7415989c307ae05745e04033a6fa0aac5a98d4107ae25d42e089a2806304ac386803300621fbc1bb85fd20c218bc9088fb086ef1c340958a911606286c52980310aca00cc38f86ed161251843e18af71ebe2a9c3da89851306263c60188c917b220f473683771e8e31f43fb8761084a2ce41f890d310ca23dc2f3874f041e0c2c5b2834f19fa29621bbc70d0dda04ac7af8aa70f6a263c41e898317b226146018c35006600c4a308005159a2bdc58487c31436294c4ee87ef06ee434c21186570bce26dca5d4f5f82561c34018946101222c8c70a4c0b85524c8a5e8c69b09ea51d2095c031293604aa25dd1e901d21602095c12b006600c4376809128c22f445498b110f863d7c0028aa9159e084c3da8f47130a260c3aa8c0311922f643fb841309760fc46054f5f95f202445918e258b3629ea5e8c03300625184048812b0e1a1fbc3768e2517a227044ff8a3715322a3c2cd8a6b16461ed47a38a85130a30d43af8761058a300c3a584250e9a39b44244bd19c4a19ec2b28f5f000a1ed47a389851316260c4c6898f0ebe1d844a58c1916fe2f644a2883d17a24e54a5787f7082623244a5871f192e109459c885310ca23dc4888f9315fe2b5455793a915864064a6183350a120c7c85b875107b6014c18590f319fa03527c9c8c918061d2c3a6882b25be0fd455287dd042605ec1a74f5f9c4a2c8c83e898317b21fdc20991451ebe26fe4df8aca9c4b1c7c3d287c316aa27b45318a99176e2abc9d494c2976f2c8c7c944bb8b9e47a43ee82ab07b63942095c03300621fbc25d8b110f86187c0958af9176e2b3c9fd83e116e92ede01980310fde12ec58886ed0f6a2614601874d13062f6461a87c30c3e04ac57c89e1143e295c1bb84230e9652ea3f7c4ed0aa612442fd851889771bb425d87c30fde2a6433d907d131638945bf8bb6897700cc018861f02561bb425d8a99151e28dc4ff89c10f6a26144c5898318061d2c5bf8bd90e9a27d4a5d44bb897626a461a907c897712ec83e49f38b3628ca4dfc59b14e112ee4c58b7f012219ec01980310c3e04ac37684bb13e619ec4c58b7f295e26144a58bd1131e20f461a87f5296e1d5490a89bf000a4bb41628a9e937f187c59191af0b9e26fa90ac095012e115a8d7c5c722a6527c2c293bd25dd26fe4c58b7f048219eca57898512962f4496d8c030e96306ca5d8aca8977263c41e898b183200cc38686ed0976025404b939508ae44741978413216d12ee376898b16fe19eca57898512962f4461a83770fe2494a1bbc091006600c430f87f50eaa15dc1bb915316d63b347d28947058a25ea1bbc61f0256208c8f482ab0e721ebc1bb82d509761e6a2bbd11d065e15f41bbd4b923d104ae2f98beb21d248549f891530f1206040d680910256075c8fd857f01b6010a018c0330e1a0ddc0188a9316062b7c4df8adf0aee154c3f394028aef2c4456f86ed0f8641f47af898513062b3c4a58c0311922f643fb8413268e0cd485b83db223a1f745548fbf04260e162bb86ae80630ddc3868033070a00c456e906126013ec60028acc806341847229061012225b43eb871f0dda00c43d287cf1f62291c4e88ac7235e2a849f594c3a0fa26144a588c9068e2d9480c83ef0a123b6a8d7cebf0c5e0cbc8d789e30f1252e615594c30e7500c64b680312971530e2e083d6a97341f47af8983158e2f643fb8c97082652e455a40318cf641f44c2898b1306252c5bf8bd917a252bca5f803092db13b42a986010a3100c63fb867b0fae1c7c018896ca98313b4a5ec5530a3152e619a92b9a16e39cc95c462f9d7e1fa21c2c3770e1a00cc1c28add16124c0454886ed0ca6155c3f387c31436294c38f8f5f0f6a3d1c56689851306263c3af8761180623245ec883d1a921fdc9688413084a0cd459c885311ee221c85b83db223a1f7455385eb0e9e083c4db834f019e073a1c2c3770c5e2a643768a8b146e27fc4e087c30f6a3d1c4c289830ebe1d845ec874d070a1fda964cd711e1547de488854691d302e41b2462f91d219ec1bb870d00661bb483e89851316260c4c6894b16fe2f644a28bd1295e) (ReplayFast.packedGroup 6 0x50c434e869b299947f640091fd0b99534e32294d1a5f604042c654cd865e4a1633380d902be4a12a64c031293f20643b486351009517e07285809a37346c861541b8b0215f468692a6a78f4c8c539859514ed4c8e2cd859915b540ce8198aa4a54b0aac6a0527985f207ec134523182be021a77dc7cf1df547c6276920ea35f2b2c2ca8ac6a34f0cb45268a391e72190c323807ca327469c3f04e259c4a2be2830d06915b940f61598204976f2bfc0488bb69ffb1a7410249759c46427a48bca7118362a02018c9750122245c01849758e3625d2339c0ab01a900c63398031278d25d6386803115362c7c3398b0b163a5334984899b130a23240488975160210a42cd8a8316462ac41f88213068e0d3c3d280c51a1f343c6734975a8be4f1a4b7c49b18cd1e3611881f903ea25d2339c0310ce61e34048857d0ce600c483092cc8f1b2c742fe85f7255519ce018870d16162c745898b1f299a266c33983db0e822c643c692e1254a102ca0d85cf22a617140489231235e1614a4f87550e661cbc1ae896f040a31fe11c914e8f1b2c743c68b1f0e822c648a98b6b12de40f4745478d963e0f6c3a08b190b9e1f7447d878d223a14444d18c7f12dd1e363d286ed15621ed44c288c9068e084c38d8a9a8ce753344cd88ef11c200c458f870d16162c744f88a670dda53248f88ea715ae0f843a08eb50e961d3495285650b8e04f43398b011ae233ac425882b1156219c45b878d15623e1c18d8b8524f23ff4150478d8b8a13b42e39153012246bc3c687330b0a527c30b932312dd19ce048867323254a96386803116162c7ca66899b15ae3ad460d8b13163a2b9c2f192a51601533e1dd841902954a9638d8a9b2612260c5a49413254a2b128f8c70d006253344cd94c9163e3ad45b5915312de0acc8f854c9963e2c742e792cb1836532456b54cd8e1a00c45858b1d186a1c6c98454c9a99223eca678e8b299a25bc2798c7ea99f0574955935d055635041eb833b12dd51be2e6819128dd5336745925d12de0ac46a054c9a6fa532415588fb0ed61db46a0925d12de0574a65c33b07ad532615588fb1f4a35044b74bdf8d5e2f7c6c354c786321f2c33d821311ae53162b78954a9870bec1e954b986362242a5bc95b16e60dd2a4dc2a307a1523e46a836ea8f31db4773456f929623242b788f2a8eb006c076543b9a8650eaa38c8ab214151868508cf89c631f2c718545ba41e1faaa25c4010556253c3d783d6a81b0f74228540395960c6c55253f1949e24fa9cac177190d340e19b8d02a5df40b454f52df841a0a82964c95705d61fd295cc7c30c4e18a46b892c919d6516c3fa437786ee1732018c71b0061494e4b98248a4a3021c27c5193a3d24d742e284ed0c2e1612745c69d28ca3a2c00b517d803e1a6c9284e8b8eda47ea339c06b0be62fac8a986731d15454610d82a905b140fe60d8ace91d30ccc4744fb789da268a7d8c4ed1f2706440364f5f8042178c4bb4dd388260f62613c33d28e245f400a4975824613b439e48fb8d3613d4a3289c328911f9e036911d03220d9a226c7551d2d048e197919300d900ce1fd83130556089c16c403180621c3437680910066113409188fb122e2c543e58b0f152e374c1218ac104722b4c5838c27155a41843f348fb95a62a5c5838b0f162a1d5c33d8a5f144e27a44ac8db5158226a44d788cb1ab61d1441e874313de512c68892a9155a14a411c906115fa18a451c8b3914fe20ac1ef8986824700cc048891700622c3c2268b150eae1f2c0198a970dda048c6e987f3048626a45608d5b2896126c571920515fa165c5988a7e8fcf2bf457185972819195e48987e68247187c386803115c62c3c2268b150eae00cc5838a9712b22b049028122889b00cc0488031152e1c345838b0f12da23ec22685fd0fd218bc2c28aad031e309c036840115a511360188ae30e1a2c3c01988fb012225b454b8b07089a2b4c613902d155a26a48308ebf0c5e1f8c6af8afd13c61e24a098fa51582195c2cb8a7e8caf0cb41ca836106be0364167948e889b1c340188033012225b432b8aad12ea113419a92b9037e10d4a3584f30ed61cec9b682ab13c525d601880330e1a02444b68657155a113419a8fb12571113654b8b0704262b8c5878ac125ba113412183191742235446485750695195e75f862f0fc6278c3c482ab1f4a2d4c32b48fb812223ec48bc5fd0af923ee5838ae30c3e41840488bd115fa18a43138a9714be289c376891715a625d447d8ac092eb1f3c33d82432826256419088d511b21d844798b7f10ae156c6338905093d245e6678401055635044ba8e2f06763e947d883d702ba04c2019c0310e1a2c1c58d8ec90e1a00c40198a97160e2ab41098f5f163650e461389171f262b4a4a6c69b12993ec621b843528d613cc3b58b5b96b61cea7c9c8fb0c8e190ca35876d0562270c21a8b870e753d7e58d861f11f62ab4a1c891691f723ec2c64f0d82be0cf4a388c1107b2191c15880149d8f1a747634d6f867a51c269cc7c313360b145e0c423207d245e52f8a2713d22b0496e8d8711960b12019c03116361c340488b07161e2a5c0198b2328be29fc57e891715a64c5c30f8bd10b06038475592fa922f1fbc8a285770eaa1dac3b6895928d610dc560403380621c345838033161d04ae11c838880672b8c58d8a970256))) (q (q (ReplayFast.packedGroup 6 0x103a52ed2910b19286627693bc93d7286458749b5902234024b6c43d1ade020a497c68f28c900b6386802c91f706b40c093a48aff178c56f4577a7da0ad21bbc5110b990ad6563931b1dd22ad2018c7c9291900b601882b5125e00b401882b506ee375496982b10eee10ec4e185770e750dde01889eb006200b415a843b087a51ac58d8b071d9213cc47d8376856b15fc0188811056915fe018857f103218d40168b1b160e26d4764457f805a2c3c583803112da15fc3c48e210f122c6c5718ad30f920f8457e85e30fba266c61a8d5f10021c6c54b94131582110421f946b286613cc8d590890b8925b60168b1b160e1d044b64a19a8262b024fec3e10f92237c7f949b58ed220124b6c0310c8a00b458a896d15fa2c6c476809100621da40168ad31c42104c4da8aad16463dec53f49b591da235479d831b14fe29342c68ac101e634224b6cad31636300c60d85cf29311f4e3e994b892cf0c844794947866a251a016c031005a0ad24a3c439245e477a499c43913d524be5ae89e308022dda15ac645056924b62df9462805b00c432280310f1200b45b88e210b1a249e21d8e831fc923a62c289f906c608848f4436d8da20db444848d3a6a62c5a413c01d003e11d46ee4793a74a0064690402d805a15fc018478d887e201a2bfd38d0c8a41dc2c642b593d64e3c3228dfe805b00b4018881110320ad4a3b898518064c8425dd3271c124af43a09352856b5264016803110224c9c40c85cf056a51dc4c28c031c124c8215ac02d0062204499385cf056a51dc4c28c031c1220645db42b5806220440488819005a51dc4c28c03056a15f499093271c124ff495e874115562bec4dd8ae0856b232460193270b9e38245848ad5155e27bc38d8a9882473b1c042402d80621da415a80311022048c016840b097602443b4871b0f1a19243258e8b0466209c3f393dd0fde02143c9806d01be15fa3c9c2a50f25209e325864923d216f44fe93df0d364f723c6c4bb0fde00b404880310ed21e348a985c7277a4cac2c2478d806227ac25d91e900622044091802d08161c6c3b48fa504661e4c15285cf0dda1ed44c28c03143223a43c68dff00291e3604884f30b9a02e42c1402d8062204438d84bb024600c437687b50f1a26148f48ecd1192360c3f3864b1d16251c497892d12f60fc401647e78d3613d48ac47d997524e2a25dc71b09751e460af8c331a8112ee09180310dda1ed44c28c031192249c25d89e316b912ee0188769056a1bb401881230f2212ec3da8985180623244938091298201b48be876910321f648008a5c8fb305544b344bb80621da425d869d1b5a1ce225dc6ed0062048c3c887b5130a300c46489270ed21f9c0c381911c42173c8be87b5130a300c4748769082646a439c87af018603cc0dd9393087e4c7ca0887d909751f9e09186ed0f6a261460188c9124e1e449be87e68f23048c37687b5130a300c4648927012200c43c8881112da278ca2d479182461bb43da8985180623244938031104e1e440ab88d2805b00b44da48d380621914499482780621da49be8e9111a6520c413880691a700c43b488d300d213b47db94310e761ebc8fe948091a700c40368157126620042de90b70f5e234a499c03113d6303c413492780621da47d2878d124e2044a418805100e192c49985bd16b924ce5a18f65003200548d991f913de24ba493c031293e1e343b48fa50466102c4939483100a201c32589490032005452e49278062527c844878d08161da47d282330f260a9449386490c96392c00c93d0924f454c4f58a5d232a31ca3c6c0310ed23e941558b530e721cec2798577082610ec21c843d002a24ca2bbcb8713d512ee4c18b49130a300c3ee87a50f920dc4559412382461fbc2bb84bb00d915de018878d02460244a3b898518061fbc3b48fa50aee15f42e78927100e2014a4193850c96318a493c5cf00621da47d280910f1a249c6fa89eb0c9627f4631c5bd0d364f7c00a88e8924f173c018880114322c9c474c92712f50ad63228804824723a403380310ed2318c39c812322fa01a415a8f5f20033a2c32593bd0b8d3d7e9f7896698c7048c474806722fa532434e93c729a600c2474d4c911d24f1a4b3c6450b8d23a6018876901220ad4a60806d1f4a048ca64878d0dda1ed44c28c0312ce519439c873727820b4416784f511d229764bd8f5f124d23a647480150c96171a493cc1b124d259e018869b29a5048e15a94c900621da4197896700d2019c0ab9145024643ec21e936d05663fc427a93628f2302443b4806d09da502c9b68791100d259e15a809100621da4a60806d223a3e9415592a5200200c4a6487691f4a0aac1fd92a516a64d8215ac031056a1e36408919286cf040401f42b5a992422401887690e360ad43c687e70322064ca6a94650e721cdc52e85bd06ce0eb44f592f923511f9e84480310c3a4f2c27691ac8f1b1c6c84480310f1a259c9e58069030e064c3f38c6307594f2e84480310ed250c430e869d09da1cec8fe8e20856b1c6ca648031299a0ad274fcc1b15950ad6844917d0ed20ad40c881931d3e0e54a6a873914ba4f2c1b254d58f5e1a741189378856b42248be87692862187420787af0d3a13b4118873b06ca0ad406c808492cf0cbc9bc90890ed218742a98df912cd533638d94c921121e34197803126f2) (ReplayFast.packedGroup 6 0x3daa4b6c43d12d9048e091833d02be43ea4b6c15d1d32022432594dd12d9537e38e8b2ea9bb13d4a2441238f020ac4091869b16b713d439f46498c9237d4279877f16b5536e1e6873a9e1f0cd41c58f0f072153663f994d78eaa3b1a7e3c7c3063210847e354d5811205742e385cd0a223a44844861d07ae064461394d309f2007c15b54d389ea0acc04154cd8f921f3c58f4ef38f9e0c8477954c984564f8ca63c293051e0bcc13454c187423962a5cc43f297149ce1cc927280c7018c7034cbd90421c5c2ab8cbca97320543bb8806a96f15b41a44f099b0e0d241068f08a9331a3c775548d9036314219fc01d003e0cfa742c5571d095206675882501920d229ebc41926a93ece1f88fb2a6c301249eb521d87624872925c10f2495059e00d81668673006c19c4bbb887e2eea94bc653016936460df8d90a3a31c348e851ff873e4a5a83dc81f192218343f04bc18f862f02798c7d11e61309e0af8c2680c700e40314ec1812e41ea704cec11c11059e8ff816698c31bc46304f798f9e3de219cc33926c14fc650b93f0a19f00a48675457865e515a5ddc785177536460448d9093eb1bbc4fa42418de2090296cc06b25b14f4e2bd93d2a6230cec988525f894e497a954c68325512fee3e68bfaa387007c8e151cd8c8a47328e2c4392389342618c8d08a8bf17fca2f51a7872a469a091c78102454dc618d9370a5d71f249754d258d3234928cbc68d232d4a0631d9280a33b1a4c8ce5419876250627b2c6931ec9468604691a0a1af140c86b4d3b8d1a34ea983c7ed260d276e23689daa8ef0c6c2f187c9216a3532a31c095012e1162a2dc4230ec21fe27bcc41b1b6a3de49aa54518b1a529c2c5543395063eac55840bfa19202fa9c7d38f15f150c61a487d3118d50960869450a137426c56d51f996022a0c7e18ac5153647e47bd40c1839a346a05fc0c1239616342c584a7094642dc05f80bd1b2e513435b40bf8d1e1ec435c80bf03ee4beaa05cac328262a629f7cab928262a3a9f2c22b27ed4f8e1128cb8a7bb145c35b53d18eae40ac4d38deea797165c565536d88364db29e0c2d30f3d4efe3478bf092ef4f941bc873c927b24f44bb41db9bba20320cac1950362076a5d3c6f1174d4ef640b87b8a7270e8c3df536d87c20c6c7d940c1818220849b65353934220f48095201a7da3dea856c59714f1030606091cb17fd3e2619090a92825320e1908f7b14dd2e361cb83a1074642b49c940c181823e246418b8d15fe276450b8a4f15b62b2c580841b07c248045529403000a3ecc1d28a76a4032c041cb83a115722a3ca0988d52402171a641cb11162650849fd903f17563a9c6018a4d074644bc5008abc971b3e245c68ad515ca2c2458f93af19062abc9768fab074a2a02641c67b15aa0e5c1d08ac315321bc4a09824311b22dfc5b686d0971b3e24060935319062e349a88597074a2a0a5c6cea70bc650444d0883d1336357c2c680f3171a2a7c81790311419320e6418ae6a6a70e5c1d185c72573254c2c650ad8bc642b45629425153542b62f18c1b133626846af883d205e29bca098a6aa1374e4c5634fc791260b127d9c0cf134b26941624c839d4e2b1c4e88a47141e2b74550831b0836171c09e8c8311be230c3a5874d134e268495c902c9f13472c3df4f298a8e01e418647d98f3e0bdc3c340ed8172060c07640c18b9e472c2d18f290fb22bfc50b8a4f15962c0484c80c11d3e0f8420d94170a5a26543b088dd1f12500c1908c7915713e261db81a5127d3ca68e58adf1e524d4c5978fc69e53173c3df83a317551f662e791cb0b1a162c3df80f309361f6456b8acd1e522e3454f4f2987420e5c5448ab30de2108412194b718cd1f668e587bf0b1a03cc2e785a31e5200147c48b8d074a0e6c5588d010fb13ca68e587bf0b1642248e9805b12ea128c66590ad0a2a18740c8937900ca07e43d84b8d8b463e245c68ad715aa4c1ca0883f11336232c2cb8a71149a0e94897909b068d2e367c48005074a0e6c794867b0fb22c7c5628fc31d4e2e327c4cac726c60e949de4bab959e2c445898af927f629ec7d9903e8fb34c1c20d87d915023eac55747d9883644bca0a83e1133626544d088cb11262f6446e883d0aba430c84687f5076a0edc82187d90ec241747c48baaa77b2b945738a73154250545109052a7272b9457393ed14e60ad461b902ea71f2bdc56d8b01154a2a3c57d8ab90de2531a9c2c5150f3d4db68e587b8a6c700145635361821a4492794cacd154e2c2c56e8af71e5229e29a9c005159d464e40d9192a69308343dd5201827a48029a2c2ff04d14c9e56a8ae5163e2bfc5408aaf275e3eaa952c6931d514a460418087010a1e4a917d3e31615443e112910e96d30cc45b451fd85a60b541b251f9986e504a8efcd6106e9473e0f98040a3971c5c01651b3872e3aac19693450f62449434d92a0a35b007408851a9a77e2b1a8cad189156145f6570875715cd45665ab946aa16f17148e585cca00310547d54ff391c20eda7c5c8af20b93d9611186bc9ebf33bc5554ecd8a7613e2764cb0d157e504c54a4de784564dda6eec08b2691375621f880c8f77114422982dd03321eea5d5cbab0295360e7c58ab89a43369455a4d01954e19ec5544c63844e4fda05ec0bd1bce173428885c6986714fc8e74c0f894e4e325dbc73905a2)) (q (ReplayFast.packedGroup 6 0x187417985150f31010602080430dcd52362e285c702ba502c2388042a8cb1e4484493970dfe1b9c37187731b8e0adc0ae88371d220f52a1ace1b00d9006600c801725f55086259858aa83f1a5c34c92faa4cb2a9c18c8aba813735bc89991050032005c02192650135502e3738dc70dc54fbe29d85370dc54e3e2e6815f07964e3c3d84fed90423fb29d9c53709894e5e837805e810b382c6a0833b01093bc618c8ef0a71f1a44349808698eb0cf463a532585621a3c39c52c7852a0c128fcc2f30f2d01763e1805ca34f0c5416682d507a1464e34789c2a2fb0bdc1788738a2eb231c6c351678632339289dcdcb08a544de18c8f80a267426c0ae8d6f1d32020a84dc089011653727f8c22d06c9017e02f8fb38c8a4e342c6881520ed2eae3488dcc869b033c1a6497da2fa2b7a49ec9e51446296c42440f193ba286c5298848804324f401040ef820e0e74a848f38817f0c44129829080bf017c05f861f01de464c4be8bab01e12e3658f8eb51ac23ae2078c717272603c43df909b27662e347b9d1f915ad2e36078909b27663a9c75c89a91abe2e347b0d3ef15952e365c691b49d6b502c56a4bab985a03ba4bec0ef08ff0e5c6c940f1a8422eaa077c05f017e187c07790c901e2537c9769351000a3a9c8ba8a89156643e475c40f1a7024c9c9838fb31d72269c4d78c03107a50542f191a681df017c63880ef2649017e38b805f0f221efc078847f065e016c1d187b112fa546c25384a31c7e4b54a37943b29f21a7c30f8647002e07e47b083db272e3ad27b0c32f283e055c7054e3f865e1ec4826804302be53cc3238589002a030c1ac8e0a92fb0e8c197868f254a1a44a3786670c86191c0af80151c1644741ab94ec88ff03c438b87bf0f22017c1d3847f25aa25f4a7c938f1d6a38fc30f8d21134e300c7b0913b15b93d862f191329c7f1c5c3df87911ec216342c58129094e128c267855309f254024bec7910e2e2e9c321864712fa326c71f866699371a4c64d497d867a057c08080150186035c7058e9112fa44dc6cb8df29c17530c1eb4ba78b1a162c08084a3289a326c333447f8e2e1efc078805f074e1e447f8904d17a2187c32186470a6a199c19e815f02021ec42c780c30cf2126c062847f16262a6c5588ac51616084c5d3447f9e1a104c38f847f0f863dcc70585e326ca1fdc54590f9154114d634d84f5286a1db429a4e0b8f863c3400a841305621fdca7b8d4097a33d842c68bd106cd11fe5728b1113da2abc54c8a6315864b1c5848319048611fc70388d511923cbc5b28eda81e31c5c3df879100be0cd46f48397244e459c078951b2876129c251804328fe080c1e88e0b1d2216242e28f6109f2143426740f1866a1a4434980f0a2cf0cd48268ea501e3514433380f1266144c63cf879505ee0c526aecdef1aba3442885c6670202163a7b9c7c315722a3c8b38aa48f23206c885405f80be2b9c58087191ee5017e3c8805f0e322f845978c4118e2206ca3792d51f66187c7e5913115be2ad41e184212a0d44c696190ad1b4a4bf489847918e322f84597950b209a310440d8fb31f961f0c3c8861f0c86191c7168f0d067a057c00a841305f60f5c3fb83db134e300c3ee85e32a0e4d92716c667022238b23c8d51125f62dac74887909f973f2c57247918b1a544497d810b1e1a1e44a3282fb1a813dce5978f72a72f234c4ca8bd91a41234e3ee939711a503065888aff15022b0c0608b16a5fb0c641f884211402300c46488f3296e1f72826c33b209908d611a94c6a267434c89992fc948b29f43a08a7880bf1c6459793810e322cbca46805f185a3fc496a946f0c3e2914690c3c3268e1fda522cfb3134e300c69084212a0e165c5368a451501541e5398ae515420fc45ce546f8b161634a8884a72a3d3fc6a728c8f09124e627d9cadb13b2285c5278aff157229dc552842106323eca02fc335073637a479e86910d26541c0af810d145a030c21b805f1fe2190ca37543395ae3f0c57394331601469e8d48a7315423cec56344bf8ad60d2219cccfb154103be083839d0f7e12fc8d38107073a0ce40775521856e0f52a8fc953225b173489685c69c17382ca8ec1ff0721546e265846f1c2d4cc6321864726613cf619a84351e7954669b38c52aa2f2c344ac8a94aa1b08a435f40f182be5434086843501860f4c0c780f08183108406047b78f6e3a52a8ace7b13c5544e23586b6aa23162c2c6847112a6173202fc33d021a10d421b805f071932d60838cb4aa1f0b5ca33550d866a2934083839d1e72190ca3f9124aa170cd46f4839b1d4a1a74a838a2d02be043421b8c112a1301f41c65507807e01041c655059ac61fd27c0cf810fb9540e27985caaa0317142e681570c3953fe21087c31cce325c59c94bb105626840e583f511e153e658f933b29f153f6192882ca9f70cbc34e82b313861ce43b5801702ba0f5c7db911ca9e7057c3c894f30b9953e65888b09163e2a644ac8ac2a8cb519400a54f787b63652a7ad2d704620b5c6a054f389da4472a78c68f065e089481e54ef845a1ae2a76c4931be553ae197911d223e0d8411680e300d951ee347947b22371af404886b8a1670a7c7c84ce380be00647f290b32236338aa74d0a3056d539e80b8ac49cb30e6c72c54e58e16265a031c31900c63f1aa71c64b29c310f44044d439a86) (ReplayFast.packedGroup 6 0x121c655857b0bf647a42ff81d90f2604cc187953c807b3ecc197911d19c6425c94f952506c2089c110815f03b20eb401e803f026505861bb91e900fe3ecca9f94ed075201fc1bb85fb0bfe19147d9953f0a8605843bb955482c30cb42fd85ff1baa2034220879302c2350c07091ed24a20dfc474416182c2422a2a1c07f16463a3a1d4c07f16460ddc2fd91e90c8a3ecca9f89b5065e4474a9295272a9653b41d48775065e4474a9383a90a9a553426743a999724d2a1bbc57d27423ecc03f86450b8a15f46cb854d274e1244a9f832f26be5104919911d044253546bf40bd86260b6203fc0bd0922121c24a8645136a3ecc1bb93d300fe1dbc9d387770eea17142e690b711f6173c2ff93a5262a200c89f929102763a3c941824f072104ee024813280ff0ddc05e84910c8a55242ff807f1d1e3754406913f2a9d01fe05e95490bfe173c1bb93d30922121c24a86451f6654fc4da880d227e07641d4843f02761e4c25c84c3009249d42a193150b8247b48f3838700fd0ea66ee8cab07510dde05e8487092a19144da8927274e1ddc3ba85cd06ee05744e74927817a3ecc32292332a9217fc2bd93b32a8e249c71055498c8a02f42e28e831b2d200ea748792817b200c2be85fb0bfe552405e86451d1e554c40695558eea36a43c95553aa9215f44018e8f0bf617fc05e86450882553e7418792a4a3095c8f64e8f8c8a51ba401c57d0bf647a42ff95490c8a3ecca9f880304461adc74786912521200e3228a4d0afa173caa480bd0c8a3ecca9f89b524a21dbc3ba93150092133c3c78803101149462be85fb0bfe173caa480bd0c8a3ecca9f89b52a9e494498a907f1c4206dcaa8d5290b99553e3c981611d1e422aaa6d4d5009555263228fb32a7e552caa4815d087a4ecc2e688092a521e3c262554b86ee057c0b085ccaa93191405e8e8300314ece21e880c82c315349d940bd9f66191404680890eee15f42ff95451baa058400e80bd225a4cacaa3d46f075307641d44161aa8a15f42fd8089011a19147d9953f211613e423a86b71f6654fc3bb808d0afa17ec04486452a8a422c27c85ff02c254a47508dd50b9e26d498a907f02222f5298ad31525a555163bb843b1c41550e024828caa8312d43cc553f8e0200b2a9ec4c30f3154ee3b787010dd1086e187871b049a086c1454259887e096419b8390a62b47d43da9315130954e61cc8049017d0ea69b083a9026954de93293d89eeb28ec7ba8a368d6b0c4435a55359612406454c5533961231a45885531840e425aa97c3ab051554b621f9276aa5702ec33355298a6e11c489655278876526a5f2cbe50f69549621e815d214532e688e8cb8aa470cbc4965521962e19f4584551f894a11daa88c9ef152d25b64b6946a9433454c50c415b82b6173250cc5c51432171aa85c7ab076d541e50a86d0aa031cec1668798a9ef0bc43cc54f3872a0e2aa76c22d0d7d338e21c8ce285270c4c113829299c70da419a923321461ddc3ba815d19c54c36036830f0f3132e619d8017055a4c341e84223844632e2a74c15b225949460459250a62b23246018e09262a2c22a41c68d091e326ca4187b0a9ab0c4c3cc5483867a01029eccb0926524f62a2ec3f11709509e25284c4a66b4a9c2be4caba16e13e48968069210d1be63d886f9263a0cf4655533384aa1ba295dc1cb08a54a7e197909707f60b3c1eb5251901a06dc89685cd08e23a82655ccab0081479e845945d266649428a4c335125944de1f89136a1b307640c491e69d1f036c2c14e1987462c8c04887be98eb45249c549cf802e4cd2413c371186e499a401c443100606dc2e6882722591ffea138ace8efb1df486c464b84ae0e6c7088e18895f4e5c01084af0c9610f4a71929f139e203c98e879182ba10f4325808924620cbc2e38e8f21125482257c021272e1bfc40a8ded29061dbc8f540ef874627da04dc43b233500869cb809b095e1a5c34c8695004205740df948c804353543c89397095e1ebc04d864301de008400a84350ffd008634c8697004120ee18a87988f2353543c893970dfe12bc34a86990d2e1ebc04d883b02be52dc04687731c164aeca7486e900fa31d2a74c58901860d643df52bb97ea3a4495d54dd8d1a12aca8d858f0f7e04a402554d597624e5aa63cd5f19f55256a4a872ca987278c74854b7889648c263ac2f918e952360448083067a48c25a0cb41002d36563e18d950fe5519696b83d6895f026c9cb86ff283e12bc5a08647002d51262108ac2895f4e5c04d8647095d4fbe5348aae895f1bfca0f8b9727de010400a84af18e94fbe37f941f003a4fbaa0fc53d0a821b8a9f7d26b281548c6a7483d89adf0bdc17986e489cb19943dc44af85f20bf4372409ba72e1bfc5d793970f22026c34c86951076057c5b583770b9a422404684e5283d0dde0af837716d5026e9cb86ff195e4e5c37f84af06761e4404d8d6f172d3a3e74885c697eb01a474744afa72e1bfc5fa877127de1b8c2e684af24612fd63c8809b272e1bfc5cb81bb02ba35bc2e6833d010611c45fa541f8c3a0adc0c98d40a66714ec29b8d249b330a9c1eb437786ee36626b7c83729a92e5ea05807d172e1b9204dd3970dfe1e446b7941f195e4c7404d483b8d2e1a64346883b266625ea04dc7911ade4e5c37f809b00825234a328471289217343b981570dca)))) (q (q (q (ReplayFast.packedGroup 6 0x475c97dca9d14de414c55952f9954a2ae42108cfaa5d31f2c3e68aee9b330cec6cc52c7a76a01b2948c71910361ee2947c22d00d94a0e103834e89cb232c490811315ce459c67280cf158a1eac18d834f15ae081c0108af50b2e2c046388a9b0096084c585871121fa2c7c2ec857908f2133c35d84e524eb1a4ca2847919602166c3c852699cbe2bcc57f85d115c9494646488f321260d3c18f882507de33aa8f6c68b11e526961f889a49bd7126c6f551e78922161a325c6950e0e192a8e6c45108a60c24a45519b9c6601b28a9c7af08ed44fe326858aa25b007c10e93e3196e005c2538e16a1ef0874127828ea1cb212c6cd901aa0ef03a47f750018ab22bd27d0c60b1d7d3c6e08092689ddf2074684ce37272d20761cd881d07420e94684481d87422ac4573839b158a0c641d28a8315ea15649bf8b0121fa2c7c8dd83f119ca231c40e88909a132ac4562831915062b9c0108ad707ba33944638b491a1203cc6249432903b2f841cd8ac5074a1ee43d08ab106322b9c54180cf26fe2c0440e8b1f07e217647c04c818402320264eceb9193a5052710d0770b1530ce1f8842121a60b1487b89a097b70fc41a08bd3282a00545644a259abe0b120cec42117b61ed20cdc19d03360dc23c8d129150510a600a8428807b15f42489210802b0054a4f803c8c9328943cb463597e228ea2a1d02b291d05ae0cc816b1ddd005601e86350c92150c00a8c33100900563248791007a18d4738913f002937d673d937c99c71d1c3a4884a981f10e44044543807a18d43c8854302ba303c00a4ca38e4e0ed25eac8af121a51825c9c8f319460dba3c8c03d0c6a19243c6d3751ce11e163c288048c93206401e464588f243922a1c03d0c6a37c2277c7770f19056e13081fb0e71021e4658d86807b021c01e93970c8a2e4c40a80878c92150c043815b007a37d43bf84ee82b7056c2a1472f9e36034a2a1c72f15fa00f457186491636178c0438ad30c8a150c6198e2108261e445ea91531836041c4d08fa114fd1e4625385438e5e150c322946b0f2236a456047918a861cbca358afd007a2b8c3248b1b0bc6021c569879117aa041453f896da6a6306a3c8c72f010e2b4c190864515fa00f457186491636178c3e48c1b07c210544ca88dd076e04f4aa84649810e19243c884f3094e47323c8c64902b7021c3978afd0a861914a358da928d62b4c01e8ae315821e445ea91cd020a06ec27a8a7f1c42056c8008aac8f232b04569841528d600f457187911eb2128c53f815b25d11e46a358dff1c4119263228b570e5e150c322946b227e2e42043c72f0a86338c3248087125e25b2043c64919c61e443ba80871c411926671872f0a8644b4324896ca25b1cbc67192d28f231cbc2a18645007a1e44a354ce38e5e150c322881119c52d160ae912c89df13cc5a240878c8a4e3c64d84ef010d456634686f70dc5021e2a18645007a021c5b59089056e5164a618d40a2a730cc6ee8e208e5f303c397433986722ad2397c6450a86005401e8f59278d056e9c18eab0e5e056c97d4f619ec22be2370c3690dc144fe0dd81b72aa22f5200ccab9124e0dc200ac01500311e460ae8791003e44b25a2cb45211246aa85bc1fb04c1422e56d8aa11e7629ca7e0c24304f13ee6155873a9f6703646f34fa58d3227e2747c2cf056d338ea719158997308ac1cf835e97a30e7ca6448e9865a23a247dc257251d23a608194f28efb500455d45438c8a00f43be93972336338c3be8645007a4e5c0448785095e466c17f8543011a23a23bec645197210fc47d803d0efa2b8c57e8b1b0bc6191465c843b15a6306c4d0883d132a23741f087c9082602245608321076e404c09e8a7f1be252647458bd09be31734a94858a99731ddc40648fb807a23ec3c08e2119c6526465c8dd59b4e37062ca8af91a862bda6d3cadf15ba350e37787b4997300f4aa291af11f61e043be86451baa388420989851806237c6a187c91b4e165465c8ab89b4f1f2401e8ab519730c8465c4d4393062d243c08e210826375456183211b4d338e34a8eea99730f847dc477d8c8a1df2655c22706c931ce3da89831692369a3becdc10ef923eeaa2808d0c8a23ea4e7cf4d155126d61868fc0924f2b2c20a8ab891f74e342c684a3195523a6655858c90070124a6447938d7208a4036477d8eee00b44088df10eee20444054543803a1a5c375847121150ea634a87070ef90dfea368c8886ef275c5454161860e4b1a091c7d31305020e3849332807b00f431a881928a900f60b091e9007a1da47d2894d0c8a048c041810b0b19048e01e8fb32a7e191409181610ed247a41bb8fa5129a005497d43778a9a13cca804161807a2d1409186450ed228646399153002e4daa091c6451f6654fc01e87690112048c8f4894d061e3a2c3cc858b0b1a12d4a3941238c8a171c01e81232679057e8f4807f8b7a51e201ec07f0c8a3ecca9f83770bfe47a42fd8161092a121c2bd803d02be0cb46e691fd06fe1dbc9d387750d3e42dc97c951c86ff37544068799227e15343c9415f8c8a51bc322807f06ee17fc8f485fb02c2121c2bd803d02be4e9c3bb87750b9a42dc47d8133097247320edd1f50f69057e322807f06ee17fc8f485fb02c2121c2bd803d03b6191403f83770bfe47a42fd8161090e15ec01e8fb32a7e057c89f880c82bf) (ReplayFast.packedGroup 6 0xe9c13580bb162207e46af93ef19f6091412380f30b1a187c2698b1726764b5406083c30d0628041f683ef135e257441e8457061a22d445b88ab216620aa269c70b1fb507e65888a811586108447789a91d2632fc86183db15e62c5c7258d4081d703ac5888e37074a02ea075d4df161219ec3608ac3155e2bfc58f8421150207349c783b11ada08e4122824709a63c3458b80c12876430c1ed80eb135e320c2358091107a25ec22b833b09720c1c3d881f90519134e18c8b1f0842298c51589ed15e646ec7e58cbf140223cc7ab8b9d11ce02bc6cd80f707da0fbc43d8857109605242e984d30b6d3c368268ac3155e0c642108e4b1a820f6c5fa91e508a623bc4658d5f069233ec06280f30b064abc2c78091097201b416a828c9c97351432391329a83320c253904d1c960ac46a08e2c9adb2b0c57f938f15022c7c21093ef1abe23bc4d48e93197e430c1ed8af3162e413464184a312f6350478682b11a8a112a641c58b0b1e191c32189531fca33647054b27964e2e361d38d92964f2c445618a9904862bfc54081cd19062e343858b26971b2c4458494f9171a0cbc8268ea51ada25ec07090ab8b06145c2c04c83963e10843d292d5260e4d7c1b7832f1abe323c75288ef12f6114c1ed8c82964f2c943488693092a2c9c4bd4b8d95321bc45618243171a3ad430f88d90b162dfc4b74d6da23a4134641897a98ab2bfc3df8a810b9e2c7c56180bb00962cfc2558d6d0c3e3df42a292d518aa3af205dc6ff15860e845578baf01762ffc2c08b1f271e44b45d68b3f01e6187c7ab40bba8aa1ec405d90aaa71f2c7c5618aaf06324c1c9c754558d2e1a649508baca88342ac07083a6a25b46ec96a91e90d2a1d9c8c8404380920e7c0828101225a010aa19cae70bc62c7a01fc10502022d0401f54018b1206f4a0553cfa83e502c0de858ea71b0f6c79a537f93ee0e5c48b5365865a0cc466c926b271948064d48d5f1ab60dd45e286d4a1971a348658f10a3df1eac1a451b58a2e0d949bc857b0c29075e3368675031a075a603cc070f6913060c9869b098145060c9869b0d7a130628b846d098201b27bdca4b002a299a6a7c7c7158a005455b415b97621bfc0ad8d4f17fe2c026a7cd3102b627dc02d896d0082353c6fd8b0b039a3dec4a18c0318361d0456b8fbb16313dee32e8eb38a8a35b26a7c9f70746056c6fd8a8282b7056c698c61f167d320e197801b01c234c42c1858100ca145c469c0670c31056e0ad89f707420e5c3eb87ed11a6313c3e1805b07462ec437f8d6d167e12ac5d690ab0a9a1e3c37481bd228201f432895231ef626546418bd91d65056e4fb83a1072e1f0c4b68bb100821bfc57b8ab902b62cfc4ca861f1a9d3eee34a88369a6353d46984f7b92da010437f8e091efa1a543b38e5d1f75320e3f68fc30f862684601883d19063dec5008a6e9ef71fb47e18f7aa083188c8a64fcb963e188c5794f07a3de3f9262acc55192d25b637f8c7912d93b4e7698b1e92db1bfc5f0896c9b7f2f6465f49fd8d2e27f24b6c5cf12da1bfc4c0909f0b02038495f866693fb11ac866496d9762245c2e7801516ba49a248bcf0711a71bfc9c993cf11a646ec7e5937f176249a402086ff2726245c5378a7314f229d43118cbf0ab2269c3a088e71b7e29f248bc0410dfe165c56e874115c212ac7be48d3a79e1bfc5d880412726260425788d31f7625b44cd89171c124fc24b6cfcb13fa25b48da4fbb8dfe3df434a8eab1b7a010a4b6cfbb158a25b45414fbb9abe3a9c7e183e11836410481c8cdb132a0c8481889fb14662f6446e914d034e30a47dd49fd94e62b9c81c8ac691a71bfc2578fc3279e2ec4020939327fa5334a00936524020c8447683e11806234c34a876713f950069e786ff27263f2a9f8c59715c948062f1920114e54f3e37f8bb100824e4c4ec8a17149e2c045478a7715722b6c57b8b5515fe10849e785a3095e2b2c19083e127e217aca0088e111de26a41db91551d7230a40d291cca8032ae456583211abe412c00c53f195720c840ad914d282e266c2968d5f21be39a49f853cf8dfe2ec455c842115fe2d540208af724d2056c4ca8bd90fea1d54a6e8fd282b73a7c3a08afb0d2a1d9c882815b0dc936fe2d986950ece36fa9dac18728c94ece1eb83d1036e04c27e1cfc328324f3a9d2caeb15e61d04577410b88422ada020c041044a3e32020c68d0dfe010408595131e21042e0858040a7435064774504195722b145618a6f20722aca020c6ff008227da085c68d0dfe1adc3b98bf108d61b9c63c82608083427c3468f8d195e08941ad8041021612aca05410b821641042c653918c7619b29afd307209a4b5298ac53d1a8a54227d4c3191f513c5e8518f1707a53d5e64b8421298e26a25fec7c3225e3d5c30f858d01e64d7ca0a85cf0b0241240628bfd26ea31d655c8623156d2ff698a8bfd18e94d7e4cd935f13413d5e3e18f57018a16042e78c9ca71f2c7c57f8a8115862abc56a937520a54e360de858aa7072ac45628db7163d3d5e8979307270623bc9ba88cb153a3d5c5595383a60e3ae44d488cb18ea4ebc9c84c75a25e31d29bac8eb17b223bc6af8eb91a6a475a9b5ce0b296d4d7e6af883d26293ea61ee8fa919e54d4e907934ba7320f4a97dd2fb15714c568979314a67b382c22553339b6a4f3c3fa5315a5f2)) (q (ReplayFast.packedGroup 6 0x367a920c705175a12ec080c101248131b66368346a5f70b141f88e7c98b31c14255947318b12e5e0df8b96a54f11e480c4f45a9ba12ea71bd1e90afa160495384910c2d342607390c097c32be47a28b00908f17cc3188b2f17c24122372d4ed0dd10a062108ab084ff09fc14087730ee24bea140d56f04ff008471b87071a120a0497d86e50dc6094413f84a52a82199c4238582850312a43748281264f153426652fbab2a53a400b4d0984aa48f2010c021074a342225dd56f18b100869cb8021167e48f432394ec8043005401093972b3231c47e1912f0e0e432411c8baf27024c9c25d899b1342357c41e836f25f553a6323801d011653a2accd119272d0cce3d7833106653bbe00a8eeeab2f0e6c71b55958d2e1a64333559389623a82ac8c18f05ae0d742044c5b98b6005486492d4ab1f2aac3e58ab098b74324abf47859012316c3c2843d002d55fe75d957f162d203e4079208ab1b0f5c70582b6a41348243f052e9a5d22c643e88af4ab171da4ac4c63b1009561e18c8c32ab0b239c8b0558387e22a828c1c64d230556065149410aaff1f44579477f8efe1e0400b5545aa8a2b9a716c01f003a31bc251839b0b16163c0de8e2caafb188c718526b84a22ef2788c68d095655bc78850cd8c4216ca199c32d066649ac866520d89ba4832abdc005151155e620a9554aa3b547456c51a9a3522b9a23ac2d105aa11d2abbc08b01121e1a85cd0b9244a13bc9f7557588362b22061c0c30ccd55ce40381bf100955c656b831b156148869108ad10faa2bba800d00115cd4d36215934c995332a43f051f9860247e2ab7c70509562cfc2a093c69c371c3470d556d8f8e300c47387dd0b6a0f6c09e83d4aad72a543a08a90aad31d5402e4ec585ee005a100c3bd040216e26efcec51d62377c00b502581c64092888d1110b69559e88885b2aacb12340364f2581c63c9260ac60d18293c961ca836091cb46d43f4463f92d61d4a06ec0dd0ccd170e31f85c28c831a3c79245c38c82005a100c8c111c902160428e0b0402170aab1c8532ac322d4643548393b614ec39c433d96161a3c8268c8f0d6e0cf42478666a39f520c35b46db803e006c8e786db0d711dae3b5876d002d557e879834b00460d3c18f83ef2175494610986f10cf6252c46486af21e60d2c284847d0f4a1eac928555d89462cc2aadc1b1035e0e42996c08b265911ee414847b1055556638d948eaaaf0cbc1eb5555864242a477451c98e7214ec39e4e3f865e38fc5b791c89c7f0cbc1588e0b07a210d418189532aaa0d941b0808d065e41343d8858f04621a6c71f806b09ee3b9aaaac32f1c1602e4752904d0ccd4726197955506be0d8496b83d107ae06dc8e48016aaab0cbc1cb955525ae0acc1b287b10d36199c95080b907a6555c2238016aaaf022caa9844aaaab0f441eb953f036e254c00b95538c9a16328e4c0b90306058c32191b323913bc67788c96aa9f20144038df92a9b06fc00b515f87e2457aaa5cd0d07a5552688e83592155551e28b85828cc710d433155458ba22bd240ec71d103a31baa9fc3d707a206dc225553d874a38daa97cf6d15d1534e21e843b002d532e2ff939681bf037c33352b796262b1454d941315ad1aee24786ba984f0acca654b6b8d1e24bc8c991910e6e1ce400b92b729a62dac6678191184d10b63b0842d0fe93d568d1873a8d0b1a147aa5491892a5242a94c4a52a4f121c26253c5a78a2c6aa92c6970962162c31c93c78b1e50042c55245a38249129dcc1af0cdd4d9635c86b7045a125c0364e1781d218242c04dbd8d1a34f46de9364816f12ac2c7858b037a02dc92087012a2509f69e393b8816f12ac2c5858f037a007405b95230e0253b4a898e170dd2012c140827d2535548e34686fb2a27507ca055365a6ca544aa8ec62315b5544e198926b0b1d542677687f29fcf1d9c7f3415182a2172aa80c5d915cd53e66578016a9eb15543ca497f92fe0a32a79c2570e0641d2a76c7730ee2005aa71cead0b25531e2548ec2a0eb1a5483a54c38e060982a5bcb1b1b2a2c72a4fc64d0c9e12ac0418016a91f550ca97548b872a3ce24e9d39117ee18ec304810f13a551ce3aa86e704725412a37c76f1fa551b640c863b101534b640c863b0b1634b4405546b97b22d245308d35206135b60248d6ca8cb383c3f5546183e60982802c51703261862021c4a300852e0646b8b811fc9352e106800700460d1c0bc9004994f23144ca41b3809229340838d4b0366329aa2cc1bf1eb151560828baca883193c3268016a87700dc01c8c25140d0bbe3f982ef0fed3ade00b863f1d6d469634791a49953145c65453ef8882005a1f1c3e3151911d639d87390f3611d42a784f6a71f37749afc8070a822022996c08d08954abe04684f6a4371a443d8481b87fe206c3f15213865e0ffc9098e2aa167188c816478d8c761e327f2c2431ad53e8663e875f0a521b4a367c7a9063a0c7c4168d7710ae1d843674f0d902630547d087e292f31f444bc4e4b8a0a16e26b6c5570e3613326a0c7f51e5643d2641c31b2435315630f8a60964f01ac898497b9122265467343c38ab222420fcc42106322692075c717214d03062ab84c6802f005c99640bba77602ec59386ff13ee3154a208580817730b40758aff150207345618b1f0842298c4f68aaf271e0c641d8870b0f7e) (ReplayFast.packedGroup 6 0x10943fb49f787e23cd225dc68d097525b67938c6c82bf25b40af89cd1486282c37f90c915aa2f6c02092f1153e2ffc4fb8ad714e25584697958715112f6e8648ad502be2f6c0ad8a9e97b7057c5ed8a712ac22b348648e2915aa25b46cf93d297b7057c5d889f7959627dc2cb8ac693ef057c7a895b9153e25b40af89f70e0e3dac56a8e2917b64ef4acb8ad71566327469a8bcc97b756e47b58ad5281e27dc54f95bd14e225b45658bdb134220f47498c711bfa3f0a7b5d29113ef56f4adc815f1ed60e9c4fb4f6bab7e56e49a18a9f02be2fa48648ad5281e0d3c0628583090e4bd434a8f6aab7f268486495b9153e25b40af8ad521a637ec56b55bd82be3dbc0af953d151256e454f896d1566432456a8e291b3e44dc80a8accab77071422b55b982be43240ad8ad4a7a754f4544496d82be2ec44b653cb9d5603824b6d3d315662b2c8648ad50baa2b2400a8ad727962b1c0af896d153e173c4e68a431416160406281f8a7a72b2c8648ad50baa2b240af896d0dfe4f2c56385cf0b0215f47b790492662097c83a93d2a7fb11b42be53cb8aca4f2c32990c927f9522e34a93f38e0a12ea325c1630c954f2e0af8acb0e0a43f456a85d91592211e25593f282bf057c3888847272e2b2456390c929162b542ec93cb202e37f456b939319394f2e9e5884782be211c978c70b175d211e565884725e2057c80b84950e2229c402584cf039a15148648dfd29ca38a456b94a3164a1a4c7f094510b9e504630f8c56908f057c3858bff25e22a245599411153e3f0c56b90c91c52057c3858acf04863a5424a805b29ca132c568849b108e30eaa08d0c915aa2b3c9788a891566090c56b8ab3139a290c5058fc314494bc60af871325e24a4456a8bff17fa2b5a986d015226d4bc672c815e99432fc46f393e3169f1a4407047ef8c7638845fb415f9bfa4324567815f15921fbc8378b4f18e22a225a7cad515962b5c3118acd0de21d3423f826b15aa2b2c2ea8acd1c52290c5058a9f2686503ca088c6d133626543a587ab063e0c744659109118a2d3c1a747ef959a432456a8ad719422b3c5fe8a890de21fba5fed0c929be30b438c8baf17f91fbe5678acd15ae432471492f11565057e6508acd219238a456b8acf02be2acc3f78a890de24bc61218fc3108e319c24d858b0b1e187c07991df1d71211e4ad8b7f16e626ac1ba8d351d711fbe8648ad515ae537c6168719108e2ff20afcacd21922b549788ca102be1a6c27a93cd23d21cdca3c876b266236a20afcca1209e492c086858d0c8e4cc43b587ef02be1c5c2be8581096a037c9864ca199424f2e5388ac720de4f2a650d3971bfa2b5c7768ac7159215645678acd0cf655846508acb0c463bc454f95a38e2e4e4a650cacf0cf627345218a0b2192208456a8ca11f8e2a7aab0cf21156515be106856f21254cbe38d8df6a4431c343ca4db9836236e2305ce290c163e7699792209c532b54a6680151451182e3058ad7102611d2305c81f1f3a3bb223ac0150ed21f84306860b08ea1f8a1bfc68f06fe38a43f454b18a5a0b8c429548d947229341298eaca917522c8378acaa917188c6fe8ad6a89b18f40828c3ca7ab35243a38ceb1782438c3fa53a182ee5582424c74b13ea2122997c015265d3ade1cc81b28f470c7c064834a8adf1e8c3d387ab0add3ac675b8eb126ff170c404433f9fc64dd419f939b01e6187c318863d0b12544c77686ed0fda3f0c3fb89a9186a1ed45568f5715810cfe7f193750f62181c2be833f091648429bac6970d324a829a6d34d00d9408e8118030a69b088c06d4b4f804e2d3a952c36926e932767538c9c904f0c6441350d19dc64342925cee327a944b63e5934c8f231e4458e511986d24e824fec01f13f9245e88c8916885b1f3c2164b818de62e0265ad12d29990cde19b8cb4a38b0564a464f258662568a70ec32d1e49354630394b096d344649bf4b2d802a4712331c3350cc528b6196948a8ccf1de46a84163965a3b8a070c0e10ccd054e0a9866682b30564333410d821a199a06bc0d70ccd036e06d866681b3036433340b98172199a051c0a30ccd007600e81628037006c0b1411180360442327c32d16d2193c326807d071628b4a268dcc96d32da470e832d24960e2a70ec44100f92da67d98b690b1a043470e8666a46b29cc53a8f3515013ece196948b020e28e4220843f246a48e470992a504c63ecc33355b795be56d62cc8a7aab67070c3374b3380922ccaad8d399191d56be3898fdaa893512458f55ad85022a72ad5d44129c3538400b55a983861162ad3caff039a2a0275bceb108823adaad2c4152439568e1128204ab432b9456c8ac714e6487456d52ada55a2b7aacfd43316013dae7b5904f0ccd340e5168d030ccd05560aa8666ab3b4f8c06e8360a99b53347538ad4a7b7087c9ed4ff18af63fc48f452838fd21afc1ed9282a84f1224a13479d802e1dec3ce521383222e942fe80e1059e484aacdc7af071a07fc892537381ce4dcaaccc94f23d1565618c867b0de23d6aab7c2430de2400aaa0d56d134d53a645c8c869f9f19ec12187dd133626846ad883d0e9a35a4633845308a214ac0e58fce944b28945d05473863251ca85ed0bd069d2d3e2da85b302da117c5a74763934e1fda03bc07500ee1d8aa39c21325f545d618c8213112245d26cfc3f10632))) (q (q (ReplayFast.packedGroup 6 0x1494a558c3a81cb575c63291130cd21bbc58287491436294c3e1823513062f64a438985180638c4a5d8ecb0aae187c3eb83f51a921f7493685cf0bbe19bc9d28beb01ca52d2334c26b22261f0c11a898317b2521c4c7883d13162dfc5c992c32bae52bc1a88cc3084a19a4ab08a4500a601341fa81c92ac5330e88987c3046a260c5ec9487131e20f463295d7242a45a474d882b2ac222dc6e595de8cd319a41358cc30d6208d44c18bd913162dfc3e18b932586444c1a894872bae3b5c2128e7f2ac23b2c678c3f50bd2301a661c23513062f644c58b7f0f862e4c961911306a252bca43898f107a26146018c3518ca575c1f88ce728c60b14212956110a6014c9d04669846a260c5ec8c3522261f5c1cc839f25123b5c3588ca528a508d65c981db0e36330c9368599148a444c5c992c318ca1f5c3da86ef1436294c11a8399073e4a243588fc70ad607e211accc324da165476585570b32291402484cf1d0a128c24c806b00d22e4c3f6900d196e1ac48728137027233c43348a4d04694396661926d0b3229143e18b9325861f5c08392fd251132de25184a70092010c09b813901b2074c10e8cb7002d39fe02490f70aae3a14267846b01b203fc09b4cc38f6a2e4c88986ef259e294c58286f323ea1bb43f687b30fae39fc4118e151d6e1d243f6911317263194aeb87d725123b5c65288f1135e20ac41e88b721ca3a2418390f508ae330c35850e585b60c448fc830d1ba243d41cf86b0a01b1e543cf84cd2aee14fc7624e7fa2261bbc58286f3172647d437687ed0fae155c73f900d25123b5c65289af107a4394abb863d0f320c1c1898457238256ca872c6ed0aae549c84f90e525e7462c00b50e598ca444c3778a532bae2c143a48b93259e3b5c478882b116e1f5c9448ca5135e20f437991f50dda1fb416d8311061a1e642288edd05fa0f6c9d992f2a01b155c6d4918b002e0c4492383030f3139fe2ab80e5148a549c3298b050e922e4c9678a53143615948898c652bae1ac499490e51b52462c00b831104a61e6418182fd1cfe4ec419a8391021a0f441ec8d0d030a403400d55278946549a73fc2c51a3623c4465811d10960d241a78899063a08626d4c63d1b5103962ab8653160a159402484cf090e1244ae6932921ca0e6473f80e501b601b412783131ba1439699486b1160a1d245c992cf14a6286c88992c318ca575c3eb92891dae57047e3805d11e209148724e7f9d0a155c3f69113172639fc0e181d51a3601b476b94d52a7214fc3c355cd81ce0e7c149923a85db1b4417686cca277109489d50af872a42ba807c7d725123b5c80787dca287450c3ee4ded902a37b48c195aaab93537cab5545581b604da83fc4a3090e41fa99fc02d0f294c763a48e312186423c62952f597264b0c88994af18ca575cab092f525522c128b3d1c121d139ae2ef8e6aa2272e4c99f4c9f8b9e301a609c3191826459a5c9c7d72b7a4a2464f876f25961d545c992d318b610843fa91130d620fc487c8b9d2ad654f452251138fae2e4c0ad92d2993f1f5c5c992d318b656f49448c9f259651544108ecb263a4e942ea8cbf134e300c6739112a63b1f5c5c992d30dfe56f498e87bf04fe056c1d35593a5fe030a98ec7d717264b4ca2a88211d96327c96595bd1dae4a2437f8c5b2a7a1efcab583a30d62001487c815f197e1fdc9d2861f2b26162c98e92ff2aa1553e6df8994a8ab1f5c5c98c4f25a5444e0ad86b0993f1f5c5c992d30dfe005440a93a50f2a444c765878502be57243588c9f28aa29123c2c8150f0a14ccaa754558fae56f4ad29288a2271f5cae68b938fae56f494494551d96444c965876f2bc64bcc20a94551d961f5c88992cb0ede578c97983e12b7a4a241908015274a55fcaee88ef11da357c61a8c0311be1ed470483b70dda16a45c955dd9d96578c97995dd0dda1ed44c18b4921df43bc66b55e3903257866fc85c31009577640c87970f2a0c1c2a78edd2a9e4bca478c3f51d2e01744d7817711e1444ea2a8ecb2bba26a461a87b50dda444c31c8b3ea227155c2558b3f0c7a53b48898016abbf0c3422b55ddab7a1f5c94487c32bb334c464b54558b365764522945529d9576e73686b0abb3166c7408a44abaf1d2c3a38b04870f349408683870d2e1baaaeac6390c7a005aa71cd252b260434a7155d3821a163aae8c70304ae1ba2a71c6e904be538aae7d4ed00fa1ba2ae6cbb125a5572e665866cab7b1c042558d23175a043cade4e898f2e3a243c355c98e2e2ffcae483410ca60012ae4c7d707621c64ae592cb2b924e940109223a4462ff2ae5c7d7002a4e94ae4c5d507ce0c6c1d88f9d1f02572493680cf29be2912ae4c7d71bfa31c45fe92caab8f47d460355c5989e20540024e798f663c84a6f956b0fae4b4c58192891cf2090c1d186b12b82570e6fe92caab831f5c9448a5313ba286c76b8a249cf31f5c9698e79259620543de4e798fae4b4c73c930aab7f00140af55bda9da564c08655b98966043c5a0810ca3db0c8c8f641018b1e162c08281012a2500fe25884b3007d55869e98b050e9a24f29e9c7490e8203c297ac7410e9a296c4248b0c9ed7170c40541b59ed606d400d4f6ba7fe06d400e4c458626311263ec0ab1e850d4663e875f06a1384670883889e4f0c642194e6186320fe47308c069a6b10841624bdb8c5a) (ReplayFast.packedGroup 6 0x305c81942818b322ab211fca85171a2ab404d8aa90de62a741218a6d1476271450187b51316260c4c78b7f17b22d2441e9413153e08fc5518015156256b442a87c31f42521c8c4916922aa0dd43aa8c9701ee187c48c8b6b154d08fe3e3898317b22ab411f861f199e325c558423f955a262c5bf8983169208fc07986f304860a041b787a91ca61b42140c413050220343aa8e530da508fe379824306ea0dcc20982810f52333c71d8d6881372e345568a9d150a28ec4e28a0318ca310419f8aaf0f8e31144c28983131e300c4738bd9107a026c55895ad2406486464b8bdb185245a48aa861f187a03cc1b883750f560c9411f884d167221f441588290292177426a85b881372a745428b8d155a310419f8aaf188a263c41e809b153e43bc9c5409b94da2e345568ccf0136463400b876f16e1333e31d8ee09987170ca70433f971a2ab419f919f20650cfe5c68aad14da2ac42cd8aa5155a16645508b3f067e2eb265ed205225d31065368b8d155a2dcc4c78c41150931965518b8d155a29b42cd884715492e4e8ef8cbe90ab1fb4ad68a9d17262aa442a87f5135230d4622ca6d18831664550907d1ea22a9a42aca9d0fda56b45c98aa90f861f343e7958f155e2a8c54f869510aa260c5ec8b491bb21fe4079861f0b26333c2589191055610049cc93b290ab29b483e8599154e21545504b938de637143d28b4c968f236c04e9368960b0cdca464a45aa4a1a549cd49b38bbe212a40bc303270d1e2e9de8817136618ec3bb87750f16005c33a81b11ce126ce40b95889283153c0eb47db81d62c223e0d16d1ed51ac653a80cf15b119de8118d4c84eb1a5c08640eb8fae039496980eb148a19dc3eb80e525a609d49658b9301d6291473c874114b6288c63284210f821ac4a3995c88f831f5c07292d301d6568c52246778e2e3dfc94442758fae03946fe92d281d71f5c07292d32b861f5c07292d318b6444c07592891dae09d44108ecb039a1f043588c2d2ad6090c3ed894105960fd433b90c31352357c6ad8375178a30ea33bcc652bae19dc415891322262e4c5118b052a2e1d843af94ff127a151c4d686291f89250688987d701ca4b4c62d8c652bae346c5118a5b160a1bc47e747db8fb6195468584528f831f5c07292d304ea208476580eb25123b5c62d8b9307e20c645ce900f0caa3482075c7ed0fae039496987171726250493685971d9620842ab8cbd0f821e5491387870a7e03aa4a0c7d701ca4b4c38b8c790d620fc488987ed0226316c5c992c32bae09d463888212ad63b2c00281cd02be26cc9d285d50c46339c6ca8941132a1d5c3b0875f1d7a2f645118a5b0a8e19a45a349b3866a1c5c63c8c5b1c6e26cc998843505460f648a490469367019c1f8871718f2162c2c68e8328a2412424d810f013a173c00b858319ce0c3c25a899b13421e646ad883d0eaa1164366826f0da9250688987d701ca4b4c38b8c5b1726575c4a1894118062f641778d210cd2349cab08c792bb509d63eb80e518824b4a072c2750fae0394965859b1d961e3640c87ee84eb09d45224677abae01bc03880732ac109d63eb80e5259609d493685951d96206431d878d2306330c00b42758fae2e4c4d981db131e20f44c28c0301ca4b2c00a957f188a3b2c2ab881904ea1ac41f88ce70b9e19b433b85c303861ddc704d25708b109d63eb80e52596311476588190aae09d42e7939084eb039c3eb80e52596311476588190aae2e4c4d981db13162dfc60c8985180647d4ab580152afe444c9618c071c120f6c1978365215e081c9448d6904861d5492b8274988b1f5c5c989b303b6261460180e5259600549d2957f0ca6175467395c71c121ac41ed832f1a1244a45918e0b0a2e061c30c49b393661f5c07292cb002a4e94abf911317264b0c63295d70e36311476585d50b361654522926d20fe3424732839f0d6239fca9c92889cff339c4cd83f1063244dc603889318da02ac37782c901aa294c7804e65862202240248dd1049a0d9c8c34d09a8823a0c52e4c458e361f5c07292cb0aae20646fb8c450f2a170c3ba9167002e49b4661c7d701ca4b2c40c85570b3219d40e98a4493671f5c07292cb002a4e94abf8b9307ea177c3ee899b134230d441e81db0e3626cc2ab88191bee311c2e183072b5219d24d9c7d701ca4b2c00a957f07ea4e942ef87dd133630d488989b30dde2e4c0ed871b04d6268441e88cb02d2014c7658e150b2a072c024926d190e41fc45b889717d61ac466183992512354c89b8219018a077c1b381269987012486081b3018a54da5f5c39f1a1126ce3eb80e525960054abf83f5274a08d62ef8c0681cb1ecc8898b9325861f5c3e18235130a262c4c18c0316fe2f6407286ed005a1c6c1a893a52ad62f6c4d992f481cb2fac7658557046a263c41e898317b2262c5bf87c322262e4c96180e52ad647d4661835125ea10946e58e9708ae1d5485f4cc3972603948fa87d717d63b2c2ab8235131e20f44c58b7f130a300c3e1911325860fd43ee85cf0bbe05dc9d28459060e1e643aa8f470d9a187c24d85c5274e13125f5d1130f8608d44c18bd9290e261460195d71a4e19a4a5995608cd3109473240e5a2261f0c11a898317b2521c4c58b7f130a25745c992c318ca575c33486ef160a294c9678749218638c46da842501ca33acab0908f1156)) (q (ReplayFast.packedGroup 6 0x160a5dcc01518de0112497c01518e2011237ec227065a0d8c1a6cea501c1024600a834d0122396402240919be6024400a8b1d0dfa2c0449791e913c708a45ee492f802a3c7a048c091002a2c7458f834d13c63a9c9609193125e497421b9133229210a24f1c0151be64b3400a8091163e37cc2e78b1d15362c046fa898518061f741ed86fd069a47a45dc89e326a20cb465a49e38dfa47a400a8091163e0d342e78335196a278c5584df58f6a16543798ae71ea22c4a6f9c5f3069a005482c934e98930f8460349e3a2262c7237ec6f7189102461a680150bee0244624868d1a7e1bf46f49350812302444f18f650bee00547bb91c3045a08a416782d70f5e1a449a8896da5fe0f5a1a6c015158a0d345898c4912da2c7c2fb85fd13c602447b28f7723864e5c11682290f5e1a4458e8ab115360c645a6935108264bfc8514c49802a00b4811804492db0d3400a896d008a4e5c8f48229092a37ca4b6c01512da1a4c3488b1d18922c042ca859b15ce2a0c24a9054989300542f98ae70b322a0c1b38c48996b08b47f886be92db00541a68cb5163a25b455894ef26fa47a49554cb5802a011473d939692db00541a683f11b762b9c9cb8b1d0b2a2c0400a834d16262b146fa86b91536081c3798210869b005456285cf0d1a0d3458e884716021bdc8e18b1f235a2ac42ca831907e22b9c65a896ca387024435b434d802a011434687132a2a2c7c02085cf1cf60d328d6c015163a46b4580868d0dee53bc8f48f1ea35b1a349be822d2235469e2cc8ae6a31b4e641eb4e7b9cf647a2811c71300593dde04886be869b0054573911b040e2ac49cb84af02be55c41f390231336232c1a6953d1505024600a85f70bfa2c0457380910d1a017c7bb40918122278c11180150bee446ca8a94ef05ae0b3c0228a9b15622c749a88de9158a0c648c683d707aa104c9cc8b4d08d6470c589518d89124bfa8c3c7ab0b69044659f8bad037a0442263cb230afa160c518804b01c201b425184c6a26b0d9c061511387e2301a87bc6fb0059027e202809ea1cb127c29185290b654306340832711212cae3d78317165541de8dd8ed30fba2c7a0a8c193031e054427a80c2a0ab036c2c15023a0462b5a800c01f0d3a40327b9c74726393c5616b818f00d93c0697f85cb23e22de2770c2410ec2108c89a4bdfa37612bca66411786ea045c2bc49518aa2124c26744b9897204ca467c68f1912264c35b94830e7913963478c8912ee1adc4ed8493091202341bc900c808b011438884e51562233c24a8e9520ee016c2678df30aa64a3a467c04509ca2ac4388939320de4e02272d0c9163e011483783f1119e567c7d08ce71336139454194e706323c04800833f272d233e8648b1f16021c4424a899718b6233c7708ac4919f3a5424a90c9163e0fc43889017244e2a0c2c184cf018a151478a8df30d26081c7f09451069e173c30f88cf128a3af2022d06f15362c2c7b98ab120aa2c4c86090c90e2e2c7c0228f7f00964b2c9a887171efe2ac48648b1f07e21bc410988cd08f24064884895113362fa41a387a50fba173c6678ed2919b0cd42c184cf1a1a153478b8663086e005a022c3f116162c4c33d8a9b0de2084c5628d5317be233423c8c1916fe55bc6d080450936132a860d05520de2c2c54d8f731562439486050ef873a32c2872cb01272e55145738b130de2299c4f88a2f0fae3e8485ec21307e2339c636899b0e9a0c7c18e88cb217a442282ad0c925961c147be84a50d2a41bc7b9939b26a13dce7b990c902b62c7a7b9cb1320de11fcad190551ee643068648b1ea0ab4154ad1881b163e364c075906baa9238fa82ad06f2b464e02823d1a70f31131e28a84c69f433e8475350239a9a2ac276fcedf1589407e06d85809117222c0e7500f865e1a74aa480e106c9403639c873d0a7613da7e3c3d1086e3f1621a80169e034bc43888bff1e024e4c5584f018e222ffc58090c907e23c04a728641092a081ca19900b18da057c7d0c4af23753c061f88b0121921c4462d8b191dc250cc4e58c6d1336081c80f88929dc33fac9864edf8632224276bc0d901853b2e07083609cff1ebc34c869701c23e9273cd49f167d39c609e80c29c7741548594dd98d2e1a640704dc5884a07149334ccf866a3a946674c01930253ec2098c0126dd350650f8a5713c22af49a39472999f37a4827936f25fe198c2e58edf002e46645c34cb1866a041c79c91252b360acca3f8cb124b614e439f4a198b16163c31e91ac87531c1c34a83a90ece32bc9988a19002d32f63b3873898cb11f43574c4581ba030a620c6ef1fce2c4a5bccb791c16171c2e58539002d2de60ae8b78983f0234126931087ef0fdc164909c86130c24211875d1a81305e5ed885321c641aa5b5cd0d1e2d2d3e5948fee91cb1ba41168c1f0b060d84247909e8dd323941b14383975a12ac26683830f1e1ba24c0d14529f613b42fd85cb0fce4bfa26ac981080b2e9420284d4930326042be4b298d262d3a4c0c4970c5d13565d2822d09aa0d94472c7af1652427a26acba5045a15ec26a4855865e31dc5d285fd045a23941b284d58d7a3d945a7433f89562cfc34686fb279d0a065d681052a46162a11fc9812731026e54e8a8514da2e34556809b155208fc55782812b5a166c5a68cbd15490a0611f8aaf171a2ab453682811542) (q (ReplayFast.packedGroup 6 0x1f442ac88f306d6115a5e5c68d1b7a1bec07194ef28692ee65dc86ed0dea35545294bb986ca2e1e1ed8c4328c526ce0ad8a6291371f1c7bd481d8f6a2f3c7de474f8b2a291a272cc8909ca51ec8dc46a7847241d2324c7390f2e192417883148bdf0b443064521947228ca231c4870b05102e273873a87ef2c7c99d9532867b2a0c02291a71639082698c8b0083cb1a3ca7741af8062418a0d1c0e10b0104867ca823d18ce14ac24f40cb85560f5a063c68f21ee2c92059c0b30bbe177442740b38fba0fd43a5884e80ff01b48e08c38808b01fc883804480ff01fc40e804480ff011438c8b2f024202cc55880c700fe506a063c045150631c4562831921922c7c1f88b01039a02cc58c92d504d627c45338ed3034641dc8a18c6d0196268420e883d08b20b1c18694a5116d02ce02290c9163e1c64580826b13e228bc0598af523763b4c0d78a830242068c0e68ab1018e31c41f88ce722862b144ca89a11f86107418c883d18da1164163830d067a22d445c820d218a366c76f41afa9be01120d1d0c91da646ec0228b1f02422ac4638913715890486616804481670114580807f0b0203140598ad7279a13b427a8121150607340d781a3156106be0228c711f522b120d1c3a1177104868648e1928be036c205806d06264542059c0450166537c54140b380fe333c2c080450226031403f90c9163e2c04616904d156234349b783f10b964e0c27a88c9273623b48a38b8680630d0409083f70062001432988c907ce0c6c1a4874f1536082479b8a05145e00a40f78c030f921f74285817b1062402449b81af034617bc3449480806309ac29081e50a4209ac09083f70e9e00a40f788df18061f241f3831b07622c045e987dd0592142c418846310fa23cc01880b3000e078ca6745219192300c3e483e70a421f721fbc6a718061f241f387dd11924a5c05a89b307ed1a9e60187c907ce1f74464826b0a42300c3e483e70fba142c3a7802903de0c6c23188f3083600c660187c907ce1f743a788df00624bac0f185a90165068e3a7802918061f241f387dd0a160b240f78ceb02420c6c1a081af11e6001477f889a81671d3c60182c90f920f9c3ee850b03de00a442788b310962264418887d11be0c6c10c8741054202cc0a5807503461a9a5e3c59914ed0fde29081e58f920c6c0f7874f0052300c1f387dd0a16118c47982c90ca623241a4856d20360fdc0f28a0e93671d3c60182c90f920f9c3ee850b005207bc46f88c90636281420d92eb069214848048bc70ada2f2a1fbc74f18060b243e483e70fba142c01481ef07ee26ca5fbd3ff0b252f2e2d4901a978f237c3e4831b11e6106c3938030972f0434061489b8ca6406a3e0c68f22351d3e1f388c91acd0fde60187c907ce1f742ef850b03de237c18d889b07ed1a9e82e803087ef118c47941af83de300c3e483e70fba177c0d78ce283cb300c1f387c903ca1f720d7c50b03de237c3e483e7063606bc44d88f283cb173c35341218242300c3e483e70fba142c0f8881903de237c464831b19de23cc5e383490a420fdc7df81e50cf2212c804871f20561a2439380eb076a0eec2098415014e20b450f8a070ede1bdc3e041af8f921a2c3a4874e8243300c3e483e70fba142c0f8865303de237c464831b024233bc5e383490a420b242b6901b1096283c44d412198061f241f387dd0b9e07c440c863b17ee19c40d781210b012d8656e85d915d52cee51389e9167526ee3478b608e9f237c66287270e9d226e2d48d9b03c64dc20f8c01518061f241f387dd11920c6c0f883488e9f3c0c1dd44638592495423147078e0e1d3c60183e711362bd479a8ae691371c1c60187d70f16226a383c74f002a01144dd87071dde1d3c03f88c907ce2f2a4ddc74f00fe23241f3831b1eba4e5a4b4d41f172d07c63eb81f124d1226e9348d4c8e9f237c60187c90636106c869803125d60a543a786a101d6226c49c896915be4e5c33d8cc715b125a618d8c0321a6237c20d8031052a1d3c35080eb113623244f792eb02e2142c6be87ed03de0d041d889bb0b4625a44e0901b0ca655ea4ddcc0321a6237c20d8031052a1d3c35080eb12724bac4b489ba997b276c2be49bb8d4223243e4831b06820ec41f18df50ffd25a61d887190fda488a44dc8c918060f9c18d85651376339479a889b272e24e634a8cbc9137232460183e70fae0f8c5748fed24691d3e60190d311be106c97581710a160c6c6be81ef11920f9c3eb8bc717520d24427820712d21d3c38f80eb1f1a226c2b2856d272e4f44956489b98060c6c46f841b1afa434c28581ef25d605c44648bc7109e25a43a78ba900621c9c44d81e3043209ac02c89391806434c46f841b25d605c428587c9063602d447986530b5217ba724c8c90b9e3d720f7c8c907ce0c6c72481ee9beb19ec663c5a911e507be60181ef2052291a353c8c9179507be60181ef1a99118e353905083df17647bd807100de013446f88c90f920f9c18d841b069200c497580c90ada052c479887d116207ba230c46108c524be1968a39198e3ce203fc015008a1c6477780150be62c042ff90c9163e24bc56280450b9e2ee41d283a115062ac40e683f1196a01fca668fc3228501fe1f8801523d2173c9cc8df3082635142258827228603cc62d807f0b1937ce8f4892d2572428a65ac48711b6) (ReplayFast.packedGroup 6 0x28dc2ca87b5148e166c3778a3314a60d8e83f8b25092a1a4c82a40c7812628fc3d9807300e201bc028804d009e108490a88eb17b2165465f8ca5148e292c52d80c706c5110e04c8a370e36024c51f85570a42298c40f844314ce108490a81ef11d61bbc5ec8a53194a469452d4443813228dc38d85570a42298c40f8093244a37dc3ec84430b8636e2290c099146e148447788ed11d6357c61a8c0317b21ed431a8a67103237dc3ec85c314862d7c33646358dde294c0498a3f013228dc2108ca51d2e296c363868f174218d23ecc8192bc637e43ba8cc28a43024c51f8097012a115c76e84130842290c53388191bf24dfa1c4c71504560d7c3d78cc1213d0d8e07886ef03df1ed461792148367054c036409386c606cc51d8099146e024c04a838914661664523918b1b52005c12981ef14860cd421a8b2d0722299c079852111de23b441a8c03023e03147f18a63204e434a290ca3b28c61f141ed8a632a963f8a0f7c363036628ec1ee9463063623bc47688cb03de0d248088a6287130d8c04c8a37020e41645258da9149a187c31d863914ce005c3e692730826342c90a4363813228dc527859b1d6e28ca0d9c32d013228dc1c98093012a06cc519859b0b32293c5238da92316005c79e924704a6104c49180f3242a23bc41a811f018a16047f1836323aa0d820d9c099146e0e4c58281b2855f1c3c6504273995a3b8a119c0e71a2e089c91d42059bea3b8a04cc38900de01c40278073009a01441198d7504e6297c37980970126025404c8a630f6a262c4c78c19107a09e411c8243147e08143aa875714b6518c22b87c507b60f842098a3b14860cb46ce8ec707224ffc34d8836840b01bc038804f00e6013402882331aea025c049827314be1bcc1c4809914c61ed44c58c1904f2090c51f87c31e8e187c11c8b7f103a081c2c5858d0936128c253810f0d9a314c771810d002e19e452d82af0409026604c8a3b0a4241ec527452180de01c40278073009a01441198d7504e6297c379883904e6297c04c8a3b00de01c40278073009a01441198d750de62e1c0378071009e01cc0268051046635d404b809304e6297c3798279048628fc1968fbd040e2df204cc06f00e2013c039804d00a208cc6ba827314be1bcc135809501320d0443a898b131a263c60c8945107a3ef47ba8521040e28fc3ec881f149e518c1ed87e90b9e19742cd861f149a28ca3ecc38904e6297c13587d9149e4a5c5219209297d1f661398a5f114a28cc1c487ed0466041c2ab870d19661e5464487d8914b16645908a4690eb09cc52f806f00e2013c039804d00a208cc8398d74871309cc52f806f00e2013c039804d00a208cc6ba86f30f6a299c1c48a63131e20f443a8b76871309cc52f806f00e2013c039804d00a208cc6ba86f30f6a229451d898f107a262c60c8a6700de01c40278073009a01441198d7504e6297c37980970126025413c8239048628fc196845708260e241ca8a3323c2166c52748a5914a263a5bec35f072a27ca139c273179d26ce2098456914b20f43e2c3f128c514860378071009e01cc0268051046635d404b80931f810dae0f98a3884e70dac51d823304d609cca31921507b60f842098a430a4228fc2108ded14cd14861978d1516fa07cc131808d05f23f1a139c36b147601bc038804f00e6013402882331aea025c04988ef11d622945ec85210dda1bc45298bff14ce1f1463c8207147e090c13947c580de01c40278073009a01441198d750c8224f463c8ca5147d14864528835147601bc038804f00e6013402882331aea025c04980951f7a09e41038239048628fc196839717660d8c07980c5023e14821b5c06f00e2013c039804d00a208cc6ba826b06820fc4a3188ef114a0dac07886f11ee90dae1b58a5b07e2518c4768c0311de232c3eb82330c82081c1a387a5047d0dae1f8946311da300c3eb806f00e201cc026805104661f149e9823f99ce173c8378fe1272e49a2119c07300e201bc028804d009e3f9c49e836b062e2ee451d823314be432453183f128c626cc47782071cf908ce1198f8d177228ec1b58317040e08fc53183f11896518a11fcbb904d60dac0fb822f05ae08cc37b87af0d6e32a45bb881f000a290c6f4823e84672ee451d836b04d635f40fb82329773368c5dc836b065a28fc1978a43012e025466384151886115a6d1c36b065e290c1968a3f1b46298c8648a5f012e025420a845711de30d483e8dbd14a537d6243857c9b470dac7f3804f00e60144038804d00de24f413583330dee4f4a663c36b04d61bb4199436b9b4637d452f836b040e013c028806f00e201cc0268cc701e137d67f3804f00a201bc0388073009a368c078804f00e60144038804d00de24f43a08bce9b4712ac135836b0d1a1bec3738ec329da1dcca30810f0b1d2f2ea2694ed1e650dae5e58a5f06d628ec6bec04f00e60144038804d00de3e340788213198f1bd440e4bcb97962f3e8648a629797013c039805100e201340378fe7127a26ce039807100de01440268da327a50dae1b58a5f13660dac8648a5e977303bc52f487587b6518a1b5c04f00e60144038804d00de3f9c49e8097012602545dc80c5179603c437a867d20fa26144c5898d131e306443a883d04f20dac519904b023d0dae11c8097012a039c51c8a47147e165452788471496))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e43da898b16fe52bc33c87b090730dfc501832d023e289c37686f313fe08ac1c98b0527c64d6489582531071226e3db8a0f023e289c1bf8a03007200dc01d88350dda1bcc3e289ff145e10841ba88d916fe30ec9df8a22906b047c5138039006e1ed4413c98b13062dfc5a491dd295d1f1608f8a2710321d3a3dbc11f144e0dfc5018039006e00ec5eb8a1b0f6e260c5a487c5140e335c5058b4f106d1f1608f8a27007600e45eb8a1b0f6e262c5bf837f14060abc4ff86f3295e19e46e647b786fe280c08f8a270f6a1bb4327cb4f16490dfe1bf8a2f002a284c40c8811142e28ac2ea87c719ce266c61a864e8e9f165450b47138e2a3f6a327c03b0072047c5138bd71436166c3da859513f60d8e37686f3141e0d8c4ff437f823e289c01c803b17ae286c1bf8a170c9e207c5158713144630ec3ab895516fe300c018898b1356434c50587b51bde173c19a86f3082627fc8f189fb0b323f845074713807600e408f8a2717ae286c3478a2b0e2626140188de914151c4e01d8039023e289c5eb8a1b0d1e1ed437686f3132e1ae44ff821f0aae122415e810d1b5232cc00b464f86fe285c01d8039023e289c5eb8a1b140e50ec46a88d916e623245bf898f18761ed451186ed0d1e207c35c8a2b040e354a1bfc03b0072047c5138bd714361fb432988230c9e281ca1d831911aa23646af88c916fe26a461d8cbf0b2a288c5098a0f0bfa0dfa327c7ed023e194c01d8039144e2f5c50d864f141e1c4c387874f1446323c4cb848f1dc51d3e08f8a27007200ec61d8b7f1356166c7188ff913f51c4e08f8a27068227fc00286f314161ed46f4898b0cf22dfca57464f823e1654513411f8c9e205408f8a1b2192208450b8a2b145e00e401a803b0e26319c4ad88a916e6400c53489ff18e2281a389c0370dda1bc44ff87bf29be0e6c4fd8a07039a1084413464f902a28bc08f8a1b007200ec5018821142e193c3ab8a230e26319c3788c2d13fd1c4e51786c1007200dc4ad8b7f16e626ac3898a0b216645dc5098a07239631e2389c32f219228ac3e186c1209a1ec434d87131426188c65f87f7140e104c0868c1c8e274e5c60092ff01c217ec94f91e88c9f432451587c30cf61b0401c803b0daa2dfc4d58db50fea1fcc0af84130c46284c9cb87411302288a11fc73905662eda08fc7130c9e047c8648a2b0f861fb401c803b0e162ebc002815f047e30ec51189970c82264c347873d08da56c211fca0314561b044aa8c03047d193e32790c91455193e3278713902a28ba327c64f1042285a327c6c10c9e284c9cb8e1913f61edc01c8037007631e4503842106ea23646af8b7f11de30ec8178a23107e057a327c039006e1c2c63c8a0708422e4a08fc11f2982280a08fd0c91456047c51786c10c9e283c9cb8a130bb2432451587c3006e2f3472c8a068c9f432451587c3006e3964503943b06322f3446a83f11c91047e3898b2f13f643245158035006e00549de8a13142e1f1c2ea81cd185a280c673899b106a165c08f9015141d18d63279358801f08ac00786be860b2f741148ba484d301343e385d50fba16cc2da82cb0a0a05bc80441ef9876288a078c0991649031e80189fe81331a4c3489054812f0c8ca7e40958e82138a049d52f15b101ce51487d515e501c615982ab02b2053c275806c80df02240458fc72a7d01468648af0809f5104949404d809a297c04c8a37009e4a44531404f813228dc0268a5f009e0e8451d839b147e0c641d28a3307e21f1447788ed1196300c1a48ce5018a291c2c085cf0fba434c44d404f809a297c04c8c6f146d0136027805100de01c4039804d0e9e03c404a86ef14ae024c52784ab0dda04044f94093812a155c37680970126299c40c8794812707bc531804f00a201bc0388073009a1d3c07880950dde295c0638239012628fc31a84210f8623bc4758d5f17b20dd464b80f3187d07be04a85570dda207c3ca8097809e0144037807100e601343a780f1012a1bbc52b87550ede1d9c18240958f6a02544c7883d0c6902563da8983169222944c7883d14ce07bc20980970ede025204bc0c728c60f6c721809324f209a41e8832f24fa025a452c0c70472024c51f8e051485025e51d87c514c502560638099146e095404b80951366031c91c880c90733ab42c6428189560a023a7c74f013228dc38780c70472024c51f8097012a229453389230826115c4778d5f1c0a20e2452c099146e1c3c0498a3f00e601c40378051009a013c4528635147623ac5f88bf317b21a3c6ba8ca51279248e40c91f926fd22960638239012628fc31a8421290a23ba3a7ca4f0e9e293c04c8a370e1e024c51f88a5082a290c64d8099146e166c519849520fe4152452c0c70472024c51f8099146e025c04a845711de357c5d0836f14760c5c1158d1713e521d624a8a3090731f64521481d8fee1fe43d28e6e8c6b024c51f8097012a108422b40c7813228dc0638a57177a48f434c86970a4353b48bf8bac860b299c182893c849753b41258016888703cc61e4305812628fc21092151e5637ba063c099146e1c6c2218a4f0a42110c52780c714ce026451b871b012628fc04b8095131e20f422b9463082610541ed8a430b2a291c31a859b1466012483f8d091cca0c443bb8305073e25fa31acc9b092a2c942c187af0d2202e41e945218132) (ReplayFast.packedGroup 6 0x1f0c6a74037a13e039c2314035a13e5672001c0c7144e013c503800304b6285c01c80370b3627ec1ba8421145e00ec50f876f1d01000e0638a27000600d401d80e5143d096e0018035018e289c01d8a1f06c603965b9898f20fa096a001c00316e6263c0724003818e289c0278a0713fe09dc4fd859b142e000c5158035007200dca1d837519ae280c2108a0b145e0ffc3f240e5806a000c51580c7144e013c4ff827713f6166c50b860700760dfc50f4003809e281c01d8a1f007200dc0018a13002a28bc21087c306ea357c4d495d8800701340638a27009e281c4ff827713f6000c4d887c701ca280ca1d831907e223545b98c031192263c3ee8d531cc61ed42ee82c90d560dea072c035018e289c027827713f6166c50b803b143e03941b18b73131e0dfe3da86ed0b020444255952526d10d8e0278a07007200dc1ba8cd70842282c3ec8a2e81cb00d42d180c7144e013c503827713f6166c50b803b143e00e401b85cf0c0a470411380e506ea0dcc66b8413062e282c88e90970f62367434b869902b23e5a072c0c7144e27ec2cd8a170076287c46a8b731806263c60d87b514161bb46de8a4501c909de01d81ef143d096e7a88a1a809f096c51780c7144e09dc50b837f0076287c5268bbb009d09de12d8a2f00760d8c50f425b8da627fc13b8a17006a36a401d8a1f018e289c2558b3f175a462c7a888470c3e005c50d8a1304be1bd43e68f470eaa1bac12d827484ef031c513803b143e166c13b46d38076287c226c70904ae2eb425586d3177900d60638a27141e00d422646d39a4609d223ac63d29d900d601d8a1f006a07bc4ff4035818e289c5078035089b16644fd40358076287c0638a27006a1bd41408a1a87531b6c3734279a9da48fa13bcf6713f500d60638a270f6a00ec50f8039006a262c60c8277040e09e45018f8d200d09e613c8a2f0752282c3e7898317b200ec50f841b1a621fda1d4c3a9140e260c5ec8279145e00ec50f844d145a02da226c03b143e104c21a8437002e12cca7683870b26187c32187f70f9a284a1d4c03913062d2413c8a2f006e1b4a1b1c63b0dad09e650780c7144e1d3c01d8a1f0c762cfa0f7c709023f12ac08040c78076287c62790c9018e28ac01d8a1f006e20540ad8a2f14061f0c08f8a1303de27fcacb827f140e0ea42e78bcc83df00ec50f815b0dfe09ac25587bf27e649042c786970d3204341d3411f8f86208450b803b143e00dc2ea862321a63d5c4cf8a07128a3dbcacb89fb00963acc75e40c780763c4450f403b8076047c06386ed0f71031e01d811f018e19ec6288a1a818f00e401a94af12b622a40f78a1b04f2031c13c94af12b62dcc01d8363073650ea1b1c03b023e1ef213cc03b140652bc4ad811f04f23134503427980762dcc01c803706e60dd4190815f084237b451741ef8076047c628403b889a27ec51381ef145e047c01c803b08ea285c5eb8a1b06c6262c5bf8279140e3adc4ff86f3295e1a0c6ef8a2284f3260c5a486c1007200dc1b482790dda1bcc61289ff140601245e84363807600e45eb8a1b0b2a0d8c3da4475889a27ec51381ef145e047c01c8037007618ec94087d9140e282c20a83750f6e23645158b7f08e91136513859b142e289c0f78a2f23c2289c08f81ef145e044c00a8a13082611345038441087210fc5059441002e2d5c515921d1282285a226ca27089a00dc513811f03de28bc01c837511b22dfc01d863b0fb2282c3db8a2b08eb3cb423a875514461a0c36a47b7806e00e41ba8d5f11de23546018c1b07c2173c8758452889b166c50b4279807200dc41341ef84f2285c01c803b17ae286c22689ff0de61ed42ca898b141e2dfc3868fdb03dd113601d803917ae286c3db8a07006e1c3c22686d388420dd2226c03b00722f5c50d88d916fe30ec51185950d1e2c9450742798f6e281c08f8039006e00ec2ab82790dda1bbc50d842106ea23646af8b7f135230ec51191a50f2a1134515427991a2047c01c8035007630645bf8c670da6286c3aa879b0f2a0c1c387827913fd0cde1cc83368f6f1edc41a8923142e16545078b31092a128c822905492471edc083811f1966248c00b81d30c7a2fe2491c7b720b2284c3e6883512fe3fe4491497f8dda1bcca9c89fe9247047c7a388a58eaa20e62ab9220906b229450d47b7807200ec4fd883513fe20e4501859b0b32285c50787b71c2e12549228583045a2ca435e48398de627ec2cc8a0f0b36285c1a0803900762f5c3da8a1b130a262c59084951fc2300c5bf8a2b0b0628c42e78d4d295e2d1c46d8a0b0cf2387a41ac9fb007200ec5eb8a1b0b36166450b8a0f0f8b1c5443a84952a1a49123dbcbd714350dfe2cd89fa823f0dfc501811f144e00e401d87b714562f5c50d87c50dda1bcc4ff881f04562f7441c47c58f8a20d450347c58f6e28ac4088981142e047c513837f14061edc5158923143625fc5058c77080a1f124bfc11f145e289c4bf89ff0de6248c50d837f14060cb401d841b2a32323c51149818f6e207c515497f8f6e28ac4bf881f142d25fe1bf8a031246286c4bf89fb023e3fa24bfcde707260cdc5d580d89247047c51388a5807200ec5eb4839942e1f162ca8a0e8f6f047c513803900762f5c3db8a0f0f8a20e244dc679106d20e61bf8a031436226c503832d0f6e047c51387d71046)) (q (ReplayFast.packedGroup 6 0x2bcc35880d315de00446c983a320d5034e358874115d5024e3d98051008a2bcc2b28fa10ca649a40498ab70d622bac0088a8d13aa042c51f8aa3122e2bb433d86f10e9a3b844ac874b0eae1d7c51d8aef141e0f6c1f083f51352269c0af87b71242357c0478e3f10ce2d649018a270226034c3d5857881273c847b640118126004456c409396c6024c59785cf13aa4a442c08af3018a20540228c7103f22ada597cb63185a2a8c8648719102a2084579804515d20fc486989a1107a2cbc53a8e9318e2042a008c01129be29d2008c01101251aee8df87f480232754067859715d21c743c590fd008a2bcc0fc8ab710420042358cc51008220540224093985a2a8a020c9d50fda43248dd8af30d622a34049870b1cae1aec0208aa31cb23dfc55b4e59a1f228943fa82390eaa465a35dc70b01261ac454690c915e62bb49c987bf15460e7435d4e579efe042a049cc511042024a1a9c3971d29024e0498f51012643243f6870b14ea2ba40e686b1151a2bcc576835315460fc4002815f0d760cd40fe8aef1a36104c6dd869317ba39264c991568d77275455b810b048628921a9caed0e1631e455b810b0f7e39243d7909f06a61aea724c6b1151a090c7248d5f1ab60dd40798c8f0b1e2bbc24d8c3a9c9326a48618e488d63432457989d529be53045518e59156e07e40628fef0d6139266478aee928f10e440385412972251c0de8e3383723c3a714d1532731101e0c8840706c1387e41a8e199142092207ec1d301fa04ca6fbca470dd537c67e98b3f175a1c043b894009b7329dc5378a7b1a7229d26d1cee3021a44926cdc4351e4535f648486ea9aef431c32843058e2a0c126b0c715060a3f826a7c0e7174a1f7c68a4d4b8c9a3a0a69cc2431959234e03588d29a6b0cc495f4d29865a42ba68ac39f252933a69488ce89a1703f40614ceb831e1fa24a4c9492935338e247939899c31a5ca8f4cdf8c1e1244a5e4cd98c0e1fa2663cafd0c3e188c6948af08dd3039c1cf822b0dd1330e3aa88fa8a033af4280851d0e9e195a660c07b117a0c32656ccbf1ac2381a144c4950a2a0a245ee40bb8f7220845ff80ba994341c43cc4c4f86ce04ca472c0e7072a239221fc43f27dd31360b58452988703a4594923700d930fe54d90b3151130ce9778ab0985f06f466c463f80b218fa612caa31c562b2260ec6910d2603625e7c335179e005a60bc22b072638cc88f4c0186321d7c3b0899b132a357c61a8bd90f6a166c79386c70d8620d4612889310de02bc07c4bf393e227843ab89e497a34474705492da66237c244fc89f02ba0224998955101124cc42c5489f925a13d434d9599113d2f3e21b9230979b04942c1415182ba022485183d3246205442084b45963a2c2c8a78b12925b0574496935d27323514851492d968a4e640df81bd125a2f3444f4b45a732022c5a281bf125a057499a4bcd82ba0f4c85184ed1d3205440364bc1993656c48e24bbd85663ff25dccee30442089c1ca80ff22492ede1b1889097671d243a386ea972716ec2db895b0bae1eda5c3c01700fa0bec7924b7dab2a23525b0c82d10692cf61f792ba9677395c56f4b39858a357c0314b2d904a1baa590c74b0dd51b564aa8b7f180626ac6a48bdb0da720cc37540b396c21b5204bc6d31605000e0018096809b01340594a67809a2cea531c04d2011297e001804d1a69296e0268f7294af000c02690ec94a7000c0268c16949f013400190bc94970134001920c948f013400194b0909301340018848948b01340019472944b000c0268a249487013400192fa947f000c0269586947701340018fce946f000c02693d488f70134001847a946701346a54a2f800601349284a2b809a000caaf49198006013448c46cf809a000c3674a278006013485d41f9800601340fc49a5800601344d24a23800601348e64a1f80060134619416b800601340b54217809a085a50dc04d19c5285e001804d2901284e0018f089423013476d4a0f80060134a7f4063800601340314a0b800601349b64a078006013469c4a038006433a32bc003009a195a49fc04d000624fa4ffc003009a2f024fdc04d000652ea4f9c04d00063382213c04d0006109a4d9c003009a3c0a162c04d00060b124d8c00321892606001804d21c525fe02691f292b7000c6cd494180063b02017c003009a00ba491c04d211d23460018fc89153000c77f45e1809a178242bc0031e39214e02680031e15213e026901a909b000c0268ef6801b000c006482f800620ba414c0031051212e02680031e6120b6001882c904b000c41248478006013459c48358006013442b4833809a000c429483180060134419482b80060134426407b8006013403d4827809a20c23f2c04d109d016602680588f6f0134425474f809a20aa375c04d19d51b9e0268d768db7000c0268cde8daf013459e46d5809a000c5538abb24ca27745488c3316111b4e5548a931a822c42195c00306550dee1bd8b068943268c288900088c71ddca36437f8f36378c18a437b961e19ec5878ad3152e3e24560436394222b4a15fd3e1162509de38d84c484b72c745698b0f160e2b0433d8ef281cb1a5c34c917e80e701cc71440c7836a163a027c0d906ce04d201dc04d0006237c19084a114c210ac81889e7086614b477b807b015e02b445988f314aa0ef415f8fd88073) (ReplayFast.packedGroup 6 0x62438b80450aca4e5c06986230fae2f7c05986a101764e4c0ee88cf1a41077631185590bc626a44d38d5f1806239c79a85b30b6a0b2c282816f04fe188c1f88421138a2a145548b5904d207743db427f99ce2a7205dc05b1b4a1f5c0598e9501260e9c02d8189008a15949cb80d30c462f7c2f180bb229a057a05dc6a10c4615642f1832f0176269c60188e71e6a16cc2da8597059614140b789bd14d6298c3db8db903bb137c00140bb991e3482059c05b0126062405990ad00b6024c0c480b31b1a016c0498189016601142b2939701a6188c2ac867b01760774779815f197e269c0758c03271a38fa0eec05b012606240598da48177016c0c480450aca4e5c06980bb1fad02ce38b80450aca4e5c06986230ab21f5c5ef85e32726025c0598c9d0cf607743b0875f04fe009c4e49137138909fe33d85e30c4632742ac827f0fee56b41f88f351336224c18c8a870de2293a13fc6230ab2178c4d489a71126300c47383171e6a1d2c2da82cb07b604f40b783d31c161d3c2258197108d07763118d950fe60f6c4d489a71126239c18b85b5027a0f4c70594590895062604981890d1a1c142558f330752432a0c4c70509563df4075409380b6159404984af01a6077402294df0175024e0ee818900b601143eb856517be057c38389a706d6188c0499397291609fa1b5ceb900890776a6f805b185a3f5a0c4c05b008a1594697818900be034c6d28d2f197e269c6018f350b2e0f6c53683a10711062602d80450aca017c06980bb8bc6434caa78da480b7159438b87bf00b6489c05d805f272e4fcc255951a81771c5c02d8c71151e1efc1cb8aa5073a2e0c53b856501a6397c2ac89f713362484465857922be11e410382130d7e2bda02dc7170f7e2ffc022909913b2159455c842101762a945b4805b07424e5c57c8a8f25c6034c0c487a903ba0dac57b8fcd24021fd21b5c5650d421bc477089590e9a546c3a5875f09361b5463341dd95720624190815f017620dc55241898aca1c5c5ff80bb154a2da49cb80d30ab2397c3df83a1151e2be40228ab9084242645ac88d5180623cc44d8e9e81771c5c5ff80451572108484c89d90aca0d040fc8319144a2e0ca6f92e329ba3162020c18903b900460088bb100822a04920801080832bfc1b593f0802341bc1b58aff15ca00442cb94df1501004605d834106d64e5c6fe8aff1f962b94008855900822c24588867b17be2c7c9768deb1126165c6bd89a915022c5c3fb90ef289137ae6f580bb8e2e2abc63c9393017537ae38b836b27760c647d74bbda03215d4517486797b60bbc423464b849e2ef2010d3970c9600821c1ced3039d0dae1c1836b0e2e02ea1c1c38320de2bfa1c1cdfd163e0e0c588836b00822c243298c711532012c38b8e8d0de231e497693a910ce2c5c99d8e31135221cc6ad95351bd631a277bcc5b260e46dc777c335199e227c75291e90ed6413c15592ff0e76198c76dc4f3002d219e19a871718f231c40258867119a3a94667904f0af60434ac94e8d80822c246fe8c710e2e31e49d4838316222a64378836b0c3e3f2c2c5858d28a2412424d94cb209e41941fb858312aa11e474643839db60e0c54c4edf93021baa76dcc711db50e0e37f836b04d6012c76f8ac30f720e0c3df451f8a3e3bb24d8c9b10d5d3bb641991f69dbf0da476dc6ff06d602ea769c82b11192ebe97f866316fb304400b436ba9be2df4782836b1da60cd45d74ed39bfa20849764baf96fa0e745268b31020e4c5479c436b96fa0e74020832d01ce4dcc1b589f896fb1c5c5618a9900822c246fe87bf28920e8c55784bb24822c4225dc31916fa2d62020c711175e2bfc020901715023b4c9f8405f8e2212ec02f4ed39bfa1c445d78041202e569c3df922715fe2c7c7a884951fc23f6c82284cf0b9e316c99d94510a8a5042020c711175e37f4561944901760104761c49501e101066ab8aaf0632537c54c8dfd163e2bfc5728bdf000a2b5425780411f9634e42ac8ef1162219e462c4ec19bce4492759c4f70e7530de6798c3719ad3ab639c8ea785f242da0f9c1f304c539f600a843b0562277c39d85110c3139ee34888369cdf1a4423686b686630cc48ae4e65915a211a731c1850369396606480d1165914be29794d49caf3be47768ad69c672cfc25586472a2536661678ba49a1f031468341678c1e2e942fe920f02ce36625f5c495013236ea5f2c60f174a17f4154900096c71c6c2a984ce830304cc0c080c2965f1bbc5c24a3b80920e7c894902517d515263f288bc895312a499345318dea084c5f242d387e20d3c84e8347018a1abc3d284791a1d0a4602483990a9201b429884870522093c07f945485230a3c16982908a9312442a484ce941f188c30f8a75149a2ada358c1070e363a14a9c8b3303a6129c00b423fabc246ea0c1c69d047d034e6fe8011802241bc5744051865e0d841af92d72aae01bc07681830036007406c40118f66004402891ba8023194c00880d302be001435895a314e91ac602286b115d61ecc0288af302b62bb4069815f00222a344ea93170e9a3b8448bd0390c4e18a42f385e90da5034e02287b300a22bcc35880d31546283c48b93a4941f1ac45758011151a275455b810b1489245e3298867866a3a947f3924b209e129ca28810d0ca2022421b8e3281a7024c56c87b300a2))) (q (q (ReplayFast.packedGroup 6 0xf7418d89851306263c464803117b22d2441e8cef06922bcc8168f9f15ea13bc55b84151c0a335c16184511e7609b416f80a501f20c3445d887089df2044277944117222d5c21f4c6781a62bc437a86ef151a53cc576423f847e28a25e5c7d701a62bc42b289d50f6a1bb402481ef15da1bbc57585571d0a25442538bcb15ea319c00b9539156e31d652f88cb1abe36dc2b5806298cf18f408281d30cde04cc0c8861a9797155c40c863b265e2fe40e98016960b034c57887b50dda2c145e58a8d009207bc1cf8aed29921bbc5754bcb81a62bc43da907d0de62bac5e58aec960b034c5788107147228b41ca8b0519662a3403e86f3289a2bb25b3caeb002a2c2a5a7c33b20792cae6868f1507ad28363499490922f06f49dc48218afa160424880df00d91ee62fe87b927323c023dfcce316550e9633d8c6705da387a13fc5dd1c95025e04b8dfd1589025e13f906f012d0e8e3a58a22812f28341d18821157a03ac55d8039074a2a1c04b8a6f13922ae438b87bf074e1d34770891720d6057a59bc5cf2796160248bc917262d28361d18097074a132e02587111d2a125426583a709462d3c94e4821874a025c38287bf074e43240ad8ac28f7317f43f343a5874a43245618021156a3d448648ac3074a149e7f380ea874b4a445618097185a2a746fe871c812f1c5c1d180970f7d0e8e55a802104ff432456140978f724324561827f10420e8c2e78beb012d0e8ea2f85810afa432456183a31fba125c9a643a3802a0e941d180eb1986001455941dd8f9a339c59b81dc84ff432456194df150e2adc01c89c90f7e1ee45ff83a310422b1454e8ab918ea175413f899b132a232c5ec88c503ba149c1098aba8a4f081c8648ac3007219047c68d2083bb0fc4636900b069e1eac18e85b50b6636540b6852703b9025e6fe87d700422ad4a6f8a8702262aec01c8ac51b260e8c506827f07e2084c4cd887311961c5c075834f018a2d9c04b87670d2a3ab483a4b6784262d9c80c4ef9865a2dba04fc497013d212e3e888931095111e22391030eee51045c84ddd9ed227aa223cba505aa487c77c8447087e12ee99b8b56888f377425d80172122111a25dcac108262ab43bb87970e361c343808a97160e12ec5874ef9a40e2d7277bc43d0876005c3ba8b570a721cec1df87e29bf3460c6fc95aa9ddf0ffc5bb4edb895654ea769cae30ab225e2746ca8d002a2a6a725c7c71262392a5dacbb512b51076123841d06dd08fe3eb91bb1d7620643b4823e9d17166456c4bab975617642f689d517652eae4e88bab15b1397e4c18bd9084230a4a438df3169a38b641a832510de03e26f9c6f304861ed45a583749a830fd4a034d2389561c0469195252ba5343e60e929a90d70c644c288c90692263c41e898316920b0c67d8e930f6e02944354ccf8842217432a8c9690bb26bc41e8f188fff2be42cd8eb714f50e161c287ff161d0e1613591f510ba09ac8fa8b030426173c83e8ccf130a2c444a58d0f15be165457c881f0fd60f6c84e83849a1f1fa41ed909d069e343c3574ccfa0fa2614464894b0426173c4f083f10e9a0d1c84e834f063a0c7c35780c502f6289c23c858715bd1ffe58185cf13c241bc8648af916224f9c2ea85e70bd22b7c06980151626350477b87ff118e232446e88ed0e9a03ac41387e7199e413c43e8acf27f6028c9aa8f9f02951ffe58190c9162241bc57c85d501a600545898d4127ce2b7c13583410ffe3bbc0754deb851208bc5ee4db9863242126d2c585018a4a0a6c6c70d092a155c69584cf0452012a695d1c11fc1330e44f8e8b0ed6253406d4291852254e400b4c9d983a1ae262cd4fb26dd08ee4c18b4917b226146b5823b0075303e5498e31152907768698995118a1f0c3fb842505de0fc4433883510f2256c2da81dd181d2dee5b5858116f6160a607cf8112db0c7c0a4471d808a1f0c83783f1004231c438e939714e62ad4a8e8d2a8e3b1f5c8378c71008a0d045fe84bd008a1f5c638871d17fa38b49cc8c0f265a35142618e3713c603aa261c0170ca216348e389530b02160c8028e0a897b38b49cc8c712b5e41346079345265a351400b876b06220ac44b6871d23ca0a343cc84bd09864da42c1496d92da382c6bb93ff0b19303e5b585810b0637cc5bdc5170c32061c5bd4bdf9db61cea5ddc1c5084a346a5d8c7c3133626a486988f91757177c5d94b839ea607e2527cab52636251e2108a2491f32f6c5e18832919f108455a489b8d321a5c06c8fa48e0f02941b846258e7245cc3cd410383a6040c09c46219042439a010d06f0041147e18c84211401099e132826706023b1a281c82f10d1138e01580270af1120643686210c4a211c07c9084804337f401043a9902a30221d0cbbb28810e1e25983870b250cae4d9832a81272eac6d1405b902a251c6074021812611fc02d80930042165c7908a6c8043024c02d85e3008a00840698623229a057c19a87d70aca2f7c1c440218126016c02285e30aca4e5c2578b6902be0014a0b8cc300410e2631185590bc61f5c86983f1133626546ca892117b223143fb82ef17b616cc2da90db0826149c09e8bf51066211c85188f910f223d403681dd02d215e40a4845f0a060c7c2408fa709c50dae3b380ea83bb029c0b681488313052c43c88468177147c32e40b387460142049c05b0126) (ReplayFast.packedGroup 6 0x300c5ec883d058a329474b8aa315de1d5423085cf0c0a47043ee8c1b07b62b2419782ab232254fc39d869b255d11860408d5115e6155c1b5866f0386114c1f08ec715910bb60698af10f6a1bbc7848aeb0f8a2a32170c0811aa22bcc2ab881921d2459c33a82e10eee1dd400b81b110110b8604088190cea070c2e7823f1016104c0d8914303ae0f841f88ac915460cbc07391fd0f3509b63898aea82ef37d441040c18e2a278a004cddb15da2b642ab800915d61c3424a84cf01823c2454680491b1a2f72060c70d092a265c57786830aae131424d80d315e21ed44c58b7f0d9a314c3aa8af5103220e2004c08115b23544579823f01a62bc41b48ddb15da194c4ea86ef0cf61ed44c2898b1306263c5bf8bd9107a3a2c0608c070e9a1d2c2e7884f21d245a40bb8d4110320b8457a8351084a55d420d883500f623f445e8c870012084c1368aa312ae0dac3f894d880132324601894b05a61abc0238009001621fc23040c181a6020456c8d5115e608fc5788ddb15da1bbc33d8e8b0f6a26144a5836913aa0f6c1f083f507e60fc45648aa30e961bac02c88ff01821abc02380090016220c23040c1866a42bc53a80d315e202046a88af30dde1ed44c7883d13062f644c58b7f0cf608fc2ab89d5040e0d7c9fb8365151a012c0748edd099e0304499849b15ea1b44176835104da246421295ba9dbb121c248900f1e313a2e35080ea9bb7020459f4cc38d56290a5d5c0db01c20eba3fec21305a50dae6fa81a282c3263c41e89831692261446f841502c102066ed8af301a62bc431d8af5236e5754040861f17561bb41b58ab70216325c4d489af186a20f43fe83f115462c1453a859915b23c2454683110cc91ff622883070ccb1e5c332879882c30c841f08e051dba0ed411c816086d7376c57980d315e218ec57a87fd0c3e194c4ea836b159255d4816816b07c245344d78aa30a1620f451684531d3629d42cc81c9109d0dae5d595d50ffa0cd41b580d315e249dc1c88a8d04be330a1b5cbab0dda18e4aea87fd0102034c57885891e3e0daca7182ad15d62bb408686f3151a155c24482769757376c57980d315e218ec57a91b70c7257543fe861f0f6a3d1c5e5898502161094aba8c031d162a8c86985cf1e3a3c7c15882ad15de03ac08689811fba2eaa78fc3351f8e398e73183d89e3b18ec57a8ddb0ffa575430f8bcb021655d419a863901020e4411c825f05f22bb47e3858f258a2fd47aa8aee9d171ff4aea863b15ea034c5788ddb0c3e2f2c0859575066a18e45168a751e3a0e441c582f91f8e0fec1ac923b1d153c7631d8af501a62bc46ed91b715e6187c7a38bcb021655d42c48f1d106e1a6c9254f1d95de1d5c5768d3f01d5376e83d8aa302d6481456447fd8c76187caea87fd0dda0bd404091008ffb2bd420987fd088a48145e5c0d315e246dc6ed47fd81a62bc421a8ac91b8640b21b5c0d315e21bd43778a8d2ba22bb2040c5411e3a020457a87770b8502061b58081151a1ff40698af10fda1d5430f8bcb1e8e481472b4bcb951a034c57886ed0dea1bcc5758aed0aae3e349e091308ffb034c57887550c3e46dc7a386f308ea2bb2040c36b0eaa187c0408ac92a1255d44d7883d0ffa2bcc1f08451144b0c1c62347fd81022b240b5907b154502065e5836b01022adc30f875502161fe44d48c3509ce1bb44d7883d119615043fe910d15e64e9436089d50d421a3444a8bf1154522561f88a25063222523fec7ed0f0e0bdc623408181a62bc43f685410eaa187c19a87fd236e3d1c3768bcb01022bb43c386ef15d649dc8ce85570b12043424484c48103095c04094ec97971db4aea47fda21a0dae3fe836b103e46ea1b5c7fd15ea1d5430f80d315e21fcc4d48c35103e2bcc3da8bcb15d61bbc1b54bcb81a62bc440f8af30f6a1984aea877315da1bcc5468fe115b2166453a8b0517962a8a78ec3032a993c66a49900c9e2301a424b858511b63434a9583d28f7f0c0c0df8541002d0dae1b58aec8daf40c486f80f50dad0bae0d482eb127d139e06987b515e106ce3df8c8e80e30ac41558071002e139c8d081b29e1f10cc52b4f0b95d61bbc5764f0981a62bc437986f515da3d445754f058e961d3a781cae901a6166c5784f0181ce479a606cc0d03453bfe51d8ead8b3629d2742c67b06a22122148c71b0521392e5788db78b2a2ba2687c22b1a1e2f9a671c7d915e9200e1cf8715100530de73183d096af2a341f1cae901a62bc42cd8eb714e905ae0698af107c62bd41d88e572aea09c46da83dd205a30a40c4816b08a506261ee831b11de23b446588df06920ed49aa82e9034a029c0b6818882d7034c57883e315ea0ec4aba8e5704e230a46da83dd1b9630dc0b588ed08a20b8c52b416b87ba0c6c46488df06920ed49aa811d05d205aa138c3dd063626a44d389af119630d446f883d19de0d243da83b526aa114c161845104e205cc16e81991f310f8e1d88b570c3e0f8c31d8ae899871bcc5764b5796ae070c1d88c3715d220645fc4c378cb20f8a5c8c81925012d5e1d880d315e21e3457483e30c3e166c53a858d149a03cc61b8ab6917722d418643e381a62bc456483dd1176166c3da859514ea1bb456c83e3118e2f648168af51a121ddc7408aed0dde3b0c57543e38636034c5788349018a3fbc57583e30dde07bc57648bb9592)) (q (ReplayFast.packedGroup 6 0x34c578859b14ea01445518a0f15e6220c1f881b319ce301c7848a8d07c607bc55b810b18022bb242ec7f510ba0172085c0511546283c57983f1036600245748ab70216333c02e4c259e9e220a5fbc509142102be057884c849309240f3800b19f104ae13586f3075e04ac6884bcb866a37a45b786990d2e47140868e130721283e49d898317b206cc0698af100122ba42cd8a75141e2bb459f8f670c3e042c3fb4a0f813e034c578800915d2166c53a81b31276260c5ec866913162dfc11d8ac917962a3472f8ab7141e0cd459881071bd21fdc24d86790826541a5e5c00915d206cc4c18bd90cd2521c6938833116a263c41e898511920144551826b07c62adc0858319192e0b0c1868c94813f002457480d315e2166c53a8595013e2b6249dc0d315e2002457485950b361ed456c8a75013f3c2454681ef1ac23c2a028c0d315e200245748ead04762b24197834103661fb40698af100122ba40898051156e027c1ff888310aa32046bf8aeb25ae2a3483e8c25276601bc4c1932d25622f646bb86691cbe2bb469a8f1b0b191c1e0548706813f034c578800915d23dc40698af100122ba40d9805102162bcc55b811304762b2419789d501ce44a459185cf0a2e447484b8c81040e2a3478484e71796301c4c2898b130618a41f98c0318322f6472f893b15da27ec3a38fbb15dd014611d8ac9065e034c578839517ee2a3402894eb013e2bcc44190af01ce3c2424b83db193e161204fc39504762b24028809f29d501465fb839504762b2419781b30fda32f41ff90af00a132f65fb8a8d01a62bc40048ae915d641f44c18bd9072a0da4089823b15920cbc0d98af31106039c507874113f253645774bf780120f8a201c32d1d7e3874963423b88062bcc0698af100122ba40b58aa3036616542cd8ad914ea28ec01b9129151a10143078aeb1d7e41f4857823b156d113e20d8941089e21e43a782bb206900ee61483210076001c4264b5f8836217432a902c880706cc20d800915d20f845ba87f710ba45320d9c88308062bac0d98aa301a62bc40048ae90b3629d40738fee8d672ca4359938896af1a4c3468c1d01fe0e54760409f81a62bc40048ae9013e3dc257aca2d087e041caa9440381a62bc40048ae91ee2034c57886a103662a8c0048af515e62d5c5fb8a8d20fa26144a5840301ce32f41ed83e115920cbc5af836515da081c118901911a6341a65ec1b31546100c0698af115ea2bcc5fb8a8d0dea301c2e791289903039c9874bf783662fda5afcaf515e606cc55186a116bd2fde55180d315e2002477f8ae896bf3eec0754b578d422bd411f93a495eb2bd40d99287154528360738eac836706cc57988ff15e924cea12839091ff05ac564879d902237e2371c7e91ca20aac5d2426d8ed2204477b880683672bd4499888315de0fc43eb816b15920d044f18985119206cc3b4826d15da1a5438094c70cce44143ce86e3087a12948d18bf511fd09b60048ae911062bbc4f18985180639b44ea8ce70bce2bac3a687e5117a263c41e88c912960fc41368a0d0cb6321a582c31f105928363fe8aea84db034c5788f090dde09b454649e381a62bc427386ed25323f6c78549339106034c578800915d21d04575893309ce166c3768ec314e924ce4c28c0319ce220c3a08feb15d523fe717939907a60f440ac82b11df921fe004887e91071f1456c487f9b6e2b62405ce2306cd1f1606980091c951de6218915a8a731a7434d87350a7214dc5fb95568a831a6c39b407180e21cda250d12914e9100e53a80091e050bb673e944084a30ac4a2041678c22059a11fc23f0d3a002457480d315e2166c53a8d090f023fda11fc2ed08260944576869d15ea08fc2018af30942260c5ec94d71d2d12860698af10f6a1bb43778778880708fc176869d17ca100c2be42ed8a8236bc1768aeb04a22bb42508af315ea46ec3e28eab15451f160698af10dde1ed44c18bd900122ba4693898b16fe261460189d50e9a00c47368ac9109218a4a6c44a189421a745f2873d0e7214ec65e44a18d3a36b2176c69d05da2b240b58ea915450bb617687691d8d0bb634e801f0f8a2b2476382b31c5e3a640c28f19094201ac24b82ed132e1e2490484108f8b2bd43e28af3101620865f282250c5e125c7c7480b8012283400247c581a62bc43e289850f6a1bb47ed47c581a62bc41288aed0d3a00c455187c50f6a260c5a48be7151a3f946e68ab68f8b094457680d315e23c243778a8d141a2baa3bccb2515d5150611f8e2f1d3206e4230c185003508fe5648eab047d0946128877919022dba128cb3f00121a7423086510a8214f4a1b87391a4a09447534461837a2eb2221c00901a62bc483e8b56847f05ac55140819c364472004c0d3047e2adc004808115e216645268a7483af155c0eb423f88862a8c0698af10012166453a8557160a2614601907b15e608fc57a8ce310324e445af8ac8847f41ec579823f0012034c578859914ea2c144c7883d13062d245ec80810ca6108464b8b3f15da521c52b8dcb034e115c6f98375060e2a3411c839f1ba1110e0b58ac908864814579444382d62b24004808113aa338c2108a5f18ea357c576844319f50bb688e84970d7a0d742c242e1912e0862004cad9010227546ed8aed00122adc6a88af3047e0b8457a810b05da26144c1898f186a) (ReplayFast.packedGroup 6 0x30426543cf9fc2234c6f586188797326c05c8fee878b0f2c34686f907890f2e03280eb00220f2c02d8705248233a21e5c81b00ca00441e28f5101d50f161e280210c810f1632083c50dfe1dbc40a87850f290f163eb8065095e002462d805b012e01141e28adb24d232fc4d38c0316d2339c55043c580ca4bc40754065a0de37b4032439d95420ce459e87071d260354059d1b101f10196864801100420194257926900121f1c02d8097008a547464b89a71806339c55087dd07b620fc6168065095e02cc71f40c79d4e4a2c1ea40658796019482680c7073a054c1e7439d890e28c2063d04d07960194063806d21560e741e283cfa7321cc49cd43c5818e01b4752848b09d6128c714439d81723a9434d84eb079d031e82680650556031c2be8581097a1ebc9cc846d129d031e03280c708020aac035805b073a428c3d79399129e2d4c26084710c32163c2c58a19179a19843de439d80ca031c20082ab00d641341e2840b0739031e15583d107aa1ebc9cc894f16a611c406343cb8796130c9cc87af055613c639b8b3509d628c403644c39d8e0f2c155817700ca130c1e983cb0556064c03685170b060f2c03282ab174a130c75293cb1e2d130e1e58ec71d4a0aac0a980b900da551c7638ea5017216021e5c0651d8e0f2c20587af16b64e62205cea525fe0f621e5c0651d8e0f2c20584bd9d4a02e41ec440b88161ebc9cc93fd0e7d102e1e5806508163b1c7288739223a483c3d7869b01723c5a1e5c5810796102e288873a879701942c089df07964e6c59a85828797019403687af1ce616041ced06f0c31019602d806507960f340db8ea5209a4bfc05c84bd0b020e74407860f265a3aca1cec065079a41341e58ea50172016c0db84bd0b02054c97f839d265a1e2c2058618873b016c03283cd07963a9482692ff017206dc25e873b03bb13dc4ed85110b090196826806503ba016c1ce8ea50d360f246a284bd0e7e11b423884f10afa28c42c1858b0b1e2d1ca6986510cc250a21ced39927360e7439a83d70986482490787df0a1e15f2261d39927360e7439a83d700ca07742618bf5087651048d1858a873b0e7421e843b1a96005a1cec39d0986512c5d287e9077e1cea261c05b265a4e6403281dd20de18846a284c28c434e6402d80db203e030c46981bb0e164cf21cec05b1a8a12f2032c32f1d4a016c8268837107e4f2c06181bb073a12f439d82ab077e019225ec77f02610e7639a9557223a1444287858483bb016c00a889f0896077417d9557223a13b48de41dda09a227c00a805b089604c41ce85cb09ea4e6c80f86950c4241343dc801500b607721cec015209a1ee402d85f323d225349cd86951dce16f42c6836703bb12f45c6405b866a016c0ee889f073a3a948278bae873b1e041ce839703ba432419a805b0f6238dc0338cb50e2e1a4c7f792ff16d610d449647819d2a1c5e86480eb00211c2e0c9841083bb0774320d0c9002111fe34e8b4e87830cd4752904d021907760ee80eb00b60f04248847f0fae016c6c98717073a489c46643c180b611fc3eb833520de1c5c6c98c711efe489c5bd8437086a1dac00b854d099a1e648d18fb906290ea61e080c283bb1f5c837805b0e16125474a9227099e154c666405ba0de4324008805b008a0ea4638802113a212bc00492692a3a11fc55090d3132a2f6446281dd040e4fac3208adc87531e0402dc4390752016a3c0d0c9095e41bc0228011004249a4a8e804500421e0438b897d18f2560c6ca47a19786219a3c0c7052b2e3d1229dc31b028a224c7f94539838e109422944e7804e00a41a744a182be2b4a11fc045163906ce26f84d7165905ae3a187b68217166c0f78a8281a7260c5ec80d3112219ec58993fb17f5034e4c7883d13062f644c288c90ab2256c2af8561117220a4417886901a62b5c1ee8c87069207340e580d481a7188c5fd87f327f61d7c433409f88020aac05e4051974a05da004c0d315e2002457480510f421e940858af303662a8c0b5893b1592261417692e90b2a166c04f8ad914ea08fc5f58aeb1b02084c546871b088741fc9cc80db06ce04ec06181ad21b10f8ea33873d0e7254fc29d8fc685db042c57981b311fe2a8a0d9c0d315e221fc0698af100122ba4506810b15e606cc5d2860f1d7e184402882ed1cae4ba496c929f055606dc00e900d0ed61cec29c84f685db042c9438af28367034c578800915d244a4756410b80a21f5c8dd8ebb0ed2014451487d723762dc40288a2902162a8c3eb91bb1d76002457480d315e21f1456c81b31dfa10ec406859b05da12820d9c0511452042c551832f1d763a9411f80e10fae46ec0469441036508ee3a7914a8367034c57881b315da042c55180511d7628a441f8aeb0dde139c4c18b49065e1f5c8dd87a52466492455b841306e203cc2c980c30a6e536a0d9c0511d761a540858aa3106e28a2085c3f100a21f5c8dd8ebb14521e940048ae901a62bc42ca859b15b229d44f18d09130a10ec3c088c91b5e0d241768f5280a3042c0698af100a22a8c5078af307c62bbc6128aeb04762b241f881b30fda00244118ae913aa17a42f38ccf156e110c6338985130630d46018bd9058a1d3433484230dd627ec4198f470ebe1d54576869529e644148c883150e021e5a1f1ca0f11061c7c08585cf1fc24e92085c00915d2)))) (q (q (q (ReplayFast.packedGroup 6 0x162a08cc02d00e646ec34787390e6e0ac45b880170a6e44fa048c0d7018502160168ec700e500b600a94cd005a021497f82b30d3a1ce40168015299a021497f939902ba055c1d3869d1f6e3b5403680172a1e3b3a042c02d074e1f9a016c015299a00b427a8bed0816172c3e1823f25ee47a4214402d802a53349cc802d010a0f4c1eb8c2705562de45be8039837e06ec2e68fb1018500b600884af002a533401683fb223a0ff4276818326724df428a92b510461a5499f402d802a53342578ec7002a5334257811917ea4e64048936f2a0600b43318017037e06f40a8402d8022540c9b780150f862ac411f83db2732168c3d28039005a01b40c780c301e606f400b82b107b2104c67d88d516e623244c7834726b6081c62087c116cd00b600880392a0600543e18ab1047e4e642d187a50556428c16a82d70e72104c8cc807d0d2a1a3c0168b1316162d346208e8d28ba0a2c14680c5075604a40614091802a04643e18ab1299a12bc11f83db27321e943858091097a0aac8518b0b018a1cec2098c41018613cc3da80f32566260c00b8b490cc633ec01c4119802a12bca66811907f644741fe84ed0306122c99c4119895e0054a6693990232198c09a828701863c5c1df843717bd0a1e00a94cd095e043409acb991d3213cca3f4119955e0f6c2578015299a4e64a248ac309863b1c08c8015299a4e6406180f319f6357c4778453023a0d9c540411980222c6c00a94cd27321e945c28349118e23245a488ed06de33ec2288453047203cc13781c302322a64540813502660a1c23f80c2898700445fa8aaf16360f6c3d280c5031e3c5478b8b8500da060c1df86ed05aa1ce434a9345291e513a257c015299a4e6425784f30e660f6440b87bf0b1912f600a823f01222ac45858c41170912be2e68015299a4e643df83d905624cc2205c015299a13d42e5840b0917004458d937d23d24c82205c69b129d0e9e00a94cd0b82102c97f869b0e6e0054a66840b25fe1a6c2e0815d1c7a0054a66840b25fe1a6c2e081570a7e0e9a205c5c1002a268ca6643a79332145c4a7806c87370ac421a86b4872f1f342dd4353a8da4d7c3bb80168523012438d8399002a155c2e181030cea19b4267818d0a2e0a4430d432b8162137c26b832a869700444f48ad3162a051c0a181b282d701ac5418b1f0c5e181c07d415f87f60a8caab41599646145c6408d1723fe44748ea409f80222bf453f921d1635025e6f48335012e030c0ac8017086a0e2c1c8927705f23f1c0089549075d017e58f8a83240a017c5628335149a2cc40838de90a7a11cc04b80db018628740ac8650812f0cd40ff947f0721017e58f9205150608fc4f88beb1616017c558831901de2614464837d012e0314298834b00460d2454d820707b60fbc64687e900122e9404f8b1925d219f4479810b92b605aa077cb01047e1ed498486ef02162c4a04bc583012e121c9cc40978b06121c58f8a830b02059c2c184790c22017c5f58369240a0d9c0618bad02b22c4c9b0942e80bf2fac5858369240a08fc197912916460ffc64080e70bfa2e9423c91b51da24c2496b92d9040e26149d9932d1296276c357873b0cf23f4c6e4405b87fe2152022c3212152335a010c9b30745004604b8dfb00b6057c02f906f000a011486480110042016c0af87c900be03bc1a98aa1006223b44d39053205a187c28f8ff486a731c4022805b21922ff4008409780b6057c86480110f92017c0778dfd008a0d4ca6f8c71012e44bc952871d20850d4e8378dfd0816017ead1805e82b70054176405f82b630b41a9815b20de4324265805f0735056e38b815b2b460e9c9cb839721920e6a1cbc15b072e31bc74a91b2874f568c02d815f074e025c1aa8321219237f40088045299a3f0c5008c031d4a2cdc60d43a789a630b40ad91b286ab427c4ba84a3185e163a1a6c35506990e8e5c985d30b6d0e6e008802120de016c0af93ed2b4107163d7889a81df364c077906f07362a3c08989d900b6057c86480110f9200841f08adb1bfa011420d83a715f200141cb809709964b8c1908991254a2bdca82830b08a61d7c0e283a2874f016c0af906f073643240088dfd008a106c6c980ef151e044c37f815b28062a941d38031134e122c3fc861f1312162cadc858c89171bfc864801100b6057c24588cb13de2ea457b82071aa9122e02d815f0836432400883e10f9223841da82950e4624e457d415ba192056c008439b98de1904837839b00b6008456d871917fe2ff4022440b80b656fa200c8ef135205d422b8c2917b60e0a077d0c920de29dc205840115f203bc02d95c502bd102e83794df14ed10068378a7700221b0402d840111aa3c847b04401a0de29dc02d815f0062568c55243cf83ea3a3a1e5ce65053d0196a388c3a80b7019402d8716878b22cc850405b879e0f2c1e2805b219230b40088021154237b438e405b9d2a0f3c1e584af00120f140328c5b00b6025c1d3881b20de0044934802113a22b8456f8a8b15b637b4022897d2a3a55f469c87491b2a269c3d58323064a0fd447381b30b650f3e1e592f11a5e12bc02d80970f66355c864801124d200844e88a8b15420c6450f8ded047d0f2e1e58691091e3c4a1e5cc9b07964a847f743cb87964e64032805b0b1a030c07080df01b6314474a84950e22432493883cf1c6e) (ReplayFast.packedGroup 6 0x2be42cd859514f628ec56f41b796122b3457b8abb1c02306c4cd95a5186a29e451d8dd4813f1c7c04f81b7026b0044163409f84d600b400a82ed013e27b456a8aff16122c44557831b07ba1bbc33d8b850f6a26144c788c911be23cc342883d06fa33bc2ac8561041a256c41288af1172218c1508c87039a408204fc01505da503c0f88985013e17547008d4315f1027e09a809f15ed04d62cd809f1d6e29e204fc1bf180d0216008816104d607ec136825904a200b400a82ed15fa2c6c5838ee5051a50e4556813511da0a1c6ef834d15a6027c0424287802250e43ee899b11962ab4587867b13d22b0418c8d871126083410a828712b6072ca74434d82c21da4919839b28810a36008801504b209b41288b0702c207ec176828d069906de755801507260cb4752810d2796030c1c58361036e4a321a6c01116363b9457e8ad31836268441e802d06ae28ec7558a7f06d6404c46991d315820e4c19693f7069a0d821abc01115a6306c4ca8b0f0cf62b8c2ac8bb7058f3adc13e428d8ed20a3430f81dc851b00443b4826d005a096458d80151dca37e419781af03bb203474194d2835f0054176944105060ac487d83db0e7604f43ee84d1194e16da0b0c01103f609b412c8251005a1da400a82ed051a023404491fb06ae203430f81610562394439c873b07b61ebc34d84d121f604f405c81dd24d216dc49888c1186a267c0ed87dd1635058600881fb04da00b412c8251035e058457e8aff074e2b2a0b0c01106ae0054176876904a2096413681fb051a203430f8161035e0dec5168807011a02248fd83ab16362b4c53f8c1b07c2267c4d08945107a09f41638ebd19fa0dac34d8545060e492c4698799096e131a1d5c02d23ea166c5408c4914e10dee008802d06f62ab45578a9f074f47d4624437b80220de4ac0899b119630d40ed8b072a222b4a1bcc01116362b5458489d7153106be008801505da1da4128825904da07ec1468357101a187c0b08379035e175458d8ad516122a644eb8aae835f004457e8aff15962a948fa81ae86f30964136801524d2173c146808d0ed202248fd832d1d4a068a0b0c01105b600b498f83791dca17540ed8acb02c22ae21bcc37900222b4c54b8d6513d50de68fa8c4903b627345658acd159e2a245598c07131a1d343a5824307ea25143a78bd7229e14ac32b435780220a340468769011247ec12c801508763bac5a1869b13b613dc288850d1bc620042c6857d06ce09f2168c01106f50a363b49441101a0a342538dff002d0a36a20858a83f71da40fd8ec7220a2dc4a20924f051a48cca618a5083f7199c3b486950e7200541688a3505f207ec03591a31efa1c0c1ab826083e3300c00a82ed281e2f4c56581f115490d5ea208d8910190b4634a8a3c858f3734042428d8d2a4414a7c428780222b042af85610ab21eac4f49439155a367c6a98a13041a08540e6895b29d10a0ea2088011c9909b65bb88110fc20a0c1368769002a064c20482d505a212ec39c869b19a21cea141c81104da1da464887e30fc23afc40385112355098e26885b682b3056489442599032562a128c7690d1e26ec128880d04b20f243d842598ed2094440694990d1e26ec1bc903684a31da43478737002a19344ed870d132d05462cd8e9e813f00440a88769002a377c0838eb71022163c54b8b1b094e128c772843f1dc62034516839128822ab417c873920161a3c7c2408580222ab418d8811005a1da458d9439002a054477287dd132a23144cd88cb026a250c4768afd13d20bb453f8085013e07342cb90831ffe187c20b8c6d1f0211641638ae30a0203142d9855f1fde2c1c502820d03ff0c3441688b882a320647584135802200540168c03006212843ec8ee50fb90216008801505da2034919880508262b4c40c809e80e704d421c8335002a01cc04480850722096417c825f07a20f6468e818500390216039808d026a10e400a8f1f05fa48cc083863b010a03ac96d4085802204d49694073866a005421c807302a234cc04241b580224b4a0a8d23102a230da039c1b528820cd421c839104ae04d491980eb00e506fe37787fe80e72c240398b10836b0cd421c83910f6207fc13186d90d2e1b7c8e2923323d614cc8234135826a0cd421c8391036a390c52482f9056e01ac03382cd066a10e41c8825105061e4c3488bc1002e1dd491985330f3106d609a81b5026a06fc19a843907160e4412c830105e60a1c38687990d7e12d42c7428786ae3922128c2630ede456437b92330a7a36448f541bf866a54b40dad4410b1904d621c8335002a04d473183d0826b04d421c8335002a054404682fd246606d41e9810d1cf616243488bf509f639da0dac335026a486c9ff4151a4620adc03381b4810b4acc0424135866a2e2a094c01104f9046600a82ed005a2b949349066810b0f4423083d880e30c7c0d9402d805a55fc00a92d4805b00b48dd876900e101ce0088755163631fc1c84071805a46ec039811900e21a6c128873880e301c408c802d00e646ec9cc90fb288101c60088119005a00243e38085163601cc8dd80710d3602e432694410c760ac439d81dd264101c603887388233004401680090f8e46ec0399233158604a4406841316361e9408c8b090d2a2c443778c72825300b48dd880d005a1cdc0398739056246ec21e80170a6e)) (q (ReplayFast.packedGroup 6 0x1f062ea904086ab00dc1aa47a18f9a1e823dfc7cd11f10a261448fe08f7b38cc79f47b99b4e06fa2e4c5c91b411e4e38787928f67009c72c47918e1a305a3c5c395125d145628a8b268f0b1f345ed447b805611ea3c0c02b144d085e01482168eff01ac94f4769a61208fa3b2d5d50959100e1ca84028c97427c5ab433b8676192a254c70109511cfe3498b868e6b1a5c9314731866a3f1a38ec089183d1c663468e7e866f0cdca4647178df6509a388c69327b51c2e6918cc8871f0e641c74705a5b6077237fc39f1a1d1be63b791968dbf183c61c41678676059a36cc6931e491ad634c926a8cdb204485c4667a35e1282320d033035d173688b81dc8b933b4411f42579c2a0542081c489210102fe024810304ae012405f438f820e0e3a0b1c5c9001102fe0b18709245a02fc783438f84ae48b41c787af1dc612c493187bf0b250e362e6800885f7041c5268b312baa094c939838d05f60c0c3d78ee308e21cfa275cbeb15410a4638d953910320a421c6c10707320e3212fc7af0d32097c34b84ea8c431a44349810c8ba71f3c3fb453583ce1eea28fc10724e513ae086839081230d9c04844d78f6a134e3778e2489970914454412b87ba4e8a008c0110255130e0088ffa897b00446ee44bb80222eaa223c011088d12de0088ed2895f00445a2448b8022331a240c011176d118600893e886c700441b1443d8022299a12dc01104b510ee0089056885300449e24417802252da205c0112ab1102600887908793004452c43bf802227aa1d7c011289d0eb600892dc87570044a1c43a780224d021c4c011263d0dee0088d7e86af0044868434d8022223a176c01119b90a3600883ac850700441d7427d80222a5a136c01115f909a600889e884b3004458a425180222b020fdc011104507760088b1a837f004457141af80222ab20d2c01114fd05860088b0e82a300445834119959e2f5c5664039802200540168afd16362b8c11f85e304fa3f9c587803915a64f148a6841b07c2306c29687610c3e1964314899b132a26844198a4d1abe237441e88b506c627ac22a917b076900e60088ae315fa3f9c587801504fa2c6c2f1823f005a00e400485590c4604640a889a71806239c67387dd0b6a2ab41ed813d065e367473a8e0b0ca2112c29e8b3082a3004457e80090c460ec465f87f71582104c19a8a2d07122ab208cc011047e046465f8fb48233004411f86230ab20ec42f189e90e3e26a44d38c0311ce339c3ee8d4904d216d455683db07e61d2c33d813d065e367437588931c1621dc0588a4d0292065c225403980222bf458d8ae30bc6005411f802d023250e43ee899517b20544526803925ba55a20a8c61f266214d4a6c87f705624bfc9cc8dd282330cbca7d81190a6a4a1208cd4fb065e00e462c876b2112046201cc1611d8e4dbc0a8803921121c2c5f6934a80734dbc0a890890e162fb49cc803882c30cbc62c94fb211205442e684ed228a447401c4151929a4bfa01ccc111c162fb401c8016823344cc0ae909b0071027e33482ef106502162d985b9034a45c200ac26d04b21da404f815103ba05443b4809f1bf202140b081fb04da09641288d4b002a49a41978b71005a534c00b880d21f6187c09e81af02322c244988c35037d07765b88ec71a960dac73e801682a31da404f8ec7069a37e41d8808502c209ac0fd826d04b20944016801505da1c7c0a881dd130a1ed43768dd505061bbc2218e148507094412c826d03f61da4016816104d6021404f8df9069a1c7c00a82ed076205440ee89851baa1ed43768ec7088638920eec01505da300c14181dd15f232645544283953a326455c41dd802a0bb460188c90fda1c7c0ee87dd0baa177c2ee8e0113b22a943a68fbf063201343db897105190776601801505da1fb438f83db07e24ca41fa83f3138a34043a5804d0f6e25c4146831705060772146c6ef0f6a260c5a4898b16fe23cc20e895b036f091471a8bd70a561d920a8c02d13da2bfc5848b1115862abc377867b06321ed44c28983131e252c46488e711e61a145a4883d06fa158420e813b07de28442cd85050a121abc106895b105221ec45c8481061a0e8c67b8148827715842ac8319042208344ad88b9190e072c0e68a12813f02140b081fb04da0964128802d002a0bb438f809f02a244bc09d89ed15aa2c245888ac323022abc1ee86ef0cf61ed410889851306083446f88f31692256c1da841d1f1504ee0db802d002a0bb4a0781f10baa2f4c46a88ed1336232c1468acf157a2aa47128cd7226e04ec679428d805a503c603912f0dde2b343be8abb1c2a4f6466b91430277031407981c3027506de57f8af715f207c4377906282a3094412c826d03f60584042809f04d600b400a82ed036e06fc4c28983131e252c6018b49107a0a1c3778c93051a05443a68acb124e2ae402683e1064222f4228841d06190a3612c825104da07ec0b08085013e005417681b7037e26144a58c03050e1bbc649867b131e20f44c18b4904d600b456a8ac323020c841b788f3083a09142ac895b15ca22e414695a7058f3a6caef415184b2094413681fb02c2021404f801505da06dc0df89851806175460d91af04b2094413681fb02c2021404f801505da06dc0df89851806175460d828d02a229c2146c16104b228ea143caf91622175481f41bf9a86) (ReplayFast.packedGroup 6 0x188c21187f9134e257447389a9094209643e582690b9e175c63b88270f6e06bc43e85d70cfa06ac2d3909500e301c444941ab80ea1cb414c895b074625b4449413f86961a840da81bf0042128413682f5047e188c12c87cb0e8a1d0c33e8269027e13743f989a9134e232c4ae872d0356173c2eb87e918ee1f941ed81af11660a7c18e81e3068d06ae250825909ba146c31187cb0fe6269c473895d0b6e1cb409e82950dbe483c27d83d70f5e4e642518daa827f0d2c0df8021094209b417a823f0c461a840da82590f961d143a182690766058471889af107a0ee42598c570476151c48889151066242c09f859f090a10940d580f704a112163e586231c6209a42598c570476151c4888833027e26bc19a848508260f240d580f318bd12ce0e581c70da512163118e31134e239c4d48d5b135e1f2c1348c570476151c48889011066109409f81ab0b6e03cc26f849f142a30ea1dcc2690b9e175c3f4874f07b614e442343b38d4206d401084a104da0bd411f82590e8a1d0c1d983b9090a0eb49308de8890b09b40e5823f0c461fe44d689af128a1974776826d047e188c0cb813f035603cc2c684b30b1d0ee61d9862304d21d3c42384250ff226b44a286568767188c13485cf0bae1fa43a783db108e10940e3913c86971a840da826d05ea08fc31182590f961d143a182690eb61d74390834b07660ee42db85cf0bae1fdc3f4874f135e0f6c423883d0a710ee6136862311ce1d8a1d9c721047e1d7413686230f9609a421289810dd6175c0e585b711ce250c4d380ba8697096439082f5047e1d74261875b0d4206d40df8021094209b431187cb0e8a1d0c134813d0696104c21283ad1846260441a81af116a1bac2eb81cb07de05b41d985b3126224d4465883d1a6e321a1d9c33504d2256c6f481df04be48c21a5c13d04da08fc31181bf0fee26a44d389ad135e232c4738945107a0d2c63b8ba50efe0e5e6ec8df08697188c13481af167a0d2c3a78e9307b61fa42e786568697188c0008b3d0e9e1edc423895b0a723f442d9402184da0bd411f86db05ea08fc20d83b104da188c35081b504b21f2c3a287430cfa09a446f88e7072e008439485b10696173c2d587e907b60ee2010c2f5047e106c136862304d209643a18745072e257447383b10d4206d43e5867d0e5a24b414d829d0b9e175c01083a30fd21d3c22d81450766211c242851b1d7e13f466f439791ce237c31187cb0eb61d743918721119a175c3a78847028a0e5c3d583bc869716d41a5916a8b631eac2d883bc925b1cb42d9829d0abe0082466c7cb0eb61d7439085b7028a050c369480788aa0a6c186478391ce237c68c81432a15121611f84a108361f2c3a287430cfa09b413481af063612143c188df076a4d5439185a922d51e0e11f84a10db609b2259c4b30c35121620d87cb090a1b6e4d390b2890b0c6c46f88e7076a4d5436d829d0abe26ca17ac6a1036a204417a81bf088f1f8c2238b5c85eb09640ad87d10d4206d440885650ab204a42778df92306121440288072ae6510403e82f51db61e5c38d82d0890b20448c18777288229721a5c4a1064e0d2a1d0c7d111ce0e8426f85b28743239c4799067064e26ca1c3c69b05ab04342c641c5887e1e0c1d0838681ff1a6434b832d072a03fc91681c485230b54552881905221dbcac442d585221dbc3298e810c810a4600a8291154e12140ad829110222aac3e881af15522a9c37789c50f6a26144c58983131e237c5bf8b49107a0b543d585591542482c3f184ef153e0f6c54e8759082a504c7028245076a11444ad829711720c3216ac1af15520a4455386ef0f6a2614555815b12f2204416a8df9153d0b561d884ef225d0a4655488cd09d60b5414888ff15411d6634182df0eb123fe5f58d8d20f10a46557940f035e2a7c00a8aab0d06056c3e885d9111e373c89786f3150a16641488a6c85ab13ac40c8a9f002a2aac341815b0fa219b45bb8c15153a321416a8aa10ab23e246238a8491f3239c3e891ed12f2234e19281b3010923363ec84ea913f17642ac9584913707bc55444eb954a06bc320859509d5223e2ac90b51e69220e18d943090ff1c0408f41c58d1a0712433c69904ba384212ac2550dc9217600a80ea90ab3a0c00b42ff94720bfc516483f83aa17e433747c78bee1f8237ed5d5149913c634d84f08ca30e4c37e41218de20482026c7c70099000618e8000810b1eac042464ba502274a144c71505111866348864a8b47168c30c461b8b46194230ac5a30c35184e2d186148037168c00d401d8b4600722e5c5a30c2513ee2d184fa89ef168c27b44fd8b4613f20b2c5a302c900262e580088b8b171400445c78b8e0022411d2ff001105560aa80088b7b16f400445fb8bf600222ffc5ff0011180e30180088b83170400445bf8b7e00220abc157001105760ae80088bfb17f400444e989d20022300c6010011191e32380088c6f18dc00446338c660022318c631001117e62fc80088bef17dc00445f58bea00222f9c5f3001113ce27980088c87190c00444f589ea0022276c4ed0011206e3eb802d1cd91f763eb802d0fb920563eb802d19cd1f0e3e1885c901f108459c412180160482406c39f196d00060008a3286db2e8c1b640858f4a02123f3c7cd10cd1f263e58a52805700ac51547c59f3a4f2208cc1190941))) (q (q (ReplayFast.packedGroup 6 0x6c06c43cfaaae382c1e744dd84a20c94191831706c203141af87ab047e1f2c1368269044e0b3c110827d2a7e036416d845b1052127c4d489211ab615e4354887f0963235c0b0449f8cd230a44234449862e101c1ff835f0892180403682cf2aae16fc5264449862e0d7c2b2861300d6041c5998b511471100e04483cf00dd00ae18b84a1047e1a8412c8413075a112401581af18ee0ffc1ca8e2b1846061c1af836125ae0f3c0fa8403011202e400e86008057109421184130f560c5c3e5826d04d20c7418f810723c60e4413e8239042612c43ad86270fe626a44d389211196257424f85e501a200ac2bc44b18426044c419843d108211f40128f6718c2058224fc7e50dd622cc412829f09b62e221a5c3ff1c56308c076836106ca0e4c96b4299801a1284000856504b20bd411f87cb0cfa0d2c0b084c30532104c1d683350252041c8f18a2d072209f40d782390de2084ca62895685330a6412880010962156c2ae82590cfa0bd411f800d0696058426183b30f961d1413490c31352269c6ad895d093e09f43788f9512ae31a441688af121a42845c4852319f1127e75b844900010a6600084b105ea08fc1a584c302c2003412c87cb0e8a1d0c13682990c4e1fec4d489a71abe25741b7823f04da189c2ad855d0986058412c87cb04d20914454882d0dd622bc2f290a1171214740e58c568533156c2ae867d07661f2c3a2826d04d20a6431487fb134e257424f8245105a2f5224fc7cb04da18a46b187fa85330ecc134897f26ce156c3e587430cfa30ec68886ab093e240c48388f511a220c42708299171221844b144b185ea08fc1a58161001a000412c87cb0e8a19f444989a9218608fc136825902c2130c6bd86270c5219f43e588f312aa224c4af83b30842108c4238835115a24141dc829f03ce002c24f8c3a8773211c47a87cb0cfa2e2467c800b08ca314c61d86f11c3d0ece13683a38c4615646bd415f98ee0cbc69a87b10c06180434b806d10461dfc0af93750a8e16321a5c485000109860d787cb04d21fd4614825f0eba12cc53286ea84bf1f2c33489810fe905065268547086a1dcc12f916c801b1a84000825905ea08fc3e581b50e8a1d0c33e826d04d20ee41d9861f0c4618a43138261035e0e8c20d8141119612c426e88470536224c33e855d0ab6003402c8827121e21f467c814b0696258a006c55b0aba19f41f28f41076a0834471800d12c2243c67c44dd919617843a784dd1e82083446844b191961f2c33e875d11263e6c2ae84b0828306bc12c87cb04d223844af8141076a167c1f28ede828306bc1d8825904d20a6c14e88470e9e0f941d3813d0282171c1c6843d0c02116ca1084f8874706bc136823f0c4e18a412c867d09860e8a2cfc3bd0e5a04f4268838c896309a4423843d0e9e08347a043a38f9636d420d83dd1352269c4498f9b11be157425883b484c308fc13686270c52188c1dc82590f9619f4134841b04c2058426190c31352269c4498f9b11be25742ae83a309630a6c14e843c87470ed467c83df1af9098611f841b04da188c31386290c3e1f2c3508d35074609442cf909f0962164c07982610eaa1fd44d48d5f19ad0986258845b04a219f475087350e0608e4130827d2aaa0b6c74e855d0879167e2c687b10d2e34d41b393ff26ea171c23086030c023afc655806c87470cb41d143b3800212141d94587818a39c22a3c6470c86005a26ec0d11242232c2bc86ad1e8104ae128842b076204ac75c44858aca11be43f8128876709643a1874505ea00041dc823f0f9619f4136826902c2130c1d98251225a10ac4d489a7135e45ac6ad88df107a12141a0895909ba11bc46888a9116e1bac1ef81cb100e0ed2237c29d08dd13763558e351405121612887cb0cfa44b44d48f9b119610ac8b589af0e8a1d0c13481af090a22a43d986eb07ca04fa242c67d053a0834237c24510c10ece17a8001076606bc136823f000a106c7d58eb703490ece1d8826d0766165c0d243b9863606bc1d883b906c511262b28128877315941d88129076728b417f84491c1a3d621d1c61f0f6234d416ac69705a90d2e46183bc847706e40b240018d4206d40df80010bfa05bc0d5c581047606ac2be423b8b8a4f0c00441ab8ac6365ca1585c682df17f401e413f835e35e412840218bfa09640388161004238c2038cde917961a6412f86970c86208c5e740218c3e122c2e3850f1a1a161a000c6a1036a06fc12c82f5047e1f2c3a2874304da09a4311802109420d2c09f82db00f2108c3fc89a9134e26b44d78d5f11ce251441e83a300e2005c00081cd1d7a08ec36f920f0fd2059c0b7810f1b221632000c2db002e08fc31184230ff2269c47381bf135e20f44ae89a91196128412c87cb0cfa069400083b918ee0ffc1978d13174a0b3c0374001834a12840df825904d20002038c26d047e188c21187f9134e239c4d7883d135a25144ae89a91abe232c25081bf0f9619f413483b3034a11bc000c485035e232c33e8001167a209c3db887d12b601c40d54485866a0ffc857446f834a06fc11f932d077231dc1ff832f1a26366471543b984a2188c13481af1de2000459e895b0f6d0ece03c826d04d2044c0e68ebd0a8a1b7c11d84a7241e1fa40b3827702df0944229845702de461c72742779bd2163c086846f1d4609dc02543a3847e) (ReplayFast.packedGroup 6 0x40c1d183351bd2326c34886211b46208c12f85c70c86151c1e4927e84bf326c6f4869110460cd431080c3001a0d6412f8e90820709f43f68251075a040a006c3351bd2326c0068e0b179e151c2539258855b1f843f1825f8c02483a0b8c2391265020613e825902c2130c3e5801b01020944215810384865414128408180421fb40008151000a101c1968b8b0125016e17383ca8043000417a810303ba00040a88113004206bc202812e804309b40e681130206077412c87cb0fda006c000815104d20d0417c84a102e226dc02d8e9308260eb40108335055a26a44d381610986232c4ae8683010233d431f408189fe097c7c8405b8206077417c84a104b200040a8805b04da07343e582690822020428385fd0c46315c261868d0dee473a0b8c2f9094209640008151020607741a0811311d62f6401090c302e100863f6826d04b2104c1d682ad02c255f42fe802124210be612c800102a2040c0ee826d039a1f2c00d905308360f7447688eb1a36237c5ec8161076a1a3469d86f70e461adc65787f9091e13e424541719ea2058202dc001003609643e5810300b606bc285826d039a07740a88269082205c431f82c9189626da0b8c5cf04da073408982590f961fb40b481710fd210e490784971a7616140b08d0d11b6419404e952b1a36104c1d683d924620be493b8356887306bc2509053083623b446f83a680b7142c0ee815104da016c250841b087205c40be8f62887309a421c82cb0c7d10e620d82690c7e261c1609120820700040a881030b9e0bd4089812e85eb05445f581a48207096400081510f96006c04c40df8e1e037a04ccfef1b76031459481af07563e0200dc00102a2026400d8fef165236ea040c3db07e21fa40ee401b8102040c00d81af0632094400082f502a110461f683ef0c7d0bd600284a105060ab417a8de88037020400d8128880727fc861401b8002054438784390036037e1158be70d661afa00dc00102a2100c21c81030fae08fc1368081034a073418b8259035e0eac18c831d063e094483c821f0452037c208806d1a76058468d841307a63c4400d800c81bf09a40b48bb3104a116c06f8153172d10e6250836306360abc0d7440382060204000815103ba026420184a106c60c6c0d7822b080a4fdc9218ebe880708fc02d81af0632094483c81a5035e1c3c13681cd04b208a45d287e907b6483c24b8d3b1b4a05844638d1b17b2104cabe802084cb208c061410384ca094418c81af00020544081822b06c602043878be70d7e1acc0944103800209941288319035e02040ad8151020604a217ac6212b350b7e0a881af04560e4c31a426581020c5c0008151013209940d7831b094201cc6f484390c420e2c6b0828284cb026418b800102a209946f38b290f6109960ad8103892a15f48878a31080a131c03585a2813304a4040c00102a202040df826502060c5c59888e5149a041c29e81af288210fc18d839109420be40398a491bd2483c24b8098855b1a346f44265810206fc18b800102a209441b18319035e050607387b10d66160a040c317000205442b2810302b605041288363063206bc37f8eef1cf6172c386814d1bf2013c130812506ce0cc4349808084c3163473d815b1002510432684fd04c20ab436c4261a216036496c80c302a601b47d68126809f4f8ca75804f053201a4858414184da05047d981ae8283050427781dc820708fc00081510502130c0b087a9062e1e9412c82610532187c3f989a91ab6099408183672216126c2538c3b05be094418c8243035e1bfc13e42df9d6e28e41c8800507921282081c28102c21a4424484a302061adc598827d0dda35a41284265850208e41328c3b0936442c34884891cde11da14cc80b0b19099611c86ed0e2a4b147fc826484c300040a886931c05097e14a920f07a107660d9817f90ee02120a6d1d9106d05063eb87ab0f5251dc18c84a100e6094200dc187027a173c000815104da01cc2d1823f1a76130c00d40939a7e024a097cfe1025100ae2618d94803f1cb426885c480371eac3d2862322221fca006d21b1045000614c800d0942000412c82f5047e1f2c35081b50e8a1d0c33e826d04d200ac00d8319063a0c7c128801f1352269c4d78d5b12ba20f40978343068a034406787b30a72114422987e50dd61e040d28981116644245cd86ed0e5a137c26d8465028212cc0b082df187504be2b282690252121475b8161145e09f200fc3410f9609a46f7866918521fdc12f84030eba12cc31186eb10f2178413080d107de05340bf88ec803709643a187450d4206d417a8001001a0a640158565094208fc0d78c7703b2006c0948d05018a31dc2e787ab0aca1a841368395073e04bc128827d06460c94224801f199612c44d490c3197e057c0b044b19242356c2bc86a911ae058438090fe88930314136826901b2116c4148403135224846ad85790d52121425844038f9637bc3ae849e803712840d783ff0aca0c5c12c823f0f96100c1e7801b080f0e54094401b8036061c09e85cf047e09b4128840700da18043119115197d101e11384068037061c00d82210c0201b2203c1870d421594118806b0c2616fc711882283b3003425086a1036a31dc2e783ff04b21d0c3a282f500020a640158565062e0d7c1b08407080607641e780ed089213740368601003a)) (q (ReplayFast.packedGroup 6 0x58437b86e487470cbc0ad83ad047e094413483d100de0f5c996873f1046116c00193d102c21bdc6d8846b2b9d07d6000808705ea0d840da832f02b60b340fa83d100de0f5c996873f05b3055c411806d09d21554246851883eb0b34000808705ea0d840da832f052a0b647c68db103ea0f3c0ab956510450b6617a815b03ba0eb412c823f0f960b040df825104d20e8a166c001010e0bd41b081dd02b606d419783ad04b208fc3e582c1037e094413482cd045a0b647c6829507470584261868327a2430c02e8323064a26a44d383f5124225745d985790e5a242441284db21ad0d862fb8c7685eb021c17a81dd0607481400042cd859a0c3ca9f42f585ea08fc16081bf0bb2096407585590fa2021c1d88269075a0c0c26187211b6211e41b08bb31a920fd44cd9143124205cc2bc43618eba1f444c087c90c5a559a181c3ad047e17643a485590fa20944134830300ba37bc0b083f51352269c6d88bb31242357c47391ed08f221dc2bc870703664382181c23f0e92094413483ad00ba37bc1fa89a7176621dc47c42f5810e1f64000429b814e15e210cc58b040311c468f41f78ab23e6c449868b0e4e1c944d9820083c323844d4829a810f07dc0d782510942105416081bf04b2021c0da81dd0d4200c447689a703c2056c2ac803111aa1d2435083dd04a210541348ba104721be40b083bf0d0609143e98883118e034410c8d5283c307741288269047e0b1486188cb1129021e000881f0f8e12840fb81af07ba094420a83631f3a0b040df825904d2156417a808702c21a0c25b84810a76220c44980452aaa255446380c501a223840798247048a361c1d383b5040e0b2409e872303c21d0c35587b30dd61b3424e883283c305443878cbb0d721ebc34880c2810f0bd413582c1037e156425081f7035e0f74128841506c63e74000825904d21b048cf823f010e3bec3e988932aaa269c46388e11b0e0ed416481e10e860a6a043c4a103ee06bc1ee8251082a0d8c7ce825908761c9c7c683b5040e021c47042f5858206fc2ac84a103ee06bc1ee8251082a0d8c7ce825904fa0bd417c81611f1a081c6c388c711ba328c3e942f98d063e2217ac27d037e156425083dd1f3a09440a8843b22e907de00081f720f606d214dc3b7076a05140a1872305361bac3fd862b106507de12884a1082a0d8c7ce82c1037e000412c826903ee3e340b082f50d0609f43878be720f632ec35f87af0d22077423c83e105f2056c40c938f0bb2156442584811126187c48e88e1101220142bc83b7102e161a17cc1dd07c209640b08683082a08fc26190c319b6223c4d385cf11be18c41db813d0b8d07de115827d09423e7416081bf04b20bd40fb909f1a790bd6128841502c20efc3418f891abe15644d4815b218608fa173c6310b19086610c88991435058e6cb8162858300041608c8503690b0647f8000856f3b8c25d942c81032cc4251905480431fa4ac885848037165c1364001804208fc000800f0036020204ccb23091e427c59191290a2e168c9bc8187044a0242040c15b02a209643e8815b04da02040ee85d5013108be1b0836504560a32040c811088d003e12c808102c21a0c010823f02b61f440008151037e156411781dd10222d745bb81930c2613bc6fc82510942383c7c4827d0e1e003a117c0010036008411f8081045e054438681af04b2008411f815b0102006c0008151056e0b0409482dfa7c61e2a160c1af02a22fc430c82de856f1d2413681bf0ab2058434187d104d222fc479888f118223541ed83e107ea12845d9832f056e32e409442b784a206fc2e885590fa209a413e82430a86107420f883314964332117c15b037e09640b086830fa20fc44474081800205447a8814a804300040a88021029602020fbc68d0dee27f435b414b850204a2081c6b90d6e264c65485170fbe184c0338187045e07dc1eb4081804206fc3f6801b00020544136825902c2130c04081030296071c0ee81fb0bc61c3c15b83110f2e0b0418183db00ba0eb428f8128856f09b40df87ed098609640b081510206071c0ee82f50e1e178c0fd8e8906260adc17383db00ba104c1d6833523c604a217ac1510e1e32ea173c7ed05ce01742098d8507590b9e0a883ab065e08ac9fb953e85831c3c3cf8e890f2e0c0c17e83d507a2055c3d78cd50f25071e34187cb055a1c3c65d81c70c3e151c7188311134e257416082e70c0618043ef806d04520a8c05e42e78fd2002490784d11cde143439693990f320a5418183d8858316fc41187e90d22396c90741c78e1e32ec0e3815710461a4473786b70f26145c2e241c78e1e171c1c686030c0239bc27c8ecd0a5e01b20a5c001003600840408103098605840df8259038e1284128826b0d061f2c3f6815104da09a41738db50fae26a44d389af1f36224c46f895d107a052c1ed83dd05960f7c3f481af0c061804115806d017a18fc14a8f90829710ac3e5814a838f1284000815100360084040810304d609640b0868309861fb40df87cb04da09a46da841b1352269c4d78f9b1126237c41e82e70fae052c1ed83dd27ca06ba0a5c55d076a0edc14d82c1053a22a441688b512ca21ec186875308aa01540e3814a85cf07742f1842884bf2db461d410384b205841d981be8103130c0b08021037e09643e5801b0002054413680810942) (q (ReplayFast.packedGroup 6 0x9a400f872d11660b943f2807b07ea2eea0b8c259010e016c0468161036a0004610802d03ba1d241668a4d034a08fc26181d100f2356c341826902e2269c4d78c0312ba20f46a48bb311562db461d801f03bf077c629401fa142007a0efc3e108360a8c13e826f08a105c612c8db50fea1fcc25084130a520cd40b88c3a80f31d1c3a4868304d2257c4cd89a903c235246da87f50fe6146c03c852517661284491872d11560a54850829f0b8e1cc461d81df03da0f6c4aa882311921a446728837035d074652681a503a236a442a41d183ba08fc2ec94170e8e1d24016868304d20b6c0e8862b054e1b5412f41d183ba17642ac823f005a0da41348e311af6105c4d489a707e2356c47385b320ce074419542cd98420774016816106d20964134861f0c765754318823f098638c44d489a71ab6300c47388ff037e12dc2ac85d913ee10a483385b3086a0cacab681e905e20bf497386ed0cc90b06188879685471c3c6da89a9134e356c0188c3b035e08e45f88de719765282112c8230b8d07d65268da9249a19c20dac001036a016c6104163896a36c2046c0871a46000202dc00100b6207c0b180870116000431c816280b700040b1854f010e06d402d808d0ee21a3437b88fb0f32328418a41d183d2097a02dc25902c21a0c0e8823f098607743a38749036a00040b1854f0a36173c043865304d223fc0df842903c2016c09682250756105c02e842503e908961fd800c80b7173c21481bf0e1a08fc3e5851b011a07142ac889300b61e4418a87990a7e1334262804b092607de1ca94ea80b7077411f94170f9606bc1d590d3063e0c7420b805d133a18b4211896100b610f426f872c83eb108c49f408b811632cc08381d683c3266c4d4840283a300040b1854f011a021c0ad88190cda1dd40da8f6b0f2a1c3c1bf864b0389058e2e780870002058c330865f03a217cc3038605238206d427d81dd0c3e096431d95d50c7a08fc18782250f361e7c0b084c305fa0c0437686831c6226a44d38d5b18061b34869849b035e29042c786d90219074600081630cbe198430f85cf04b209a40df86310c76575431e87d10ab208fc0f0860d05720c3c3cd879f0eaa53b40b086830e1a05443a181d083c3378c11f808704b206d40ee822502c2130c7188429134e55b417e92a283a30c0c250841b0742458a0e2c06b00ce18520b1c163037e173c043800104b209a40e281b502a219b440f85f70e861d1411f87d1240a41ec3f184a1035e0f6c20d831b03ee07820e2c087000207140e88d23103e19b43c3883883a3021c0008089149a207c0eb41c5810e058c0df85cf0002096401681dd054604b40e28017044a0b6c0fa8161047e130c21483c90b1a041c0d281d105fa0bc42c5849b0e1a0b04335879683a309a45b681d085830b6c0df82690e1a074417e94f683a3505c34185590e8e1d240e88c3b054e55043f942a78e9218ac316807b106622cc5d990a107ea352406681c9133a267c42c89610b5e1cb20e8c55912aa1b54315956c838b00040438163054604b40ee85cf04b2022408781c503a2185428b82a7103210fc40442a782c2077412c823f098610a419a83c907220e2c11c82a71396266c6ad8e5318750a9e1ed83ab1c820e4c0f986bc83a3065c2e7826902d207440c38bb303820f2422084a1047e2604a0b41c5810e043c0cb8163000207742e7825904d20a9c0b481d1030e2ecc0e0841307920714250823f07c2260402e42a78dee1a34151812d27ba1852151c5cf0ca601ac0338615149a06946d4815b047e01ac0ee81bf04b2005c16d822502c2130c3418429066a0f2415183d107b60b5c88e8d9500ba272c0d784251336033c49f89211196356c1a487ab0a521b343228578844b1a34112416382c60002112c6f704f107d621f846282c7181c47f81b4825b17d42fc806c810f094409682f502b60eb412c823f010e0b040df800102c648140ee4163835e0c643e582690e921d1c1d582c5128e07e44658f9b12e6034450b412d85ea056c1d68259047e1f2c04382c1037e09440008269065e0d840da81dd025a173c2fa85f9223a01b41168f8d06ca058426180c500ba0b341fa87ab1766132ca82412d8002021c17a8361036a056c0ee832f075a096411f87cb058206fc1288269025a18c469e85c70b8a058426190c31352269c6ad8c031a922ecc45481df1c6a208c3768e6e825b000404382f506c206d41978163025a03141b28331045a0b641e7416384b2000404382f506c207743a481b502b60cbc1d6823f07620b040df825104d20f6c88e855503ea08946d8910f0a32058c0b084c309d24f4402e8823064617b41ec85c7176630ac45582db053d08960ad83ad047e0964287848d0012208c11286d927c63e3411c86ed02c2130c6ae41f5a23a15540ad823f052a0f1c0b1850f0011058e12c87cb1b6214640b084c309a21a0ca4a90c2825b000404382f506c207740da815b075a096411f87cb058206fc128826903ea17b450d83a3052a058c6d8816109861a0c9e890c30006269c22d895d025a1cb4268800882c709641b081dd02b60e8c19783ad076604b47058d9d265a30ac0b1412d865e0f340ab882302ba1a4c112833128ea390c153931106be04b4036854b0c6619ba1d9c15b047e0944134845b0d2211b4235800317ce00249e88ea702ba) (ReplayFast.packedGroup 6 0x232c61a883d06921ed422986ef023a2be443f8a7680bf1f3430f8623167e500c57b8acb154a059457c86ef0cf61ed44c288df11e616b49aa4051806e00f42fe81ab0b02031402887a50f9e3f9c54f8acd0fd22b3c1ed8b2e80a3017c30f85fd0b0200f402889a9119630d401b8c850f6a03142fe857d090e00f40d580b30b3602f46d98acd14e241f437780db15121ad456740bd954e1bbc7f38aa880a3151c30f85fd0afa121c2c081ab0fee3ae4209924b040a0144827858924ee0ada059cacb154a0594138902c80bf17f42c0803d006e171c9958f591a1901465b78ee309ea0e8a01ecc850fae017c01b8c85007a054413686df241e014405987cd0c463f9c0b083bd0fd20aac0b3816f1352269c4d78d5f107a02f439883c118bd02f615c867b04da188c3e681af04d20eb4128831914d23bc420e9595017a091413e86ed12b6110c45c89b5034905be3fb87f308261d543714051800200f664286df241e06e402889a9186a1ed42cd86ed007a1ef434c82750d2a05ba01ecc850f6a1bb40ed803d09ae29e201ec03d02ce110a0b7c7bd175a2cfc34b86990f5e06f41b3895326d501460b781b90c461b7c90787cd17f61fcc20987550dc61b7c907803704ee0cd46f483d10406014403382750d3e557465a427584ea2eb213bc6df1a4237c45d68e810d2e254c9a941b982de00dc6428af7037209dc4d48d5f186a1ed483e86ef151e2be435a8df1175a1a5c079810d25f109de30f86df241e1f3464287f703fe104c19a8de907a239d4101861b094e14cc59882768373321457b86df241e05bc59f8af90dde1ed44c58b7f037248241de82ab062a1dac3c4878f00de549c9cc431585561b7c8c8873b0d363a0c27b41b995ee2be4377941d15f502ce2fe87e9035a483a052c6230942106c0d783dd0f9a3ae412881b91c7626a44d389af1eae357c3c1883d014a0f1c7cf80b284e709cc3d8423b9bd21a6411d40bd9eb6360413e8207017908ee6f48bcb0d2e10d421b810d249e164a02fc23f01f6017a0ffcc97157106e609f82511b7e231a0d6c4ed001205ae18a815d0ed50596580841b159500de208816b0372039c01b815b0fd22e943078583090e352c68484f727bd00de0dc803702d6039c1b28d290fd217f45d286110c1e08842c183cf090e0d9c061823b02ca16440d684b883731fa40b584030fd210145d281b902d61fa45f280e10d360d543d841b986aa107a0b5d28703fe1f5c0b5811301ce34a401b8cd91902344c26a92d7040e1fa42fe8ba50442160c23c848703720d9c5d691f508621104585805f256e2d2c0774441a3ea4b0c5fd8c6b261506e62098e2b1f8505ae0b58cd909aa11042fe8ba50b06121c84f8365083e0884086858f0b1a030c25381b90c3511060b5858087031bbc58542098012158c2e3416b83fe336426a80e90dbe01b41048c630fd20e5c0ed898317b20cb42fe87d70f620e0421d816a8413336426a87e90bfa07fc2208209072e10ec4d48c350f6a134c12b444181d21b7c036832f02ce484c4a4837b01c21c6c25195270a9a005c73a858a8877105c9d68afa88731e943d585b8879f0cbc73982ab0efe01bc996801d09ee0f3a1c0c32d0c2217f40b3921301c20d7c239858b0b1e36441c0801d1b39107e1b28221083d10c657d8b0117c2067455c441f86ca089c23044178c461f120ffc1ff08231b7c75f41ff83fe34a400087e908072f942fe8611012f0cb475293cb249604342538097018608ec2c64263981a01b212dcea527960d920ffc001243e0944642928704da08fc0ff80e72252173c2fe8ba50fbe353c3e68cbf0c4609f44d489a71abe239c12d84a1077e1a543b38739059e0dec380833284b70cbc155877f276604f4131873a83ff4a1c1d6823f00023214136840304a209a40d281cd082217f45d287cd197e188c15c89a9134e26bc6af883d08ae3f9c0b0841706c6096c65686851c9e34e42b0824503fd105e5f2921f0fbe2e94197803306f6484c230441184a231dc31787e906c612841ed87cf130e23b447588df17b20edc65f813d09da0022203ce210b19100e20280010fd220846068ebe879f1dac39d43cd868208fc5c2834f1a6e55c418c820715360cec56243cb8f9a188c7a343c78e0e03521dec06d174a33ac2c043b38eee20443cb405b9fc21c4c02d43a3890e33821d0c827126d0dfe27985c486c319e4176873885171c6c14543538f5e1a7434d8eca865713b439e429d91be33142ee85610b521edc416829d07790c561878ec710450c3e27a8540860710c43b082470d750bd6018917885e31ebc34d882307ad0b964ad903b10590b66aea952529a10b3640d85e91b1d07b634a877b03d90a7e14f8736854f3b1c151869b29a10a8e39b9191053f13b40364101abaa297201fc101007e163212fc0490e2a133a0f6c4f30e6d078603681570b8d077e27986330b89074627685c482e3055c004408d958601cc56a40878bee171203cc22b07264d6200fc7151976163c3108e2702190006043800100b606d447f81bf003e20646d4939106a6153c21f401f811a08fc2618001010e016c0da8c2104b207743a482cd149a06943a3802d02c2074403c8d5b02e2097c13481e112c2007c1f0841b1b6a282c4d781af107a077c24d925917ce09f45dd8a2283c326744d589ff0fe9007e2e284d10d06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8642fb414784a241ec0d783190e3e00640df8151052e058433d92050942021c1ee82050ab2224c3d69579008a304c29d88e117d2091c1d383b51ace051c07c905d116221c2160c0370001036e3ad884c806f006401b907b05ba081410c80db15ce2c4c5588b0b0ab2481456b87d51906051454d4219a0f6207c902868f0fc61f8410c8e0f0582183206dc2dd040a1f3401b907b0e3e207c00c92051f8644bc06d82e115762ad455e867b0785036e47589830f72076c3da8599060a036c17cca2528190b863e68bd9169203d49998c290f0a521c8eb836f106a091436586c90d8e2ed41b642dd806e0a5e3b386950e72086640f87e10bde1f8a07acbd916921e1402fc9e713e500de00c92051f863e7401b820501ea2b9c5628b1915ae2c4c2ac832105f21a0c44887ad1536555402288c7118609140a286a120f62ac41ee8cef00be339444183b5173e0a5c170886c828b0064573881f0b32155c38d8a831ada0124251880d099e1264665946481eb00dc10292051f3a3f0c00c80f5156a2afc55e85590d06430c4d4889320f644ba07ac34b006e08149028f9d1f86207c329801920f644bc07a87b50dda05142ac88a52a0a4ccc4d488cb112619e436286b9139e2b3a0a2cf9d13a22b845638adf154225f49bd83dd1ef22e74a8289a91a36050c0a28147048a0b9444540f59f3a3f0c4c2898305ba03d44648bd90cf21c3c99986b929463d348ca40f59f3a3f0c4c2898304322f645a487a90f0a4ccc61491d706de279ca518bf3007607ac41a8ec901ea1a24416434b806e48147e1834b15762afc55e86ef1b86430a1a5c037040a481400c907b225e4b0c7ce8fc304321ee43da85990ab20c1406d88f311223bc41ee88d5134e231c315862d06924ccc064884c84333e747e1898513062f649bd93330ab2259ca514037a40a3e747e1881f003200dc10c8ae7158a2c6456b855906aa0d2c58543558cfa0114aaa80f304721c042558c3d0c7a1b9210cc81f04320d2e37b83158d1a32a46d84219806e006483d870b225e3e7410c834b11921ed43768f9d062a15642cc88f30cf232bc1aa8a7909565134a0543558cfa1a947af8ad0869744bc500431595ba41f45458b3f08ea020a10ccf9d13062f646988eb8806f207c83d85f70c6200dca328218860b463c55342dd8f9a26144c18bd926f61fd42ac94ad23290b0616b91c90e7a450427b42778d2a1d9c40f9105232218343f5920f0aaa53d4381862484eb057431b85c6840b17dc61042038c6229320dec049189d06e619a91e3086a1bf20d5c7cd0f6a3d1c4c2898b130618ac316897916fe2f6418e8d11290e387a0b7c63124ea37a205cc551092602e20b3ca8905f629c2077c0ef14f504ee3e6862b0a4616ca098c6310b1504568fd810c81df0bec54940d384262ef205ec2691296232484987a310ae319421e40b989da1462041c4ab0106575459f40b389562cfc35a87090c7a5754a92858f01064e649ff810d05fa04c41ec4021865e0082052c1550b8d021e3e7860a806f18c40434021945a0d2a00cc0191e9e0004010801916ba2ddc5d282d720f1008600c8c85006e029424a8beb20f200841828005137d029600c80371b762fac83c87af1fde1b7c6b089931655020618e8b0480bf1f540a293d6807b127426c8884803300f400c8051802a000200cc03d002a00f4277803d0aca321401b815b0522014400c805f25862b341ee8b0315ee27743be807d11da261422887b504ae0c1c37683b31a1101f61ee831b0faa232446f868511e633bc1a49355076a15840a181e30b3620bc434867280330064277803c803300f400a8051006e44bc02f8c85007a0a440ad85652586006403e80a5130a23245e48080814b1ed40ed84d70dda2044684877705810206464837d02b6157c2b08565131e20f404083dd19de27bc1a4820d12b620bc45c8869190e072c63e4081931e20f4464837d15662b3c377815b0abe20443f183db0422084c09d407da5863e740ad88f3112223b44c288c70f6a2f243778811159e2c3455e9423080e0f74679861f0cb6212a00ccf9d13b22b2c57d8ab915f2249c1ee86ef170a08443da820d130a260c4c788df11e633145a4883d26aa1584412801919e6050c43181150ce5017e01e881118121dbc62e957300fa3b6a028d20b007b00f40288b0b006e55c45588ad707ba3214077898511920d24062823f19de08341be935104d62c044f885810bfa1f54069887f2631014601e8c85006e159402881af02a2128413687cf0836017c31187f7135226bc465883d13de414c13e81a51d6e029202fc03700a206bc01e84a108361f3c2fe8581018a017c30f87f71352232c6d9405f8bfa15f4243858103561b7c2e3813d0172185ca348f7880a300dc642803d00a2017c05e87cd0aca02cc04089a9134e26bc4658c3511be20f45e487b50b36036c18d841b07ba33bc9aa940d06920ed40f1814705ba408443188ab104a331482e40db959a29c483e86ef151207bc5674081806e321401e805100be02cc3e687f70fe63ae481693b10eaa036c20b8acf0dde413c3da89851296166c5388eb7010230fc9a192a682cb126c1d240db975a2cfc2558f6724c2043c6928ced0c360434025925e817b2a9c54f8c33000a26a461a87b50c821bbc44d40b3a8062bdc5658aa502ca0f7481689a9135e) (ReplayFast.packedGroup 6 0x427c75f862f0c0616f42e0829f05460aa416782a5088a0d9400b80d9254201040e0400f806e00640078021006e0064077807d02524aac9ce8135020e0a040b38595151e2f8457c90730de6262ca1e8b7f0c3e394c629416795b62a2c4be8adf0de60f2a03ec0ef004200dc00c812925564e74140819d13a22b6c56f92e5156a057c0b38b810842269c545807d0dfe2a820cec7cd0b2a156455c8be115f210840ce87f50d061bcc4d48a8f11261bfc18c84ea82cf4aac3e6812905024e744e88adb12fa2b7c9728ab502be188c0ce86f3084226a44d389af1516232c6af895d107a1bfc2758a6906323bc459e82c3048a15845da81b3115e52aa0afcadb197e2ad2077c021006e0064094870d0502057c09a82df01de0014333415f803200dc955939d0f960084094828102be199c7e181670b2a2ae457c8ca5170209c454786ff1549059e56f8ab505822e0437f8a8a82bf008401b801902520a040af859515722f8457c819d038e1bcc547415f804200dc00c8129050225f456f8ab5033a071c0a2c6f31515048e0e688b5058d03be82283351bd21a44310882301de08942a3843524fd03be15687df0019021e3d78e272731008601b8019001e00dc00c8021255501c60af803f85fe151a010c03700324c4c09180370032008401f87cd00e2165409180370032008401f87cd00e2166483e8145010d01c683e8adb00e22a2c07781351569048e01f8037004200649ce803713062f6471881230b2a2be43e6803713062f6464b80190475048e4c18bd9006e1f347188c9700322b7c0fa8ab4807f00fc0108037003201c40918019006e008401f807113062f642ca8afb1c622be2091c595010d01c65708add15be25f4377943c807f00fc2ca803f004200645708add0f9603bc55a8071135230d42cd907d14e60e3c545407180322b843e5902d0fee2b1c209807081df325c4d48c350b3641f453981ef151500fe00c8037004207d45aa8adb03fe26a461a85990f6a059c53b4021806e006407787cd0c4618ac3168afb15b62bdc2ac803f15f22f843778431033a021c4c2898b130625e45bf8bd9062e4b9c861843b290e08e40f484131c3e0e44010836c810f2bdc57c86ef20fa021a01fc0ef0c4600dc00c8adb15f6187c091803f047707d455c403f884237bc4d48c35007d048e3118af70c5a18ac3e6875d106220d448381f515721b0456d89d90246166483e814594ee07bc54741238ab219f44c2898d11e6000c23e84df09062212077c0ef024618a4313861f003216545708add15be25f41a5914f0dde0ec40ce87b5156a26144c5814512ba2dfc211874500f60f141dc4145828a166c7c1420580f612cc45e82c682bf28e4083823912de164a077c1230c3e03bc2ca815e83eb3d9c094415f806e006457081f50f96260c5ec87f508422ad40a3ca4d025103be091861f006e00643f880ef0b2a07d44c7814702be20f45639363071e422a0afc23b028f260c5a48dd7067103be00c815f01de16545638ab5028e07d62cd87b514e6059e376811e828f260c5a48dd72061048e30f803715f62bdc0918af90dde05142128423127e14a49cf87b4828b1bbc5b69518824700dc00c8122807f16643da8a770dda00fa091cadb10fe2f1a077cd35065a0b543d8408b8c020742043c431026a2a3a01bc019103e00dc045823f037e03bc0a2907b02a206bc14b81610cf64814250808706360f74091855919061eb413e8be905f633940d240ef8002022e01b881f0032022c83d814501de2c2c5738ab10b32348c9028a8316262b5c09182fb0ab21f546418a9a824717dc31881f50fd503be01b808b0246051c2cc814502ce076c13587b501de0bec3778a7882cf00dc0458123028e481410280870b32051483d871f103e26144c58983131e30d446488df16fe2f6441e87850432521c5e18847115a0bdc0b3841b04ed059e4648bc91296021c2cc8acd0fc61bbc33d816707b606ac10982f998ca1b3a17bc0870ca62a7ca4b841b0aae1d5492b840084ef0c6c1ee905f19dd08669fd8acf155227cc3fa82e32819051e14b808a8247051483d871f00322a8456e814715be2cec37787b5130a260c4c788c911be2f6441e8122828f00640a28add20f62a8413b94f306ee2b1a0a2c81f0431048e9028087158e106c18d83dd19de40b477d8e9b26aa0ed41a4820d015616b40b687ba811700dc40f801901162b9c0a285991a46048c5414145811600645738b0b028e2c4c9028f9d15ae41ec5588145153641b42b48c828357232425f88f28247155c3868839020e1e7cabb8cb31d89022e40f81230f8e00dc18a920505f241ec2ac88a503561bb42ab88390f3e55dc17b80172baa022a0d5c7b5130a262c4c18b7f17b236d41b48ad1159e2a7ca5190c312f234442098317047206ac1c8836d820e004217cc123062a481440f8019158e2b7c4be841b293a26a44d78c35107a41cc545907b05f22a8218ac6f7103e0c52091d205040a051c01b801920f60d2c09191f50b320d5437786b114f10d563588a7a82471564961859902461ed44c2835515563bec56843558eae262c4c18b7f17b2314c6da849b166229c2091cb0d15522b3c09187b486972b7456f897d0dde370ca4e42dd8dde5462160cf9d158e2a844be841b04e252720a3cd23006f207c01b823f075a0b040a382198fc2)) (q (ReplayFast.packedGroup 6 0x3e7778003803200dc00780210006006c043826d047e06fc0d786230b2e06940838fe71d6e0584002827d09420cd4045807d02a1022e1348213011626a44d388731779022e37882130f9a3b842ac87850fee2f0c3d087bf082602f442083911146009445340878036000c010800f006e006495581351fce00143338335010e01f6347870d020601f2043c7cd0252041c09a932323ea076c4c2898b1306252c60c8bd919261e14043862317f616541e582ef08262a8456e8a8b15be1d7c41a8391108a08e40129002810f252c56d8aa515ee2a3c0698af880fb1fa43478e1b241d006e001832d006e00640948135072a041c7b3959b0f61000e01080370032006c001826904da08fc0df8251035e188c2e88cbf0f9a156418c85971eae3bc44d38cad03d6239c2d9906708ce02b40d0882f007f21c407c4003806e0064955801b001e000c3478021006e006409493231b0613ac140870d1c36108418c8c890d6e081c244803f0b2a2be45a68a8f19761e4c06b81bd031606343f4403f863210843e689d115b6057c56f8cad1352269c4d7868526360914465883d197631ec59e80a30a06035200dc01b001e000c1d8803e8037003c001868f006e006409486670e1a47440438c7707c6079435b9435056612240c380908007008400780370032006c00187d500fa09b411f81bf02a2094431185d121661564779808b134d01f6a0c92ab07621c7c6c18fe7064201f46e082e11305006e00d826d047e06fc0a88251035e32fc31185d10f9a15644d38ef10117239c33c82ed22c1006e95587cd0036360c7f3808b192d006e38f862315b62bdc55c8aa50ab20c6400d8fe71b81006e21087cd130a260c479867b01e9000e010800f006e0064001826d047e06fc12884a10c4617443e68559197e0ffc19789a711ce16d400d813d034a308c6138e0b1856112c0dd859109463b5a001c0370032199c01b80192556000c0078021006e00647dd8041011726a461a8dd480831f340af859503fd000e01b80192556003c1a08021006e00643e686230c5618b44ec8adb15ee2ae42ac84211f762be4377867b0f6a0c0c4c28983131e211c41a894b011e23cc5a4883d112e21bc001847d26461abc07c8e9b230a0dd2010c00f0042010464781710d1e3b8c18784f50eda1cf44bb89c719121e243f14041801e00843478037011600fc02081af047e094425083dd016a1c3c65d8c890d6e386c103822909121e4c6b38155118e06745ec8c54808300640078021011600fc01b8041000a1c3c6448cbb04521a3c35b84891c361e4c0aa819d0c3e3f0c95587cf1ae609c42754041806e0064333403f8e1a1392010c00f006e006407781bf02a2008401f81af025605c425083dd063608fc20d87cf008205842e9867b0356269a095c0ef006e09b411f800f004205c4250841b003206fc01f81af1f563fe40d2404182e207a4250403f81de003c010823f02e2128420d803704da01042e989af107a04ac30087e907b6261c0d2803f03e904ae077800f00423be40b88037065a00640df8ebf0c5e180c00d806d034a318c08383952b360d7c5dc84f512ed0106196861f0f623aac1c3402181de054400c81bf047e003c38f83ad04a200840d783190082022c25087cf07ba174c09589a9134e26bc14a88cb11be20f41b08d871e5e0b0c52a808f2691022e00781c7001e05ac9078c270272022c61582b105e23baa045d20f07aa0aac0b387e8808303bc1288021035e0c641d68151003206fc11f803704da09a4007861f0c4e18a4020808b02c219ec09c84a10f9e12f41ee81ed11c223bc4d483b508a236d417482bb148e22ea09cc16b241e06741c682ab09ea4632045cfe7001d010630f808a804303bc11f800f008212843e781510042058433d836304a20eb400c81bf006e09a409482050fee3bcc4d489af1abe20f488c90312826107412280f304fa23441cf8049116e04e40e182c6840b03bc01b826d003206fc094823f001e010425087cf02a200840b0867b06c609441d682690c3e19643138629011607b475f862f11de180c22b806d060e302c14c41ed9abe224c4bf911881df07b42ca80ee83eb18040fa40ef801e03bc0b8803700322b2c0948135000a00fc52641f5811618ba0f6c00f01de05c401b8019158e07a40948135000a3aac3c541e9a9e63be4002417182d605c40e3c601035905c63318335241e0f4c1eb84370556005c03684f30c0605c20cec08b0b8e059e301806c81df003c01b801925563f9c6c1842102ce199c03e87cf0642165457b8af90dde1ed418180ef1305059e00c80371b064aac210800f006e00647f392ab033a16545aa8af715f2059c3778dc2833b00dc007804102d600647f392ab264604a44e88adb15ba2ad456f87b9154226144c1898f063223245ec8b49107a10741b88b5906fa06743fc87550ebe0c3c76393990146024442682a70a72151c1ed8e0a833b263c41e861f0c4e18a4091882b09fe166c438920f01f20e3461384f50145059e3fa87f70eaa187c1878ec7044a180c300806d0546483c15582f08247189c314820481df2f645a48f0e80fb2b6c55a8adf0f7210844c28983131e2f645a4883d158e52743e78a61282610b4846852d007620cc091404182d60ffc63b95570c061804a494021801e00dc3b3869503da1cdc187873909da) (ReplayFast.packedGroup 6 0x2eb407282550a8d0186293800300c21c0c01b8083023e1c12041c7030aae54a435a85210105018603080d28257014c107830b16ca0d3c22c831f039e222406a40d38006149c584406180c2000c58f87411fce2c6205dc7850f9226042118e9680c3149c001802d01a600dc2b289ed0b9a2a649d487b506f226144c58983131a263c1d8894b1192239c60c8bd9128a20f43c2812b00c2055405481cb0272188c05d406180063a6c0309448825700b402a85090a16141435791270f4e1a0433f90e10b7221ec053882c80c3000c54c85cd05721d1474d90dd046e2c5c209823908fe1a543b380611cba0d5a054c003005a1ed44c18bd90f0a263c41e898511ce23244a589ed025605541f78fbf1a6e0d1c35780a902da05cc3d5831d0872114c2da845f084618ac5b04155800600b43c289ed14221bac4c0947d0f9104ae00189ed027204aa09ec7011b1504e60bd817d069d04ae1d085f081a7000c2938aae81770bbc05d40cf805a44ea043c02d1d0900de0018087006e00e400040bd9fce0002043c003006e02f45508add15ca021c001802d15ca2b6c4e880cf15be1bbc3da89851316260c6018b7f17b21d3440d8d270cd22122067c00315ca3f9c71c40bd806e4c04001802d006e3f54094859515fe0fc405e8b0102b621fc2ec8af90dde301a05ec0030b2a276457f812901a62a3c0f7813515f2360c33d8319020607e201bc03700a202f401b815102c219ec0df80cf000600b40d781dd0756040c1a48f81118e159c4484103805a15cc2b5897a819f00dc0a881030d5200dc05e8151020606bc0b086f104fa0c6412880010d560bec001831904a21eac0df81dd034a022c067915f17c615e2081c1af047e040c001831d063e06fc2b8857503ba1d34356878107f20d3c465812a820706bc0df8103047e000c18c82510f5606fc0ee808b0af22484095c99b21a5040e016800303ba15cc1a28343221243c2068c02d07f217b40688f808117173c2ec8631149a03ba02cc02d0ec24b2200cc02d1cd60fe43188c0702d6006201bc003006e2b7405e8adf16762b945508059010f21745734059800600b43778ae513a2194c3da898b1306263c3a58b7f17b220f43a6835101161eac0438059109224ac6e2859c8117000c01686ef15ca1ed44c18bd913162dfc4c2874115c200c456388f306322ad40458003005a2b944fa89d118061d343a58e6b0205022e09882e7209a529a043c02d07f2301c0bd8b84806f000c01b80150fb600dc00a80eb005a000c2ab803702b6206400a8291162e18ec6fc90e90cea2b540c6831b0b3218540438a810a2e2a640248b6280c705ac2e34037800600dc5848b0b017a2c0c4ee808b0aae04ac37691f50b3229e40248d6d099e128c665813911aa1ac455d80630ad607e209cc0031612300c01880a313ee2b3415e800e8257000c58489dd0b3229e43da8985186a300c0958a5f157504ae0018b09020e27dc17340ef8c62155c33794b50b8d00de04580bd0256044c01b80ef23ea1bbc37a83551626278409c8abd11961aac6a940ef817a022c095803701de2c4c33d802d13e21ed44c2894b180600c42b7874b0e9a351c56b86eb115223cc18c831f158a1e040dc90a50d5d03be01680bd0f6a26144c58983186a252c5bf8bd919261d3406980ef0273044c549835514be2af201bc003163e2c44001802d0cf61bbc4f681130f6a26144c58983129615bc5bf8bd916920d4409c88f30ab215744688631149a2b0c7938036827300b4001867b06a20c6409c8ac3020e1e141734139863204e413581651ad904e6001867b13da2a649d482f88257022c05e9443016a04ac37795b4825700b43da89851316260c61a894b16fe2f64649874d0b3229ec077c67b06a21d2c503408b800600b45538ab1017a0c145548aaf138a03bc54e87b5060626144c18c030e962f645a49409011603e479a82cb1a92040e3df86ea81f300b454e85571562194c318883f2b5a1fd452b875508660a9c89740ef80062aa41828d0115622a9c4e28aaf2812041c173802d0f6a26144c589830e9a300c5bf8bd906a21e146a4884881af000c128823f03ba09a41d68a4481a700b437a821320fa26144a58c03119215bc3a68d470e961e8c3758781136102f643f80bc817f0e6405f40bd9fce000405e8fe7000649ba05ecfe701d602d60018f4a815b18c459f40a380061f6a045c0030a2500b6001802c810f156410986f50cfa356203ecf371421011641a895b127d006e17f81f31471003e2a3800e8033173c2e3400f86fe171c0ae80168007006c0018b7716ba064c007815b0032184c3ce8e0e806f21b442380f91b71008634d849b2215006e00188130fdd003e00180150002000c00c800f00362bd4094401b8cda000a007c003002a000c0ad801900423c340948d830dfe00dc0078667082a0c8402285590b2a006c46a8f60808b2b7c5a68a8a806f1bfc37d83331a790086001815b003241ec094939d1b061f4401092c3001e199c20a8321006e15642ca80452af203cc11c92e30e360e7c0248811051e04dc1ae87e2806f0064094800315be2d344088a8b0fc232441cf8049204a01b428b8b6280430064001815b273a1f44094800f0cce00842ac859515ee19f4abc82391db500860f78add151641f44c18b492096335a00dcafb15722be4565832112f1))) (q (q (ReplayFast.packedGroup 6 0x2b0c3a187b712b608341228e350e46217a011ccef041a042a003c003005a0064023800716222be45548b1307e2008c8fa8053130a269c26b8eb7157a4d1c5ba8c9680a7000c0168b1107e2300c0188815159e173c2ea8ccf01d6067455e4023800600b458883f115f2301c1c28ccf15261ffc55e40078006006402380370aca1bbc3da89851296300c6498007163e2ac4580803110361d2c40a92cb15ae173c2ea816b0012171c27a93990a8e000c4c28b1f00622b5c1f8866305622b141ec841310d5001e001802d0dde1ed44c18bd913162dfc0038aaf154a1d343348cf1010d001e001813915fe001c01686ef0f6a260c5ec898b16fe016433d83510cd220cc45a884711ee20d44c7883d130a23244a5805300aa0fbc0e58c87042640641a38751010211746294007805a1bbc3da898317b2262c5bf80590cf60d44334884710ca263c41e898511921594003837d21e60c7c7a189b6800f00b437787b513062f644c58b7f00b219ec1a88669108e21944c288c90aca166c057800701aa008a057c003005a2a0437787b513062f644c58b7f00b219ec1a8884710ca20d45a4898d130a15940d687ab0ce614c40dc84210fea02bc67d41b980062b0c7a483a4835b00b4001874f11e60c6418f8081158611ec59885050936221209cc1ad005a1bbc3da898511920fe46038169042604e20d6c6ef0f6a1d344c18bd913162dfc61a8087084a0b120d5ce69048e12ba0d4c54709e60e320cec00f02d6198a0bcc003005a2c441a88835114220c44878b17267655f41248d1080c717ec0d640198f1a006202fc00310ba2c4200cc003005a018c00c8653008e00dc2b2805f0dde1ed44c2894b18062324649874d02f22ac401892cb102a2b5c3a585cf033a05ac42782750b8e39843b58633158a0e6c00b419d805a1bbc3da898518061d2c0188ad707e219ec4a5874d119239ac3db82d3041a256c4798319068a2b141e68da90eca05f63b5839a82f309ac0b4c02d0dde1ed44c18bd913162dfc02c874b0e9a263c41e81691b9610948b48549058d05a601686ef0cf60d4402c808700f60fd445e9395180d01de02c874b0e9a068202fc02d008e018c589807711da2aa41f889a7019e2354075871f0432064c55e93470632017a03bc0471552278432980370aca300c01887410e9a434c5678b0d0e96173c03b884f04ea05ac0d6816902f61dac2e382a300da07e431987af21463f1455e4077808e2aa43a08b0d00622b3c464803700ee1aac0c98d53157901de0168c030e9a27843a58e6b104e21f402689710f6e1d3c46483f11f7e1d0401888e712961ed41698983131e30d41068bd9107a0b144ad80cf084623cc6ba831f010218ac01687b51e8e260c03b8bd902921f9c26c85ba82e700b437787b513062f644c58b7f01520fac11a40a9805a1d34377867b06a21d2c424885321a9018e001804716221bbc58f801904d600dc03080030e3e1bbc3da898317b2262c5bf89851192252c55780a902e617cc318806300ad05ce01680030e3e19ec377835100b2237c4648aaf13da1e1441a807b12b622cc47981730632064c56140a9800619ec37789ed063a0834011837d068e1abc0bc8bf680c3000c0168b1f0f6a262c5bf933b29520fda00cc17d00c2011c8fa803703b626144a58c03119200643fe8a9a803301840be80a9008e076c4c28c030e9a47d44a58c93131e20f44c18bd913162dfc0188037033a06a4544801907e2033c04341a9980623244a587fc833b2a4c1c290d282fb02a4030804723ea3404554817d033a2a7a0d0c02d0f6a260c5ec87bf0dd60fd411a419d805a2ac43da898b16fe260c5ec835113ea1d345a489c503262a74ad6809b192e45a407c862d1231064e00183351b52462c3b58017086a0ac41e883c11d4a2fd4173818b89ee1cea0bec02d00c22ac40238d0123ea2aa43da898b16fe260c5ec835113ea1d344c7883d138a0ec4a07841b019e45a448c40a981d6018203ec95b117101860018047163e4ea454c8aaf23ea194c01b856503b626144c58983131e252c4648c1916fe2f6441e8061005a000c38f8b1115324ea480c85090cf60d4402c8aaf0ca6159403e8ad501521e142f9811b8c62018a054c83112d61d441f6830b136e43cc095811b04f501f600189ed02fa01f2030c003005a2c444a590190a1219ec58f835100b24cec58b8f470fea1d140d480a9127d011e03080150006011c3ed4189805a0c6c5f7408d805a000c0468b16808f011c42e8060808f01840c48046811b26144c188f30fa60c6404641898ede39e2023c00300c200541488a9927521734023817d15aa01cc56183ef042105f61f28f86808f000c2e68291002a54849d48a9920fa26144a586af162e1d143a189ed02b600dc2b287b711fa05f40398ac30632011a0bec00313da005458b95210e861d143db88fd0b9a0a449d48a9920fa26144a586af02b600dc2b28ad50636011e662804682e7000c0168ad5275e09da0aaca5f1571018603080d302a9015e001802d13da2b549d7831b07ba09c46da902d18520624a0680cf08a60b8c52388b5061a014c02b82c3203a113a0b8c4211129059e07280ea82ab000c03080ad03f605540b2c0eb0d2a1d9c380864882ab0184056811f800621fc38240e58d2a1d9c39c87010aae1e648be917281a71c0c6f88b3f0956) (ReplayFast.packedGroup 6 0x260c61a8bd902aa0d5c19a813f1762323c57d409d817a001c04e87b50dda166c24a80f114d641cc53d409d93062f647a7809c82fb2aaca1f82c4827f0cd46f48c9b0d22188415b8264813b12543868fef164a03c4518809d20ca1a442c682b70c3e0bba072c0070d422a7c023940f139a2b3c5658a890de641cc18a89851316260c2f485e711922dfc5ec835714b62b44531868f1c062d9206bc5ff00d902f60e580070e1e12547f0887501822f740368b63050a4e1201bc59b0339008e7f78fe1018a173c17c4007800e008c00a81b4804702f401b86ed000e008c0d7813f01ae039209fc23f0326094206bc007027d02f60038037047e06bc0a881b904d202f41288319075a330a05ec023000e00dc0a881610de200040d7823f04fa02f409184a0817b06e413483e7017900de003823f035e054401b817d04a2035c13e87030327000413481b90d4e251a0bec037000e008c0be80e581ca00020bec007027e00da055c69b09ed00de003816104d206e40a881af047e0eac05e84a1004600dc05581930001048e6d4876b02fa575425680170b1614dc5cc40ab847e06e41348251075a035c18c82e5128e07e44078a43048a02ac10a81230abe256c41288b9061a43d44768c03074e2c82091c5f3170502f618d8031083623b44d385d321ea07d452180cf148e0b8c10982151175027e31685d28047001c0288037000e054411f81cb004602f40dc83ab04da06bc134856502c21bc404f89a9134e26bc4658c03107a1d343a5881b05ea209c35588b710d20d1c1a78c87063e3d0a04fc26d02c206e41d581af024612840dc826900021aac04f861f0c46018c0b585c7071a173c2ff84f509e60d2403693990632428c1e48250827f53cc0004023800e09b40e580bd0045048e1b081b904d20c6c0188db5083640b446a88ed0a5a3cec4d2834d0e0e2132011c007047e054401b8161004600040dc83ab035e09a42b281231352269c4d788cb1abe300c41e874d0e96206c40a88270b9e1754434800f02d6198c12883ad027e3a4c1e34123847e06e4134874d0e96027c30f862300c605ac2e3838d0b9e17fc27a84f321a601b49cc899b1342428c6ad883d08260f2402c80d70245027e3a5874d06c20dbca2d81fb013e12cc42387550dd60bd416689a10a8a20f470442f58e9a1d2c40d874e804706e43a0802284b31d0412c42198062235417a86c71ad500b6016821881eb00b407a42e5805a0c0a0e2c02d05c9000e00181c4853b00b414e41ff805a07fa1d7c02d093d02660018098874f00b473543a5805a223a1d1c02d113d0e8600185a28737000c30a43998006172a01cc0030071027e016809e850f000c14342d1805a0b421c7c0030e0901ce0018072807700b401d4389805a333a1c3c02d23d9060e0018182870b00b4860437f805a43921bec02d13cd0de60168f2686ef00b48a14371805a295a1a8c02d06a10dbe0168d2686db00b47704309805a0c221b0c02d0cd10d5e01694868697000cacf4349805a31b21a2c00328910d0e0168a36867300b43424333800610a218ac02d180d0c2e0019382860b00b499942fb8006548217cc02d1f010bde0018bf485e3000c5ca42ef805a3482176c0031d690ba6016913685ab00b4a8242d3805a45a2167c003075d0b260168d468587000c99d42c180064d5a15dc00307110ac60168f46855b000c9db42a1805a0a82153c003275d0a7e00192e0852f00b44f9429580061732147c02d21c109ee0168d4884ef00b45ba4271805a2502047c02d011d095e016843284ab00b48334249805a30a211dc02d112508de01688f2846b00b47574225805a3ae2108c0031d21083e0168e66841b00b464b4205800627b20fdc02d0fe507d601687f483e700b42d941ed805a16ea0f5c02d076d07a60018b1683bb00b43fb41cb800607ea0e3c003158506e600181dc835b000c557419d80062a020bdc00315c905b60018b108273000c57f410b80062c7a06ac0030c3902be01683ba814700b41da4081805a1cb203ec003081d01ee0018b0880a7000c54c404780062b52011c003005a19ec0d781dd04d212840188955134e0d4402c908d00f6211c459802d07ce0c6c3a68019103617a44ca8f8118da23740b692de80331d3478240078006001c584885d0006001c58480eb000600b401b800716124ca400c86531616011c5818aa713ba159401188ed130a269c3da9487019e014c3df89250b3a01f40c98abb0842251c36387f480fb000c58489dd159a4ec418d805f934a04749334053805a194c2f9863114ae171c0b593b08047000c38f800700322a9c58489dd180623240188815159a142c0c98abb2a6e354c0bd82c914c50066001802d000e2c245858047154e2bdc99480190baa434c6038c0300a647d200cc003000e2c249948047154e2bdc585802323ea014c00c80a280a7000c0168af71612269c12b8eb715764fe49684019800600b45848c030062205456685cf199e0062011c003005a2c245858c070146173c5af8ccf159a00660ce8aba800f011c003805f0006001c00a867b0dde0a440ad8019008e1ed44c2898b131e252c4648b7f107a324c0758aff162e02343a287ab00460fbc0e58759068e1164109820d00fa0c32011c00302b61bbc3da867b002a02343d58985162e1d144c58b7f1192260c0118ad500e6)) (q (ReplayFast.packedGroup 6 0x267c103802911ba01943e2862d00be18ac0688adf161a4fec1d294170e560622068c031134e10b4068883480bf044c2cc805e81a3242c43783e706362e7c2ce8851074a1a1c0e240658e1a322202bc00711fe015c982402b800a001c47f85570022019455881ad153e2a84a0785d908364534015837680cb001c00288ff0022019419e800711fe4c1418d80d1281e00c4adb89850f6a017c2ec83a50d86505a02fc03111da0c6c4e88a730836017a032c007000a23fc00880651626042c56b957115ce503c01885d9074a373c46a86c50de6446454d86b115890196003800511fe004402b831b01a2503c0188065134e19e434783a512fa5272068c31b11fe1c342ab816d054e05ec1ee8559010250342298307038619bc30f8d7b03d21dac332408191de23ac61a823b17b21ed43618db480cb0014008800700ae00c44d380650c3e40b2032c70d0aae19bc0ea82990446386c0364057800e23fc0238acf139a2b1ca0785d90ab20c5440786f315661ac4544402b8c3e56ca008c005015a004411f8057000a001c0a580008023015c015801116262b9c00280070c6201944c287b50b3241cc3768a831536155c526883f1ada0124253895100da0c4c114879908160c0408040658c62042c5588c03102a173c2e3816b1632022c4648ab102162b1418583190ada40aa008c065035a2aa40158aa100ae001400386310296462455580110f6a166483986ed14da2a142ab8a4d107e35b4024825f2b5a129c25189511b2e03e49cc806d071a0f6c114815d1292005a008c6830c6206b44e28653130a262c4c18c0312ba2dfc5ec827b06ae07d40fd8ca5082656b42128335149a24fc00885250a52020461d8a1b03ce3862032c02b000a001c350806515be05b44f086310b3229ec5269347157a0b140fc88cb0ae605c4510881480cb064c02b802b00ca05ec16181e9000a18c400385570e1a05bc2cc9073033a014c526883f00920d140e38951063201b406882d482df260c5ec8ca502de071a032c007000a00ac02b8193040218c432985570e1a01943da85990de60fc40be80ef14fa29ac2e7812d0eae03e46ca83130452104c2108423084a24fc3cc86bf14de146cabb8dc70f0e0bf4244833507221c44086417d87e21c342ab8631149a20fc108875701f210840be8a868423279463a8abe82fb35b4024825f094e128c4a88d9700da0e34114815d1046005c349871c80cb0014003802b00ae064c10083b10ca605bc4c28c030592263c41e898317b2262c5bf895d119230d417783f106ae033c2738371127e05f43f885250a521a0c3a48bb300ca0202100c97d15c20fc4318855701f210840b78ab481f303e402e419380ae0014003814b82d61a3c31885c7071a173c2fa85f9025a13d415182ab27321d543b583e307b20f6c209843700ba1e4c0d440578056001400380571626042c11f8ab115ae00c446a89850aae1c3419e9073153618c45268049107e2b144a8806d1c0a034611483130472550a02bc02b000a194c02b81af02c206fc250809d837200c44d388ed07ce0c6c13480d11416106c6da80cf08a609243b0838280af00ac002809d00ad03961698dcf1306263c2f58bd9107a3a6c8618a6280af18c40d6817b00ae09ac2cc81a9149a067204ec0050aae18c4015940f013a2a845548a9f083603948c48aab282e03e668d80f18b9e56ca072ca9f000a039454286f320e6373c4c185cf01162f645a480ef085a03e2072c0070d1e155c318859914da097c41f84930f250276a0780050c6200ac32980e501e202743da82130062085447689a7161a2a4c9fd8309032502764c2898b1306300c464809d00622dfc5ec82c917922b3c5448ad106ae1bcc52d40f181ca503c002802b0ca6001c0788031134e1f140a58031134e235418d8fc304222af4124837d06f224fa0a5c6310d6203bc098858d0bea17e41009087071903c63188ac701e21664348869329a229c2072d40f000a18c4015871f01ca1ed40a58213006223b44d38215019e00b210ac2190de62a1c5458a4d20b5084e56790731511052e01580070d1e1c7ca0780050c62194c078803111aa23b44d3814b1f86084455e83790059084601889a711da10b40c9c0cf06e1052e347801f1b521dac13940f18aae2b1c2cc8e1b14e220fc3c940e5800a261461a8c031192027401894151792022c52f8ab28057001447f8006800b0014003814b000e3d44002c02b02aa00ac95580e5000a00ac00386a10326084457c8aa5027227645658a8f07e241cc05e86f3062a262c4c18ab90bda17645bf8bd906ae296c0788afa8423001c350802b01ca16540c940f182d603c20d4c345059d03c633181a901e1064e550817b13a22b6c56f8a8b07e241cc3798983131e0c545ec883d0bd2179c32a865b1c6226dc53140e5805603940aac0390001039601592ab0056039457c8aa513b204e456d813518ea2ae2072c02b01c903c619a8663001e005c108843707a503962ca8135154205ec4e88adf07e22ad4210894707121f0c3638314813b05ec0188ac680b716540bd402b800e02740dc8269035e08fc136816100b609f400284a1075602f41288335037204fc64786230baa00aa05ec243128d027600380bd013a2ac40858b1315361bcc1f88feb0629027605e800501ca001c04e8af9154a04e44ec8a8f20e6) (ReplayFast.packedGroup 6 0xc148801500ae4e743418d8300be000c148831902b60fc41d28adb0baa205417c8349133603141038d5f0092000c1488319000e2e9c64d94410622102c11c837301e6163c09384a32732060202fcd830632056ca0781f10cce0e9446a88ed27da2b6c7cf85d5073a0be202bcbeb000d00c618b8de119365632013c003052200540ad800700e63adc01381e902da011c02983dd0d060c6c3799073011a2e142ac80c51fde05ea013ceb700060054039829102b6001c0f8898504261ed437680271d865012013c6ed0de62a3c7618026805705ec014c5950271009e1f385d50b2a051418a401f978a0dca002c71f14c5000e0018005003e18f459f4013886e004a00fc0070dee3a1c34694ed002e502c6b7800700231bdc0b187988007004400280070052000c0d7823f00021a3c0b082690372007c0df8559101e07f4128401f84d206e46f48251017a2e0c13e86050c121e4a001c011000a001c00f80271626042c55883f10216155c38688ff15ce176418a85990de62a0c0018a9a804f007c002800711fe009c01595b6804f001400388ff0e1a155c00f8089005200440138057005600c40d4405782f6000c05a4027800a001c47f870d0aae007c04480290022009c02b802b013600c6141803080af2a840019408804f001400388ff003e00a400883f1004e00ac141805700be176418a805d8b32019202bc0890063043c21b8ef4805718f47ac402791fe1c342ab80031b52009c01585590b3226f44078a6e80570fc453989d1156a251c21086c7173a3a5a013c3f10f6a0c542ec802a800718f40e98105009219bc00189511f2604ca00fc01f1626042c55883f10022001400388ff15ce17644fb8599062a266c54186f311962a6c01886b116322b1418586830632040a00fc02907620044002800711fe007c4e281ad15522a842ec8559004e2a143799073062a26144c183f307ea247c4738bd906ae2f0c3c2802d8342211c284850510f20a3c2bc4027800a001c47f801f15422aa40189195155650243418011000a001c47f8aa10ab206b42ec89c50aae1ac46b6825f153a56b424d8479194a4f4402e88f113520c9419183f3143620b40d98468803f001400388ff0e1a155c0148011004e56dc00f82830096133425384a3002e015c0d48005000e23fc02f802d0b321ed4032c6f314d5017e4e88a4e80af366c6d1401f91fe007c05a817a803f00c4135801f0bb215642cc8a7d137a0fc44fb8757101e266c4ca805d1196356c5ec8423084a015a00fc03111fe29cc57083f1003e2ad42108b9d1949007e47f83f114e600c45708bbb13a209ac1d88369003e0b6c5d888cb1ab6420c02b89a7135e300c473883d074e20543a485dd1766292c3f28877106622f40a4862b190e07b408e91ee80af2f0c71888350c3e22842c5849b24a630ea00fc017094e007a018c70d0aae1a3c032876b057a1cdc3cc80170a6e0a14266402b93a226144c1898f18062f6441e83a7102a0d5c3df85cf0bba2ecc3758ae1136e0af40e195d50cdd009e002800711fe1c340148011004e00ac4f0816d15be2a4c2ec8a3f157a0cd40838cb3002e10d41c88a4d06020bcc332402b800e00140088027005200ac02981a90de60cd40838cb3002e10d41c88a4d04720c0430f932505e100ae00380050022009c08988ff0052194c0158559005a1ed437989c113ee203c4ca8a8717b20cd40838cb3002e10d41c88a4d0602187c9928c0e805b17644c28c03102900ae4e88a8b07e21bcc8398315130a260c4c785dd11922f6441e83570f0a04ac0d04027822623fc38685570ca609ac3588d6d0936129c00b82db057a009c58689e102da2b7c9a38abd0bb20fc4162831903f20ddc02e8d5f0192066c06d4027804e05ec1a281c703d2156486183190d0608ec4d4402780561764016802705d22722016c55913ee0844407899b132a1a0c6ad823b17b230ec18e8bc30f0a387a015c9d1156a16744078947124a15842af8245104900a60028653000e00a40d7823f02c200ac2504029805200440028007005a2c4c0858ab115ae55c4a078031130a41cc54d88ff15ce0cf42ec81d3020a012405082f8805b00b40d6805707ba0c6c153816d040a00a40088005000e23fc0bd85590b3202040ce863d08a2114c0e9810502021bcc0298a4d009211140998e47038100b602b8011000a503c016841b000e155c38688ff1542176479a941713421d5441e90bf08a100b602b8029032e0044002940f0ca6001c47f805f013a00c44d388ed0636503c56f93fb005a17641d28db50e5619da04ec031134e0c6c2168bc3105624a42ce85d91e6a0be44cd899f004e034202bc011000a015c54f4029805212840038005035e058411f8653005723fc04e81be8053001400388ff0056173c00880291626042c5588ad72ae22b9c1f3900b074a081c3418065163100a6002800711fe1c340158011005208140d6816d008e05ec18d8559054e0f74040845308a216640e18307033a040437980531ada012425384a312a2005c1cd8191037a093410f95428203156418d87b5170a26144c180c91df60ce45ec8687105209c2014c005000e23fc01585cf002200a45548a9f15421564a079415062a505c4cd86f30d8608ec5428599225e1ac45364029800e23fc3298057063600c41f38d4d20160be44d3899b132a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c56689dd27622b7403891f5066e41a2038c0e50f6900de0178005006e2c4c5738ad70dde022c6e74037805e001401b89e1159e4fec56f805923ea16641aa405987c21ed46e78983131e0b4c2f58bd9107a1d348168db5019e37dc2284037805e1bbc3da89851296324c01b80eb02e601166d4813105ce1dac25384a3022900de37787b513162dfc4c18bd913ea26144a5874d19261d2c0178005158e06841019302805f0014015800500b247d40ed89851296300c649802f006e0114001898b16fe199c0b98071025101660028134808b2b5c1a58dce806f4af476c402f95f215fc81f4005806e00148fa802f02da011c085807b00a601140e382ad186101160298047008a000c0b6867b0216081470b87b5130a262c4c18b7f17b201641a88089106a40b46da861f0eaa0b0c2c5858d09361b4411e895b046e0ca4373845b021a1a747d1807e805f00148fa87b513062d2401792b7005e00148fa87b5130a252c649898316922f6446f8c03006e0894054807700762af481f83e10b4a2952054c003060a1d54112861f1c2e17cc07581d127ea0dac4ba818304420dea017c003000a47d43da89851296324c01b8e171b5201140548b1315ae2c2c54d867b0e9a373c07585cf0bbe17743b585810afa1edc23c90190416256c11b8329005e116c070807f0922462c154818a815300dc022800523ea1ed44c2894b1926263c41e898317b201dc1f080d11b9d01de8fa89851296324c4c18bd913162dfc5678077159901162f980a90b01001601b800502da042c03d867b0dde011c10286530f6a26144c5898316fe2f645a4842d06a202f40e3832114c235ac12b8237048a011205ec00300f61bbc3da898b16fe19ec4c18bd906a2011c216898f107a385c057826b27ee0f6c153807d019e114415c8cc0815f000c113821d2382098a002c003015e00dc06480bd1c2e036c376807f0aae0ae4a93909f04663f0c0028381162500160808b03157600144cd89951abe2f646b586c7060900164ee8c1b0bbe177400280ea82030f843778abd14f60c8408088d511da4594818410187c2300c46f8c1b03d61a8c2d4823681b702bc06480bd0f6a26144c1894b1806237c5a48c9301b62c4c5628b0b06420ce43a69119048a0f8460d87410139036e3da89851296324c4c18b4917b202bc06480bd01b600ee044817317862aec9178321085635ac01d83390dad036ea358abc815f000c01b80c9017a385c6d48393015e1bb403f85572316089ca93801726ee086c07040af813e09ac3da89851306252c60188df1926036c5898b0b0cf61d341f08c1b0b9e177c2ee857d08f21abc10b8327070a078c2d480ae81b7263c41e898317b2261460183e11836034620d845108a6177c2ee8e9b0e9e09c2064c26b014102f601b80030be644a407740a98c6236a499585c6806f00dc06280bd03b647d44c18bd9019202a45598ad7197e2b2a064d1f503b626144a58c9313062d244c58b7f180603240688b13158a2c045b38a9b0b9219ec190874b1ae21d346b48b590e9e14ac21340d1a3ea076c4c2894b1926260c5a48bd913162dfc0688b0315223f9455d40d198061d340688af9157a0afc3a58d71211a0c841be86270da503463a68007151e3f9455c40c9a3ea076c4c2894b1926260c5ec898b16fe2b3c5598ad715962b343a6820f06de21242f483f5062903160b68047021601ec09c81c7055a1bbc3da898513062f645a481f5211a166c01d40bd84d6028405e8003147638543778b1307c22be453d8b5f207102f600183e1006e3f0c3da8dcf130a260c4c782d30b9e252c5ec883d192611442298e9b0a161d3c138840881531ed44c18bd901522c2c57b8abb08562fea054c7b5130a252c649898316922f644c58b7f01520fa41f580bd16262b1433d83210e961d040d582370f6e1f944ad8971036d02f60b98af90c460afa05ac5fb187100de05a816d021601ec09c867b0dde1ed44c5898316fe2f6402c80bd018200da05ec10b008e1ed44c18bd9211a262c5bf898512ba0da413580b902f102d605e91f5018202d44df40c18006006c9b940a98f6a0c544c589830baa177c5bf8bd915f2276458080a915ed02f607580b980060e4c1968ea50f62413c9e58353021a1944061818500f902d600183e1062a173c2c0857d090e4f2c07540a1959e273456b81691599027e1a08002813b17742ef86eb136622ac150409b8bea02e2046c631025a07440f04089885e027a02fc59902f5015e13a81df002d001e6018d71211a021a001c00700a2000a003c0030f1a001a00fc55703ae2efc0d891e0800f001c001801f00471a34a3740119ade004200fc01f071e007c01181288063175456d4023803e000c0ad80070046012c013c70d1fde12547f08191099e154c1d04023803e001c0018015004e001c0018291002a056c7f78fe110ea0fc468683a10046030417b8030804f056c03981f1130a1ed409786ed1fde2c946a581910f5e1a443498621087e0e841c58289056d007e0018291002a009c02f8057038e07a40b6805306321bcc12190731316260c5bf8b49003e2e3a02bc05f004e000c148801502b6015c9ce8d8306320fc4a0280818d060e9456d8a8b0baa1bcc18a405f800e017c032c13917d6016a02fc02700060a44003805f157a2be418c83f10b2a008c56f405f804e) (ReplayFast.packedGroup 6 0x1bcc02a8005002a07a43418b9105da23645bf801680f30154002801b00060e7c6878055000a000c1cf88190aae1c6c6b68049265e133c23582930b86459cae54055803e0e3c02a801f000a0aec57a800280ab007c1c7801f000600be09c8a3b00b5007e017801f006f006c002402f80f2007e0018005003e00bc02a86ed0dfe00da02ac02f003e001400a8003000a056c04c8055280a1bfc3798a89152a2a1c1f08321010100be0178005003600bc03cc01f0e1a02f409440778dfe000a02acfb3000500be001801f000a1c3437f802f006f23fc2ab881902b618ec9c88bf90a2a06341cd402f8006007c37f870d000600140ad87b5130a300c14389831692026416f8f610b2a15dc333401f90ba001200dc63b1032007a00bc557103234246f18d2c800b000c00b810b054e0014017817b00360aec2cc86ff0339006e085816d00361c3c03c402f802e042c1538005005e022415d402f8006042c0b682af0037014c839898317b2430c04581e8802f000c00b800500362c4c56b83e1006e2b147e18321169a2a6c6458b190d060e9457386e9150656940174037806e2b9c2ec8dcf0dda1bcc03c8a9a806f000c1578a9b0de6373c2ea802f91fe2c0200dc017000a006c7e1802f159e2af406783e1064223fc56f85d91e6a0e94a0b899511ba03d43958234805f006c7e18017000a015403b83e1006e00bc3da809b132a23ac79a8c1b13a22ad4570937b1d36177c19089a7053a4f4201bc00307c21a8438f8c8b006e41cc5438a8b06423cd4170899480ef001400d805500ee09ac05240558006006c7e18017000a01547a7802f0f6a1bb404d89951836173c93d93e30345015600280550142022638780bc8037000c00b800500362b3c06788ff15be17646e786ed0b3201e416f8a7a8037005c002801b011202d401787b520e61bb403c944715161764a0b407980060cb4115839327ca379c09a818f193a448c03c912b1a0636a491540b5800600140448ac700ee08ac6f3870f193a4c0a044c0030036005c00282af01421f04017907311fe2a3a017c41b130a260c4c7802f18062f6441e8c1b1786430c044842d1d36142c49e40a1802e273456882131512262c3798b7f0e921d1c95481a08037000c00b80050d421c7c3478c8b00aa01dc01b87b520e61bb454586b90b32006c535403788360f844c2898f005e300c41e8f351836274401b4077802e27345638213151217642ac8985130630d43798315123e2f641f983f517861e141ab81a1105609fc284887d0536052202acf4f0009005e00180050142035400b8b1315ae2b9c02a8ac51f860c845a68a9b0b32200c541405595ce080ca21403b8832379200bc017159e0f8406d8fc301aa194c3188077132a23ac81f84530b9e070c44e401781b63f0c06a8653014218c400b80550de6026c4ca88eb1f8600142ab80a507c200ec60d40a580062b1c5448599100629c204dcbd916920c1486186c72946381455f40178006035431880db1f860284002868f1916005c4d48d5f186a02d43da86ed0de616640f28557013629ac41f806c802f18c43298305044a09243aa8761061e1ce439b893f09da13cc0cb8017242e0a9409680a500d9036e06a80a101b62b7c10195b481b703543298005011601543798003011618c42ab82e70c422f9c5448a95288e0f8420d80f880ab001435087b51316260c5bf8bd90f8a01543418d1121860d441754055a7562b444f2805481ab028495580a1019e035407286f301b63912072c0a101aa1ed44c18b4901b63d842ca80b481b7000c00288030251035606780a1000a022c06d86ed0de6199c06a800305be29ac5458a8f0bc640e206ac00304564f946f386ff0d7e0a7c0c780ed01aa082206dc005011602843da898317b21f1430f814681a31bb405e40cf959e4fec57c83e116be09dc8a6408b8d1e022a064c0d9026d03163798abc817b193c00140b595be46a415a40a98e1a124c70d8553132e19e4264849b18a6042436840a180e20012045cdcd000501c600184951fde02d462140598652209202ac7b51b9e260c4c7802f17b220f486180379d36142c531402f88360b4a003c36b00050016017800501163f0c0038b0316162b344ee8add00e21bb48fa859515ee000c56e859900aa29e2003c02f01163f0c002800716262b9c56b8ac50cf61bbc1f08321074a1ed44c28983131e0b4c46f808f169220f43a68741014607ac29a8ee8800f000c017808b1f860014050800713c22af456f80590dda47d4a028557006e040402ac80d1ad900de32983e10c6200dc4ca88eb207e00ee0788452800f00bc04580a11f86001437787b5130a262c4c1894b16fe2f645a48c930e9a27d401d800700b20152050cfc3159e273455986ef01421ed43a682431be6262c4c182d302322dfc5ec8b49010e069c40e408b805e00140b68047021601ec062817b038e19ec377865306421ed44c28983046e156401bc42b06422f645a4803714c101de5678abd08560c845ec8b49057e00de1be8249006d015655a91a90642095c1b8403784ae24fa017c037000a042c023802f054e027c03d816d0dde1ed44c18bd91b6a0b0c861867b13162dfc1a8842d131e20f44c2891f02f6081474d80450ab202243df8385046e211c4318965065220a43a8847d00aa142c48d4037800600bc00280371606)) (q (ReplayFast.packedGroup 6 0x2a4c54a902b070e2ecc19281d88113000c015870d0dfe0cbc34781e504ce022470d802929e21dac036814f0121029e001801d0dfe0014015802d010601bc0208beb00ce176401785570ca61c3408983b10f0a09240fa87550112511c5f986f3161a02ec3ae8887108e21e405389a1107a455405a80ad132902d685f8174815b23145a481cf1496115c042826f1c0d029e3c2874906850226001868f1386079441d4083818a2a1a021c09f0bb2156400283b1130a260c61a891f1806239c5ec84e31e6a09ec3c282cb008501be21093470de62a1a033ca8b0de62b7a016c003003a1bfc002802b0f6a260c5a48bd900822fac350811310fe00b45458ab515be1e14210877916b22f0c7168df2805b027c3da898317b226144738c03123e30d40898005076215642ec84e31e6a0b2c3c2827b005a010e124834314c609fc28485050af20a3c053872e805b1ed44c28c0304f6260c5ec87851e6a0b2c2ac85d9123e138c47380050762108c9a38bc3005901060178005003a18c45d3402f803a2fac9558003005e007437f8beb00822a2c379887f15bd0106017801d00061bfc2ca8281007f2a3c3798af8805f000c00e8beb000a00bc01881cb0dfe00ac38687b5062a26144c182cb123e300c5ec815f0ab216542718d8303fe1e14210862b068607d49ce87551f9a1922017c00303961bfc197802f0d1e02f40b58029008e0364685876a805f000c197802f0d221a4c60e8823226900be001870d1c3653bc88e806d02ae038c19894568057000c30c8e1b03ed007600e804102f601ec017805320fa260c5ec898502160a54089802b015a0d140e3824900861e1443f816d06ae19ec6f9882b011e00fa021c05320fa260c5ec81f50eaa02b44c58b7f10fe000c0e38053000a0cbc0b682c11be602f40b5830f01e63b5a015c01d0056010600e807b005e014c83e898317b2262c5bf810b052a00140208089068a07d40ee87550c3e020c1608ec70531010600180050086007403d802f00a641f44c18bd9021604e45fd8413145a0d12012c0030be644a200ec041005e00141d88067016a007401289f116161da45738985131615642ec8c0311ce2dfc3a6827b02ce1d2c00c8b130b92209c481867b10fa0dfc11b8465010900960b38003022647d40ed809b130a262c4c1894b18322dfc5ec8b4901d6324c38f802515222c0c55d92290f0a1de45e184211c0e38b41ba4025862a0b2c089878507ea00640438843268e2a4c14b80251fbe07d200ec003016a019c02080e70006001419785812382182430280eb07f60aac1e8953f00de0f5c9969479003a13da05ac041015b0014009c003072a0cbc51c8f39020e004c915409ba3ea17642ee89d115162b7456f80998e9a0db40d0408980064dcc69482d707fa0222033c00300820014075816b023617d4096911d0556555a02bd12900050106017800500824aac03380428083072c01780570132026c0b2803123ea076c18a89851316260c165894b16fe2f64649815f00824c042ca862d15f20fd4043409b800a019e00180e70b022c8c24880eb223a0e8484b8067030e309c11840998006001404d870101fe026204dc003072a001465880ea80af072c01780050086015c0b291f503b626144a58c93131e20f44c18b4917b2262c5bf8d83084208341698249013602dc2ca915515ee476c57c8375034e212204dd1f503b626144a58c9313162dfc6018a8b15ba2b6c56f874d0e9609044fd409984f210dc474405780060e540028043065e11bc79c878b013651fa021c00301ce44a42c185ff0bf6121c03690970442208c3bf402f80060014197802f0466026403d839f00921c6c2ab8d6d00ae133c23581e9081a268c02180c8805f000c01780998006001419780cf000628ec955826b015a16544ec8af703de02d202bc00302160cdc04c8d6d068a05b424d82dc8013000c197803302d604b4004805709da2f42067c233010102f6001816b017902fe001821d067502f61598c270d3a0cac88e40b78b2a11bc4ec8af7016b05a457c40ad800628ec13589d115ba05a40f78ade8037006c09440a5980a1f72051cc45000502060018d6d0e36203203ec00305fe1bf203cc003065a36a470b80af06be01f4189828b049e094c3b240478e1a192201bc159000500a63868e26800b000c00280a5006e011c00280290dc2071c190801505f61dbc03d8079046e261483e8e7900a501e6001876f02b615640bd8e811cf202047e94029800a0cfc01b810b008e001403c80a302f615640148fe70e160bec59f861f1de5028e01b8005023e015602a808380061c042ab9529213e0e5c041887f0222118203cc005015a01e400295bd000637c443f80d30101027650480a280b3177c2ee86eb00b20272018c5d9006102961408dbc8137190c52640378006001401b809b016d0286001868d29dd026e43f80048133000c2ab8701073e01246b6916f0952129412580d901f9022600191c11e0201b202ac003089a0cb42ab870100aa012c09e90a7095202248e0857b23fa1ec436e87988113000c19685570e02001c34c825d1682556c48b866f12d2334a02ac0031ea20cb438080bf00a90206146871880f311bc002405581ce0e5443389f8806f00147a88526803f050c2ed83df1371005e06887b4800b001401b8054800b007c0b6807900a6) (ReplayFast.packedGroup 6 0x3a013c00d01a20022006c027001a002404b86ef0131009e004807b0dde05b2006c85d01d600248fa80050066007482680090dda00140418177001a031403681871462382c05b8487089606ec051400d8922154c2c1952701c10026008802f033a017c0178005001a00240088083004e01cc3d8804101ca041a020c009000a01bc0088d2b071d00be008800d00360014006802700e60044002800901061ec408180e50b0a041c2e78068804f00140418c8f00110036008800d033a017c00488ff010e0036004801101a60032007c0e501b1003601385650f6a002400780470f6a260c5ec8009000a00bc0068599002229ec53e8ca514dd00be3da89851806247c2ec855909c609ec2cc801114f6023453e400d810637a464d86910c42208c06180f301260284006400f8aca261460186a100220014041808b001e3cd41ed810701da0f4c2cc84130086011a007c68f138604140b58055005e003c2a3838d0a220312013c0610f6a260c5ec80090022001403b809b000601c4025828d008234ac013404180d6010405e409b95ce233c9bd407180e2002203bc0610f6a262c5bf8009000a01dc56f8ae712fa4b9415886cd0c3e126c92c8de880ef01dc004408d93062f644c58b7f06ae296a03bc01101e2012c002813f11fe009a030c7b513162dfc030406987b60c52030c01100120414025868f000a022c1468f4f15be2b9c38680a90052039c062803500d90156046806f010605ac065808c80130024008819d00be018402a807680c300240348011000a01843ec838e80c3002403040778012021a034c00501062dbc03b8009002a00440b687b513062f6404d8053071e042c03d80db00d2071c1a2820d048637cc30f8e5517ad026e04380050066470400a810b02460d140fa87551d8e001a043c011071d01de011800480130024075404f800a020c5b74009800a020c5b780eb002a002407540478022511200cc019108d002602380770012004404383150596076c4c2894b1926260c5ec898b16fe0fd404b8099009e511204cc0112b6d025e0089060810f026ca804077800a05ac03b808d00de0aac06a40778022011c094405b802204a2027c785010d011e00280090106008c02380db00d2099c02d85cf0b02001c34e847f0566270c027953e80d30044031d04f012d011e00280230012076c4c2894b1926011c02d85d50bba2be457b8a8f01322c0202dc00900220a340028083062a0f6c08494672a7e4b5c0644047800a008c0088083209e0f0475282b70057030c0a980968047020c031816b018a382c06a800f0556035a004c0eb002a002413587b5130a252c6498023002216645418a7902d229ea011cae715ba05a456f400981d600543da89851296324c4c18bd901d600140198009003a008c55e8b13084232fc74b8af90eaa470476384f101f9008e00280eb003a1ed4019826b0022020c0158a83008e01a402d831507b6166c0118b0080b701a42ea807f1601011e0088a8300da02d491d80fa8057263c41e898317b203ac38f81691576108465f82d31d362bdc53180db2911008e91d80af014e0014041804702190076041802d017e37a41e0869b02120e2c07f83a8801303ac002801101060024019806302d6031403683d3016a17fc0ca4011800a00443ec802302720014041801d021e016a011c011000a1f64008801d0046001400e8083021e01dc01580670b2a00fa001c0df0005025e04b8002821f0504001410d84b6000a084c3530005024e0498002820f08bc00141059916000a081c6b30005040651d800281ff4f2c00140fd8346000a07ccd15000503d6230800281e71e4400140f1855e000a01ac035000503a6119800281cf079400140e59652000a06ec0dd00050386070800281c7427c00140db9c2e000a06cd36500050356aab800281a736f400140338066000a067d097000503261bd8002818f2c8c00140c5a23a000a05ed11f0005027e04f888081773aac00140b79b3a000a05ac0e9000502b60738002814f0d7c00140a186b2000a048c3650005020e197800280df0fec001406587fa000a027c35d0005011e1ad8002808308b400140318456000a016c393000500ae001801102b6001400e832f028200c418a83db00060014197801d00ee004400a8073029a056c0a083991cf637e4386804f04c204941988366803b001400887d9003a04e403d802b10fe05b2015c6ef0f6a26144a5805b0006001419780e7006e16042c1805308f2145ca989018803b2174008c003003a010401586f7002100ae002801d00ee00b4029816d0de60104085802b0aae41cc4c58b7f01120b02020c02d00ca0072017c00303960cbc347816b1386011c1f185470e660e32008d3e30dee1a3465782d9278e1dcc008402d8006007400283b10dfe2fac015802f0aae0104037802d13e22a6c5738ac51626090c2ac85d90de641cc18a898513160fd44738b7f01122c6481592e717661c840bf406f800600ac38686ff0d1a028438b8e1b223a01b4071833102a6031c8cb876728ad00b6001802d008200bc2ab8653003a1bfc002802b17d6044c1d8887f00ce15642ec806f0106029c4d489a7135e24846af8c0311ce20f4271827b1d36022404886f324062c343a38bb3104e21dc44680ad08ae09bc4698e06815b073c0cf819904a9024647380050762))) (q (q (ReplayFast.packedGroup 5 0x48ec302825100de033c4ac92d70eaa130c72883e30e764cb4055401b802e005404180e90101003e001800e802f000c00a808302a2005c0088039015a015c06380370a2e03141d093b5019d005e001801502a208fc00b801b0072004200dc00304fa0584060802304a2130c4ac401780060054041803702a900560018005002e09f400f81a502a208fc0b0836d002a194c250841b07c2006c12883bf05a223546af8c0311be23bc4d48c1b14aa00ec2d483708037000c0028009003e06940a8823f02c2005c13e874d002a1284006841b07c2006c0df874b005e176479a8333229a26843af862d107a288a00dc003000a00240d28151047e0db438f84a108360f8400d8027066645341bb875f0c5a072400c4027801200141b6874d08360f8433d85cf0bbe17742be86eb0f6e11e43df89a9134e26b44d7887311be20f480c803b0416288c4ad803d00b1007e0018017002a194c2508151047e044c03e80050006058413e836d08360f8412883bf12b223546af875f11be23bc6268a54802f000c013816102a2005c0d2801f002a000c2ab80ef0e36173c0968333062633fa017c015008a003200fc0050012000c0df823f09420f842ec8f35066645344d0875f0ec218b400f8018804f000c0028017037e005425083e102c2054433d86b106c60e9431885570e3635b402484cf08d6103466585c4802f000c00b800d002a1c7c0b080db004e00ba018c1c906ed00be0018009000a0d8c128823f0942106c1f085570e3601fc15c83130f321d54199830505aa269c12288df06720162013c02d00f1005e0068015002e006e2f980ee802f02b407480572476038c2c184c101f100560018009000a1284006823f08360f840b0815104da00e400a827d0e9a0db400b81a5205e4c5c0e688ed06ee300c28589fa802f000c2508003000a09f40608057077e173c6b24015800608fc1368151020202e4001800500120694250841b04a20d8c809903911de23ac285874d0bd2357c5ec874f083a0eba008c00304b20012007c0550001003600180008013000c13440058372000e006800500061f6404340038022000c069800d0006002400282950166021c006c0030022034c075804f00070024006816d0de6000c029400d800600c4001800900220014013801500e6056c00686ed0106003c47f8107007e005c1ed85d50149000e013800d000a0044001801a804f009c01780318012019c008805d013100be006802f00121bb465d800d0062002437680410d7e12242ab80050106024408280dd2542466c6598313129244e2020c0090dda00140378065233500be013805a80531a44014400f816a) (ReplayFast.packedGroup 4 0x4c00a808301b6006412889590eaa130c763800701ea038434d91908033000c0318000802f000c0078011002600540b08017000200cc00340178006001413581a50762054433d823f037e15642ec801704a20eb400d862d0c5600641728761048e07d435489a91242357c08b4019800a00242ec8019003b00141fa80308037001400485d90ab208344d489a7135e1d343a589210476300c473808f107a0c8c026827b04aa22f43c088270af221f408e814900ea0b1a00bc02d1b523cf49794007a382036c2be806d0a1e268c003400f801e004600180050012004c0d28151047e058413681cd003609f43a6836d002e1754311801104a20eb469c8cbf06ee1eac4d389ad07ea239c4a2850103e500460018151002e004401c80150026020c1e08ea501760384015401b800600140048013034a09b40e6801502a208fc13580170baa188c0088039003a09441d68cbf06ee26b44d7874d0e960fd44a2883d0e9e3af422b88b712263ca200bc00302aa000c00a80230001004e001801502c2054411f80170ca6006c13e86f106da007c0df80250026094412189590eaa130c3af80030cf6044c010862d106a242c2d04021800a08344d489a71ab60e8c76380210da1009600b800f801e005200fc00304fa020c0a8823f02c2009405680570182)) (q (ReplayFast.packedGroup 3 0xc0008005000608fc250841b07c2001c0b0868f020a022c13e825106c60efc12182d511aa1d5446f809c800f000c0028009002a0ec40b081510cf608fc00981a5001e005c13e86f10e9a0db400381bf0ab217643a5801100161084121801d0e9e1bac42387bf01ee477a005c009000a19ec37885590bb200443a5836d0e9a006400e874f0dd61edc423887712121efc31689a9134e08ec4738255010a02c404f800b0129006600480050e9a19ec21289ff108e20d44cd89a10e9e24146ad823b07ea0724066885b0162048404f401197861d7c4d489a71ab6239c09d86cc800f000c0a8823f02c2005c13e800f0022) (q (ReplayFast.packedGroup 1 0xcfc00181b51fce000600180510006000400380050116041434780090e1a155c70d802901ce0224062806d051a00d2004c00302aa00347a78006800b) (ReplayFast.packedGroup 0 0x2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h44 h54 h58 h59 h64 h96 h100 h105 h107 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3247,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),Z3946,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,Z2363⟩,⟨⟨(R u71 Z303 71),Z3456,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z985,Z4030,Z985,Z985⟩,(R Z1715 u36 36),(R u57 Z2497 57)⟩,⟨⟨(R u107 Z504 107),Z3642,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1155 71),Z4146,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1909 6),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1354,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2847⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z3307 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3968,Z876,Z876⟩,(R u32 Z1541 32),Z2384⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3501,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z4052,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1771 u36 36) u43 43),Z2541⟩,⟨⟨Z554,Z3710,Z554,Z554⟩,(R u57 Z1229 57),(R u7 Z1968 7),(R u54 Z2703 54)⟩,⟨⟨(R u7 Z697 7),Z3879,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R u44 (R (R Z2248 u36 36) u43 43) 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3986,Z905,Z905⟩,Z1579,Z2418⟩,⟨⟨(R u65 Z411 65),Z3557,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4074,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u100 Z1837 100),Z2594⟩,⟨⟨Z586,Z3758,Z586,Z586⟩,Z1269,(R u71 Z2004 71),(R u54 Z2758 54)⟩,⟨⟨Z735,Z3905,Z735,Z735⟩,Z1457,Z2311,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3410,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z945,Z4010,Z945,Z945⟩,(R u1 Z1649 1),Z2464⟩,⟨⟨Z457,Z3593,Z457,Z457⟩,⟨(R u7 Z1118 7),Z4118,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1874 u5 5),Z2639⟩,⟨⟨(R Z627 u69 69),Z3806,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1318 u122 122),(R u57 Z2083 57),Z2824⟩,⟨⟨(R u1 Z795 1),Z3927,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1485 32),Z2340,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3260 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3950,Z847,Z847⟩,(R Z1528 u96 96),Z2368⟩,⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z4034,Z992,Z992⟩,(R u100 Z1722 100),(R u57 Z2505 57)⟩,⟨⟨Z512,Z3661,Z512,Z512⟩,⟨(R u32 Z1168 32),Z4151,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u54 (R u6 Z1924 6) 54),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z670 70),Z3861,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1370 u123 123),(R u107 Z2214 107),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3319,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3974,Z884,Z884⟩,Z1546,Z2392⟩,⟨⟨(R u1 Z376 1),Z3515,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z4057,Z1037,Z1037⟩,(R u100 Z1778 100),(R u54 Z2553 54)⟩,⟨⟨Z561,Z3729,Z561,Z561⟩,(R u57 Z1235 57),(R u7 Z1976 7),(R u54 Z2710 54)⟩,⟨⟨(R u7 Z706 7),Z3883,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1423 u96 96),Z2283,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3373,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z919,Z3994,Z919,Z919⟩,(R Z1584 u96 96),Z2422⟩,⟨⟨Z431,Z3564,Z431,Z431⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4081,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u100 Z1848 100),Z2607⟩,⟨⟨(R Z601 u5 5),Z3775,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1292 u28 28) u58 58),(R u100 Z2038 100),(R u54 Z2762 54)⟩,⟨⟨(R u32 Z751 32),Z3909,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1465,(R Z2326 u125 125),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z950,Z4014,Z950,Z950⟩,Z1661,Z2471⟩,⟨⟨Z466,Z3613,Z466,Z466⟩,⟨(R u7 Z1126 7),Z4132,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1883,(R Z2645 u123 123)⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,Z1322,(R u44 Z2119 44),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z806 1),Z3933,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2345,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3292 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3958,Z858,Z858⟩,(R Z1533 u96 96),Z2374⟩,⟨⟨Z315,Z3483,Z315,Z315⟩,⟨Z1002,Z4041,Z1002,Z1002⟩,(R u100 Z1730 100),(R u121 Z2522 121)⟩,⟨⟨Z521,Z3689,Z521,Z521⟩,⟨(R u120 Z1196 120),Z4156,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1940 70),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z677 70),Z3866,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1374 u123 123),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3978,Z894,Z894⟩,Z1552,(R u107 Z2409 107)⟩,⟨⟨(R u1 Z385 1),Z3522,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1045,Z4062,Z1045,Z1045⟩,(R u107 Z1786 107),Z2570⟩,⟨⟨Z574,Z3737,Z574,Z574⟩,(R u121 Z1251 121),(R u71 Z1991 71),Z2739⟩,⟨⟨(R u71 Z720 71),Z3895,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,Z2294,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3380,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z4000,Z928,Z928⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2432⟩,⟨⟨Z440,Z3570,Z440,Z440⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,(R Z2618 u59 59)⟩,⟨⟨Z610,Z3783,Z610,Z610⟩,Z1296,(R u100 Z2048 100),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨Z769,Z3917,Z769,Z769⟩,(R Z1476 u125 125),Z2330,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3427,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z964,Z4018,Z964,Z964⟩,(R u65 Z1679 65),(R Z2484 u108 108)⟩,⟨⟨Z473,Z3619,Z473,Z473⟩,⟨(R u71 Z1139 71),Z4137,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1890,Z2651⟩,⟨⟨(R u6 Z642 6),Z3824,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1345 u28 28) u59 59),(R u44 Z2128 44),(R u120 Z2838 120)⟩,⟨⟨Z814,Z3937,Z814,Z814⟩,(R u32 Z1494 32),Z2355,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3298 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3964,Z868,Z868⟩,(R u32 Z1537 32),Z2379⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3491,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1017,Z4046,Z1017,Z1017⟩,Z1744,(R u121 Z2529 121)⟩,⟨⟨(R u44 Z534 44),Z3697,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1220 57),Z4161,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1952 u118 118),(R u120 Z2691 120)⟩,⟨⟨(R u7 Z688 7),Z3875,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,(R u44 Z2239 44),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3335,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3982,Z898,Z898⟩,Z1573,(R u107 Z2413 107)⟩,⟨⟨(R u65 Z399 65),Z3547,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4069,Z1057,Z1057⟩,(R u100 Z1829 100),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R Z578 u108 108),Z3749,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u121 Z1258 121),(R u71 Z1999 71),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3901,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1452,Z2301,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z4004,Z935,Z935⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u44 Z2442 44)⟩,⟨⟨Z450,Z3577,Z450,Z450⟩,⟨(R Z1105 u118 118),Z4114,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1863,Z2624⟩,⟨⟨Z618,Z3789,Z618,Z618⟩,Z1307,(R u57 Z2070 57),Z2819⟩,⟨⟨(R Z789 u96 96),Z3923,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1480 u125 125),Z2335,(R u54 Z3167 54)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3443,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z976 u28 28),Z4025,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1693,Z2488⟩,⟨⟨(R Z496 u43 43),Z3632,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1148 71),Z4141,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1901 u69 69),Z2675⟩,⟨⟨(R u6 Z650 6),Z3835,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1349,(R Z2142 u58 58),Z2843⟩,⟨⟨(R u65 Z828 65),Z3942,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1500,Z2359,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3257,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z837 65),Z3947,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,Z2365⟩,⟨⟨(R u71 Z308 71),Z3458,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z4031,Z986,Z986⟩,(R Z1716 u36 36),(R u57 Z2499 57)⟩,⟨⟨Z506,Z3644,Z506,Z506⟩,⟨(R u71 Z1156 71),Z4147,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z664 70),Z3858,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1356,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2849⟩⟩,⟨⟨⟨Z35,(R Z3313 u96 96),Z35,Z35⟩,⟨Z878,Z3969,Z878,Z878⟩,(R u32 Z1543 32),Z2385⟩,⟨⟨Z368,Z3509,Z368,Z368⟩,⟨Z1032,Z4054,Z1032,Z1032⟩,(R u107 (R u100 Z1774 100) 107),(R u54 Z2542 54)⟩,⟨⟨Z555,Z3713,Z555,Z555⟩,(R u57 Z1231 57),(R u7 Z1971 7),(R u54 Z2704 54)⟩,⟨⟨(R u7 Z700 7),Z3880,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,Z2276,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3987,Z907,Z907⟩,(R Z1581 u96 96),(R u107 Z2419 107)⟩,⟨⟨(R Z417 u105 105),Z3559,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1069 6),Z4075,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1838 100),Z2595⟩,⟨⟨Z590,Z3759,Z590,Z590⟩,Z1275,Z2005,(R u54 Z2759 54)⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,Z1459,Z2317,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3412,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z947,Z4011,Z947,Z947⟩,(R u1 Z1650 1),Z2465⟩,⟨⟨Z459,Z3594,Z459,Z459⟩,⟨(R u7 Z1120 7),Z4120,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1875 u5 5),(R Z2641 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3809,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1319 u122 122),(R Z2086 u43 43),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z798 1),Z3928,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2341,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3262 u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3951,Z849,Z849⟩,(R Z1529 u96 96),Z2369⟩,⟨⟨(R u71 Z312 71),Z3471,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z4037,Z999,Z999⟩,Z1724,(R u57 Z2506 57)⟩,⟨⟨(R u107 Z513 107),Z3663,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u32 Z1174 32),Z4152,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u54 (R u6 Z1925 6) 54),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z673 70),Z3862,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1371 u123 123),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3320,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3975,Z886,Z886⟩,Z1547,Z2396⟩,⟨⟨(R u1 Z377 1),Z3517,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z4058,Z1039,Z1039⟩,(R u107 (R u100 Z1780 100) 107),(R u54 Z2554 54)⟩,⟨⟨Z564,Z3732,Z564,Z564⟩,Z1237,(R u7 Z1977 7),Z2713⟩,⟨⟨Z709,Z3884,Z709,Z709⟩,(R Z1424 u96 96),Z2285,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z188,Z3375,Z188,Z188⟩,⟨Z921,Z3997,Z921,Z921⟩,(R Z1585 u96 96),Z2424⟩,⟨⟨Z433,Z3566,Z433,Z433⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4082,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R (R u100 Z1849 100) u108 108),Z2613⟩,⟨⟨(R Z602 u5 5),Z3776,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1293 u28 28) u58 58),(R u120 Z2040 120),(R u54 Z2770 54)⟩,⟨⟨(R u32 Z755 32),Z3910,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1466,(R (R Z2327 u105 105) u125 125),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3418,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z4015,Z951,Z951⟩,(R u65 Z1670 65),Z2475⟩,⟨⟨Z468,Z3614,Z468,Z468⟩,⟨(R u7 Z1127 7),Z4133,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1884,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1333,(R u44 Z2121 44),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z808 1),Z3934,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,Z2346,(R (R Z3210 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3293,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3961,Z860,Z860⟩,Z1534,Z2376⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3486,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z4042,Z1003,Z1003⟩,(R u100 Z1731 100),(R u121 Z2523 121)⟩,⟨⟨Z527,Z3690,Z527,Z527⟩,⟨(R u120 Z1202 120),Z4157,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1944 70),Z2688⟩,⟨⟨(R u70 Z679 70),Z3868,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3979,Z895,Z895⟩,Z1553,Z2410⟩,⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1048,Z4063,Z1048,Z1048⟩,(R u107 Z1789 107),Z2577⟩,⟨⟨(R Z575 u108 108),Z3739,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u121 Z1252 121),(R u71 Z1993 71),Z2742⟩,⟨⟨(R u71 Z721 71),Z3897,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1436,Z2297,Z3052⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z929,Z4001,Z929,Z929⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2435⟩,⟨⟨Z442,Z3572,Z442,Z442⟩,⟨(R u70 Z1095 70),Z4087,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1854,(R Z2619 u59 59)⟩,⟨⟨Z612,Z3784,Z612,Z612⟩,Z1297,(R u120 (R u100 Z2049 100) 120),(R (R u54 Z2779 54) u56 56)⟩,⟨⟨Z772,Z3918,Z772,Z772⟩,(R Z1477 u125 125),Z2331,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3434,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z972 u28 28),Z4021,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u65 Z1682 65),Z2485⟩,⟨⟨Z474,Z3620,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4138,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1892,Z2656⟩,⟨⟨(R u6 Z644 6),Z3825,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1346 u28 28) u59 59),(R u44 Z2130 44),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z821 65),Z3938,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1496 32),Z2356,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3301 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3965,Z872,Z872⟩,(R u32 Z1538 32),Z2380⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3495,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1019,Z4047,Z1019,Z1019⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨Z538,Z3701,Z538,Z538⟩,⟨(R u57 Z1223 57),Z4165,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1958,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u7 Z691 7),Z3876,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,(R u44 Z2242 44),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3337,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3983,Z900,Z900⟩,Z1575,(R u107 Z2414 107)⟩,⟨⟨(R u65 Z402 65),Z3548,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1060 6),Z4070,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1831 100),(R Z2591 u122 122)⟩,⟨⟨(R Z579 u108 108),Z3752,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3902,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1453,Z2302,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z4005,Z937,Z937⟩,Z1640,(R u44 Z2448 44)⟩,⟨⟨Z451,Z3579,Z451,Z451⟩,⟨Z1110,Z4115,Z1110,Z1110⟩,Z1864,Z2627⟩,⟨⟨Z619,Z3792,Z619,Z619⟩,Z1309,(R u57 Z2072 57),Z2820⟩,⟨⟨(R Z790 u96 96),Z3924,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1481,Z2336,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3445,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z977 u28 28),Z4026,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1699,(R u57 Z2490 57)⟩,⟨⟨(R Z499 u43 43),Z3633,(R Z499 u43 43),(R Z499 u43 43)⟩,⟨(R u71 Z1150 71),Z4142,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1902 u69 69),(R u100 Z2676 100)⟩,⟨⟨(R u6 Z651 6),Z3837,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1350,Z2161,Z2844⟩,⟨⟨(R u65 Z830 65),Z3943,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2360,(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3258 u123 123) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z840,Z3948,Z840,Z840⟩,Z1525,Z2366⟩,⟨⟨(R u71 Z309 71),Z3467,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z989,Z4032,Z989,Z989⟩,(R u100 Z1720 100),(R u57 Z2502 57)⟩,⟨⟨(R u107 Z507 107),Z3645,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1158,Z4148,Z1158,Z1158⟩,(R u54 (R u6 Z1915 6) 54),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z667 70),Z3859,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1360,(R (R Z2168 u105 105) u122 122),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3317,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3970,Z880,Z880⟩,(R u32 Z1544 32),Z2386⟩,⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z4055,Z1034,Z1034⟩,(R u100 Z1775 100),Z2545⟩,⟨⟨Z556,Z3725,Z556,Z556⟩,(R u57 Z1232 57),(R u7 Z1973 7),(R u54 Z2706 54)⟩,⟨⟨(R u7 Z701 7),Z3881,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,Z2280,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨Z913,Z3988,Z913,Z913⟩,(R Z1582 u96 96),(R u107 Z2420 107)⟩,⟨⟨Z421,Z3560,Z421,Z421⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4076,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R (R u100 Z1846 100) u108 108),Z2598⟩,⟨⟨Z596,Z3762,Z596,Z596⟩,Z1277,Z2011,(R u54 Z2760 54)⟩,⟨⟨(R u32 Z745 32),Z3907,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1460,(R (R Z2323 u105 105) u125 125),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3413,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z948,Z4012,Z948,Z948⟩,(R u1 Z1653 1),Z2469⟩,⟨⟨Z460,Z3595,Z460,Z460⟩,⟨(R u7 Z1122 7),Z4121,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1880,(R Z2642 u123 123)⟩,⟨⟨(R Z630 u69 69),Z3810,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1320 u122 122),Z2117,(R Z2830 u56 56)⟩,⟨⟨(R u1 Z802 1),Z3929,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2342,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3263 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3952,Z854,Z854⟩,(R Z1530 u96 96),Z2371⟩,⟨⟨(R u71 Z313 71),Z3472,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z4039,Z1000,Z1000⟩,Z1725,(R u121 Z2516 121)⟩,⟨⟨(R u107 Z516 107),Z3665,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R Z1186 u56 56),Z4153,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1935 70),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u70 Z674 70),Z3863,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1372 u123 123),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3976,Z889,Z889⟩,Z1549,Z2398⟩,⟨⟨(R u1 Z379 1),Z3519,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4060,Z1041,Z1041⟩,(R u107 Z1783 107),(R u54 Z2560 54)⟩,⟨⟨Z565,Z3733,Z565,Z565⟩,(R u121 Z1246 121),(R u7 Z1978 7),Z2726⟩,⟨⟨(R u71 Z714 71),Z3885,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1426 u96 96),Z2289,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3376,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3998,Z925,Z925⟩,(R u32 Z1589 32),(R u107 Z2425 107)⟩,⟨⟨Z434,Z3568,Z434,Z434⟩,⟨(R u70 Z1086 70),Z4083,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R u100 Z1850 100) u108 108),(R Z2615 u59 59)⟩,⟨⟨(R Z606 u5 5),Z3778,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1294 u58 58),(R u120 (R u100 Z2043 100) 120),(R u54 Z2771 54)⟩,⟨⟨(R u32 Z758 32),Z3911,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1468,(R (R Z2328 u105 105) u125 125),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3424,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z4016,Z952,Z952⟩,(R u65 Z1673 65),(R Z2482 u108 108)⟩,⟨⟨Z469,Z3615,Z469,Z469⟩,⟨(R u7 Z1129 7),Z4134,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,Z2647⟩,⟨⟨(R u6 Z638 6),Z3820,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1336,Z2124,(R u120 Z2836 120)⟩,⟨⟨(R u1 Z809 1),Z3935,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1492 32),Z2348,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3295 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3962,Z863,Z863⟩,(R u32 Z1535 32),Z2377⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3488,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z4043,Z1004,Z1004⟩,(R u100 Z1733 100),(R u121 Z2525 121)⟩,⟨⟨Z528,Z3691,Z528,Z528⟩,⟨(R Z1210 u96 96),Z4159,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1946 70),(R u100 Z2689 100)⟩,⟨⟨Z682,Z3873,Z682,Z682⟩,Z1404,(R u44 Z2235 44),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3980,Z896,Z896⟩,Z1571,Z2411⟩,⟨⟨Z391,Z3545,Z391,Z391⟩,⟨(R Z1051 u69 69),Z4066,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1826 100),Z2583⟩,⟨⟨(R Z576 u108 108),Z3741,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u121 Z1255 121),(R u71 Z1994 71),Z2745⟩,⟨⟨(R u71 Z723 71),Z3898,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1450,Z2299,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z931,Z4002,Z931,Z931⟩,(R (R u32 Z1611 32) u64 64),(R u44 Z2436 44)⟩,⟨⟨Z443,Z3574,Z443,Z443⟩,⟨(R u70 Z1097 70),Z4088,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1857,(R Z2620 u59 59)⟩,⟨⟨Z613,Z3786,Z613,Z613⟩,Z1303,(R u120 Z2051 120),Z2806⟩,⟨⟨Z778,Z3921,Z778,Z778⟩,(R Z1478 u125 125),Z2332,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3437,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z973 u28 28),Z4023,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u65 Z1685 65),(R Z2486 u108 108)⟩,⟨⟨Z477,Z3625,Z477,Z477⟩,⟨(R u71 Z1144 71),Z4139,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1895,Z2662⟩,⟨⟨(R u6 Z647 6),Z3830,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1347 u28 28) u59 59),(R u44 Z2132 44),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1497 32),Z2357,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3302,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3966,Z873,Z873⟩,(R u32 Z1539 32),Z2381⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3498,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z4048,Z1022,Z1022⟩,Z1758,(R u121 Z2532 121)⟩,⟨⟨(R u44 Z540 44),Z3707,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1225 57),Z4166,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1962 7),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z694 7),Z3877,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3339,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3984,Z902,Z902⟩,Z1576,(R u107 Z2415 107)⟩,⟨⟨(R u65 Z405 65),Z3550,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z4071,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1832 100),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z580,Z3756,Z580,Z580⟩,(R u121 Z1261 121),(R u71 Z2002 71),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3903,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1454,Z2304,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3390,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z4006,Z939,Z939⟩,(R u1 Z1644 1),(R Z2459 u64 64)⟩,⟨⟨Z453,Z3589,Z453,Z453⟩,⟨(R u7 Z1113 7),Z4116,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1866,Z2632⟩,⟨⟨Z622,Z3803,Z622,Z622⟩,Z1312,(R u57 Z2074 57),Z2821⟩,⟨⟨(R Z791 u96 96),Z3925,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1482 32),Z2337,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3446,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z980,Z4027,Z980,Z980⟩,Z1701,(R u57 Z2493 57)⟩,⟨⟨Z501,Z3635,Z501,Z501⟩,⟨(R u71 Z1152 71),Z4144,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1904 u69 69),Z2677⟩,⟨⟨(R u6 Z653 6),Z3840,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1351,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2845⟩,⟨⟨(R u65 Z832 65),Z3944,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,Z2361,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3259 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3949,Z845,Z845⟩,Z1526,Z2367⟩,⟨⟨(R u71 Z310 71),Z3469,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z991,Z4033,Z991,Z991⟩,(R u100 Z1721 100),(R u57 Z2503 57)⟩,⟨⟨(R u107 Z510 107),Z3651,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1163,Z4150,Z1163,Z1163⟩,(R u54 (R u6 Z1921 6) 54),Z2682⟩,⟨⟨(R u70 Z668 70),Z3860,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,(R (R Z2169 u108 108) u122 122),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3318,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3973,Z882,Z882⟩,Z1545,Z2390⟩,⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4056,Z1035,Z1035⟩,(R u107 (R u100 Z1777 100) 107),(R u54 Z2548 54)⟩,⟨⟨Z559,Z3727,Z559,Z559⟩,(R u57 Z1234 57),(R u7 Z1974 7),(R u54 Z2707 54)⟩,⟨⟨(R u7 Z704 7),Z3882,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1422 u96 96),Z2281,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3372,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z916,Z3993,Z916,Z916⟩,(R Z1583 u96 96),(R u107 Z2421 107)⟩,⟨⟨Z424,Z3563,Z424,Z424⟩,⟨(R u6 Z1074 6),Z4079,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R u100 Z1847 100) u108 108),Z2601⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2034 u36 36) u56 56),(R u54 Z2761 54)⟩,⟨⟨(R u32 Z749 32),Z3908,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1462,(R (R Z2325 u105 105) u125 125),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z949,Z4013,Z949,Z949⟩,(R u1 Z1659 1),Z2470⟩,⟨⟨Z463,Z3596,Z463,Z463⟩,⟨(R u7 Z1124 7),Z4122,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1881,(R Z2644 u123 123)⟩,⟨⟨(R Z631 u69 69),Z3811,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1321 u122 122),(R u44 Z2118 44),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z804 1),Z3930,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2343,(R (R Z3208 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3291,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3957,Z856,Z856⟩,(R Z1531 u96 96),Z2372⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3477,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z4040,Z1001,Z1001⟩,Z1727,(R u121 Z2519 121)⟩,⟨⟨(R u107 Z519 107),Z3670,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u120 Z1193 120),Z4155,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1938 70),(R u120 Z2686 120)⟩,⟨⟨(R u70 Z676 70),Z3864,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1373 u123 123),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3323,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3977,Z892,Z892⟩,Z1550,(R Z2404 u43 43)⟩,⟨⟨(R u1 Z383 1),Z3521,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z4061,Z1043,Z1043⟩,Z1784,(R Z2565 u58 58)⟩,⟨⟨Z567,Z3735,Z567,Z567⟩,(R u121 Z1249 121),(R u71 Z1988 71),Z2738⟩,⟨⟨(R u71 Z717 71),Z3886,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1427 u96 96),Z2291,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3378,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z926,Z3999,Z926,Z926⟩,(R u32 Z1601 32),(R u107 Z2427 107)⟩,⟨⟨Z437,Z3569,Z437,Z437⟩,⟨(R u70 Z1089 70),Z4084,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R u100 Z1851 100) u108 108),(R Z2616 u59 59)⟩,⟨⟨Z609,Z3780,Z609,Z609⟩,(R (R Z1295 u28 28) u58 58),(R u120 Z2045 120),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨Z761,Z3912,Z761,Z761⟩,Z1471,Z2329,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3425,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z958,Z4017,Z958,Z958⟩,(R u65 Z1676 65),(R Z2483 u108 108)⟩,⟨⟨Z472,Z3616,Z472,Z472⟩,⟨(R u7 Z1130 7),Z4135,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1889,Z2649⟩,⟨⟨(R u6 Z641 6),Z3823,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1344 u28 28) u59 59),Z2126,(R u120 Z2837 120)⟩,⟨⟨(R u1 Z811 1),Z3936,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1493 32),Z2351,Z3225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3963,Z866,Z866⟩,(R u32 Z1536 32),Z2378⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3489,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1013,Z4045,Z1013,Z1013⟩,Z1736,(R u121 Z2528 121)⟩,⟨⟨(R u44 Z531 44),Z3696,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1216,Z4160,Z1216,Z1216⟩,(R u70 Z1949 70),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,Z1405,(R u44 Z2236 44),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3333,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3981,Z897,Z897⟩,Z1572,Z2412⟩,⟨⟨(R u65 Z396 65),Z3546,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4068,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1828 100),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R Z577 u108 108),Z3746,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u121 Z1257 121),(R u71 Z1997 71),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3900,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1451,Z2300,Z3096⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3385,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z933,Z4003,Z933,Z933⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2439⟩,⟨⟨Z448,Z3575,Z448,Z448⟩,⟨(R u70 Z1100 70),Z4089,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1860,Z2623⟩,⟨⟨Z616,Z3787,Z616,Z616⟩,Z1306,(R u120 (R u100 Z2054 100) 120),Z2817⟩,⟨⟨(R Z786 u96 96),Z3922,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1479 u125 125),Z2333,Z3158⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3441,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z975 u28 28),Z4024,(R Z975 u28 28),(R Z975 u28 28)⟩,(R Z1687 u105 105),(R Z2487 u108 108)⟩,⟨⟨Z480,Z3629,Z480,Z480⟩,⟨(R u71 Z1146 71),Z4140,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1900 u69 69),(R u120 Z2674 120)⟩,⟨⟨(R u6 Z648 6),Z3833,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1348 u59 59),Z2135,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z826 65),Z3941,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1499,Z2358,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z3304 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3967,Z875,Z875⟩,(R u32 Z1540 32),Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3500,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z4049,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1768 u36 36) u43 43),Z2537⟩,⟨⟨(R Z548 u28 28),Z3708,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R u57 Z1226 57),Z4167,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1967 7),Z2700⟩,⟨⟨(R u7 Z695 7),Z3878,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R u44 (R (R Z2247 u36 36) u43 43) 44),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z3985,Z903,Z903⟩,Z1578,Z2416⟩,⟨⟨(R u65 Z408 65),Z3553,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1065 6),Z4072,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1835 100),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z584,Z3757,Z584,Z584⟩,Z1263,(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,Z2306,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3408,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,Z4009,Z942,Z942⟩,(R u1 Z1647 1),Z2463⟩,⟨⟨Z454,Z3591,Z454,Z454⟩,⟨(R u7 Z1116 7),Z4117,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1869,Z2633⟩,⟨⟨Z625,Z3805,Z625,Z625⟩,(R Z1317 u122 122),(R u57 Z2081 57),Z2823⟩,⟨⟨Z792,Z3926,Z792,Z792⟩,(R u32 Z1484 32),Z2339,Z3200⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3452,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z4029,Z982,Z982⟩,Z1710,(R u57 Z2496 57)⟩,⟨⟨Z503,Z3641,Z503,Z503⟩,⟨(R u71 Z1153 71),Z4145,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,(R u120 Z2678 120)⟩,⟨⟨Z656,Z3841,Z656,Z656⟩,Z1353,(R (R Z2165 u105 105) u108 108),Z2846⟩,⟨⟨(R u65 Z834 65),Z3945,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1514,Z2362,Z3246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
