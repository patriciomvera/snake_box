import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2441057 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (lf 8781505959783715651750) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 117658348609682) (lf 102266661453876) (lf 117658348609682) (lf 117658348609682)) (lf 105015642742935) (lf 5704933395) (lf 140203907735787)) (node (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 136903762043081) (lf 210015244632126)) (node (lf 792726454291169416) (lf 55531042054213) (lf 193520355442768) (lf 3440941))) (node (node (node (lf 1679533) (lf 3449251) (lf 1679533) (lf 1679533)) (lf 3691421747) (lf 14027432133) (lf 68726792478821)) (node (node (lf 120407194820755) (lf 125356540198966) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297257) (lf 1744981) (lf 7584194641)) (node (lf 15235113123) (lf 34638576148527) (lf 121510733373595) (lf 141304224751857)) (node (lf 129204227498147) (lf 1630279) (lf 15369789603) (lf 3522875))) (node (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 7449731143) (lf 139104127639781)) (node (node (lf 12684861595) (lf 116561655005256) (lf 12684861595) (lf 12684861595)) (lf 103916399648939) (lf 990910679573217428) (lf 811091)) (node (lf 125905692598437) (lf 4228358177) (lf 995415378645057692) (lf 3547567)) (node (lf 4094009381) (lf 48933703852101) (lf 909411) (lf 3342667))) (node (node (node (lf 117110136283283) (lf 2064508) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447573) (lf 7583965263) (lf 9298240007367613317292)) (node (node (lf 4228112407) (lf 139652204838996) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 999917878962176150) (lf 25502392428)) (node (lf 95668787273890) (lf 6644392003) (lf 69825364451359) (lf 3227925)) (node (lf 4228259887) (lf 972891882211819656) (lf 598057) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 7583703087) (lf 1053962173398221003) (lf 131407411962059)) (node (node (lf 50031738724379) (lf 119858847760436) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 6107586627) (lf 140203907735727)) (node (node (lf 3422871587) (lf 138554169589866) (lf 3422871587) (lf 3422871587)) (lf 1135011022429913244) (lf 136354006204616) (lf 141304358887647)) (node (lf 1400875) (lf 117111478853827) (lf 1859683) (lf 3375413))) (node (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (lf 3959873587) (lf 15906480325) (lf 68726792478765)) (node (node (lf 981871590655615122) (lf 138550679928886) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858475176) (lf 1531270608053633044) (lf 132507192107217)) (node (lf 55528894275619) (lf 105015911309487) (lf 999920078253867162) (lf 141304157634800)) (node (lf 129205167055019) (lf 12027664488512367419458) (lf 1876069) (lf 3440961))) (node (node (node (lf 12013723795) (lf 1376296) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 14966989007) (lf 139104127639725)) (node (node (lf 12684861589) (lf 128656283091016) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 1761367) (lf 1859795)) (node (lf 1026915284316102818) (lf 1441185969646010400) (lf 1826911) (lf 3244301)) (node (lf 11611234469) (lf 110514274869385) (lf 581671) (lf 3375445))) (node (node (node (lf 116560313360530) (lf 102265856147496) (lf 116560313360530) (lf 116560313360530)) (lf 846777897163571348) (lf 12396716465226540220488) (lf 62129856929839)) (node (node (lf 10671579287) (lf 131955757547606) (lf 10671579287) (lf 10671579287)) (lf 4094074925) (lf 1777753) (lf 208915598770236)) (node (lf 1384489) (lf 15235326147) (lf 122610245099679) (lf 3277079)) (node (lf 4228243495) (lf 58829979639883) (lf 8121000009) (lf 3490145)))) (node (node (node (node (lf 1376393) (lf 3424627) (lf 1376393) (lf 1376393)) (lf 11216124826914795126824) (lf 5167996997) (lf 1071986469458690250)) (node (node (lf 10404368998033204142098) (lf 136351522422836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 14295916739) (lf 1144046262788374702)) (node (node (lf 11208532131) (lf 139654083887216) (lf 11208532131) (lf 11208532131)) (lf 4228341815) (lf 1558297154224275482) (lf 140754603065566)) (node (lf 58827831894059) (lf 125908377182403) (lf 6778806307) (lf 3522869))) (node (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 5436465227) (lf 68726792429645)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (lf 94902964506261946789871642) (lf 121510330785989) (lf 141303419347153)) (node (lf 10773348923201055662114) (lf 140200551866527) (lf 121510733455565) (lf 3219847)) (node (lf 1053944579064430763) (lf 118211393151171) (lf 130307497681061) (lf 3195205))) (node (node (node (lf 7748434236364146507923) (lf 1638472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363446580124630417428) (lf 16040714443) (lf 139104396091597)) (node (node (lf 1302559) (lf 139651399532616) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 12617996333166656897046) (lf 2039929)) (node (lf 3691323431) (lf 1597507) (lf 6376087583) (lf 3162383)) (node (lf 12685025453) (lf 119311039013061) (lf 991333) (lf 3359063))) (node (node (node (lf 47832447049751) (lf 119858042454056) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 14966579351) (lf 125358956118106) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 5973401673) (lf 139104127525053)) (node (lf 92919941079177) (lf 14161633475) (lf 140202699579551) (lf 3244315)) (node (lf 12819243183) (lf 113813212455107) (lf 13282196226605524254760) (lf 3424613)))) (node (node (node (node (lf 630829) (lf 3252619) (lf 630829) (lf 630829)) (lf 97318457409704) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 14430134419) (lf 1974385)) (node (lf 11476983971) (lf 4228309023) (lf 122610379350219) (lf 140203706269886)) (node (lf 96218878664867) (lf 125908377247941) (lf 7181459523) (lf 3522871))) (node (node (node (lf 3422740499) (lf 3539325) (lf 3422740499) (lf 3422740499)) (lf 12148170915) (lf 5302214727) (lf 132507057873125)) (node (node (lf 2214830101) (lf 131953878499386) (lf 2214830101) (lf 2214830101)) (lf 11584825526706189451290) (lf 121510599237781) (lf 1085498367919390896)) (node (lf 99517413499043) (lf 1144019321196298414) (lf 139103053766813) (lf 3350935)) (node (lf 3020251173) (lf 117661570228418) (lf 129757741858980) (lf 3162443))) (node (node (node (lf 1243022086335799314) (lf 1867876) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 101716973740197) (lf 8781650092566125297862) (lf 9298240007368016167116)) (node (node (lf 6375612447) (lf 128657088397396) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 122610110881943) (lf 17181909176)) (node (lf 96218610196643) (lf 6644342851) (lf 8523604047) (lf 3293455)) (node (lf 15906349229) (lf 972891882211819716) (lf 925769) (lf 3359067))) (node (node (node (lf 118208171532435) (lf 136350717116456) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835849238) (lf 1728595) (lf 69826438324303)) (node (node (lf 270367) (lf 139652607492186) (lf 270367) (lf 270367)) (lf 103916399665309) (lf 66526426865737) (lf 139104060407996)) (node (lf 101716168319113) (lf 46734143692867) (lf 1144036915530023070) (lf 3162411)) (node (lf 16040452267) (lf 129206375243971) (lf 13355938164705535475786) (lf 3211625))))) (node (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (lf 1450033) (lf 129207314768067) (lf 131407546245291)) (node (node (lf 117659959222418) (lf 109963242962996) (lf 117659959222418) (lf 117659959222418)) (lf 855785096552530086) (lf 6107619411) (lf 132507192090831)) (node (node (lf 2617548835) (lf 139653278580836) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 136903762026697) (lf 210015244501054)) (node (lf 828755251310133384) (lf 55531042086981) (lf 193520355442720) (lf 3178801))) (node (node (node (lf 13691617436) (lf 3473785) (lf 13691617436) (lf 13691617436)) (lf 3959857203) (lf 14832771277) (lf 59930565189709)) (node (node (lf 120409073901723) (lf 128655075131446) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 48933972369429) (lf 7584194609)) (node (lf 8338730055520019054755) (lf 34638576148511) (lf 122610245066907) (lf 141304291885304)) (node (lf 129205167038635) (lf 5839069255) (lf 15772442819) (lf 3350935))) (node (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (lf 12550824099) (lf 7449862223) (lf 130307900350669)) (node (node (lf 14832345243) (lf 117661166649416) (lf 14832345243) (lf 14832345243)) (lf 103916399648923) (lf 972894631594852500) (lf 811059)) (node (lf 125906229469349) (lf 4228325409) (lf 1135028616763703452) (lf 3383707)) (node (lf 7315365933) (lf 5436416069) (lf 811079) (lf 3178833))) (node (node (node (lf 117110136348821) (lf 2080894) (lf 117110136348821) (lf 117110136348821)) (lf 101716973625493) (lf 5436448841) (lf 1957999)) (node (node (lf 6375596055) (lf 119861129461846) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 972895731106496662) (lf 208915598770236)) (node (lf 100066833784994) (lf 13356277955) (lf 69825364418639) (lf 3277077)) (node (lf 7449485359) (lf 972891882211803272) (lf 8121098341) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 3288703017) (lf 1053962173263995074) (lf 131407411962027)) (node (node (lf 50031738740763) (lf 125356405981236) (lf 50031738740763) (lf 50031738740763)) (lf 855784546461073558) (lf 6107586579) (lf 140203773485263)) (node (node (lf 6644097059) (lf 139653681234026) (lf 6644097059) (lf 6644097059)) (lf 1135011022429847708) (lf 1794139) (lf 141304358887615)) (node (lf 58827026571307) (lf 125907571876035) (lf 827491) (lf 3391797))) (node (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (lf 3691405347) (lf 15906611405) (lf 68727060930661)) (node (node (lf 981886983952629915) (lf 139650191573046) (lf 981886983952629915) (lf 981886983952629915)) (lf 136351858458792) (lf 1531272257522401300) (lf 132507192107185)) (node (lf 29140078370853) (lf 105015911309471) (lf 999920078253801626) (lf 3162371)) (node (lf 129205167022243) (lf 113812943986883) (lf 59930162520133) (lf 3522881))) (node (node (node (lf 14161207443) (lf 1474612) (lf 14161207443) (lf 14161207443)) (lf 33538661834773) (lf 16040730831) (lf 139104396091621)) (node (node (lf 14832345237) (lf 131954818023496) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 52232641470535) (lf 1859763)) (node (lf 1026919682362613922) (lf 1441185969645944864) (lf 6376087639) (lf 3260685)) (node (lf 12684992683) (lf 119311039013063) (lf 7449894983) (lf 3391829))) (node (node (node (lf 116560313417877) (lf 109962437656616) (lf 116560313417877) (lf 116560313417877)) (lf 828761849185206420) (lf 114912858317001) (lf 8523751535)) (node (node (lf 12819095707) (lf 136353804124246) (lf 12819095707) (lf 12819095707)) (lf 4094074909) (lf 5973401685) (lf 141304224653533)) (node (lf 3288670245) (lf 13624729795) (lf 140202699612367) (lf 3326231)) (node (lf 7449600047) (lf 58829979607107) (lf 8120999977) (lf 3514795)))) (node (node (node (node (lf 1638537) (lf 3473779) (lf 1638537) (lf 1638537)) (lf 132503030849709) (lf 7315497035) (lf 1071986469458690218)) (node (node (lf 87421711769747) (lf 138550545711156) (lf 87421711769747) (lf 87421711769747)) (lf 3825655849) (lf 14295916691) (lf 1080995317913600174)) (node (node (lf 11476967587) (lf 138555109113976) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 1558297154224209946) (lf 140754603065534)) (node (lf 58827831861283) (lf 117111747322053) (lf 876643) (lf 3359031))) (node (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 5436465223) (lf 68726792429613)) (node (node (lf 2214830107) (lf 119859250413626) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051498) (lf 121510330785941) (lf 141303419347121)) (node (lf 95119098552483) (lf 140200551833775) (lf 139103053766869) (lf 3227907)) (node (lf 1053944578930204834) (lf 113263121064130) (lf 125909316706469) (lf 3227973))) (node (node (node (lf 1220629) (lf 1736788) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 14966972615) (lf 139104396091565)) (node (node (lf 2214846491) (lf 117661971955796) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 12617969311018801217558) (lf 206716306915384)) (node (lf 3691307043) (lf 4765294659) (lf 6376054863) (lf 3211535)) (node (lf 15906250925) (lf 114912455598217) (lf 827465) (lf 3408215))) (node (node (node (lf 1252030385236402194) (lf 125355600674856) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 11437260579666835947558) (lf 114912791199944) (lf 8523735147)) (node (node (lf 14966841503) (lf 131956025983066) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 8120901719) (lf 140754468831452)) (node (lf 101716168335497) (lf 15235375299) (lf 1144036915530088654) (lf 3277083)) (node (lf 16040468655) (lf 120410416455883) (lf 1925227) (lf 3408231)))) (node (node (node (node (lf 147339658756124) (lf 3375481) (lf 147339658756124) (lf 147339658756124)) (lf 131953275027628) (lf 13758980293) (lf 1941613)) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (lf 8120639529) (lf 14698569923) (lf 7584211053)) (node (lf 12013854883) (lf 8523341879) (lf 122610379350171) (lf 141304359002361)) (node (lf 102816082665643) (lf 954875284611965122) (lf 7181459491) (lf 3359035))) (node (node (node (lf 3422773267) (lf 3359103) (lf 3422773267) (lf 3422773267)) (lf 12148170899) (lf 6375989323) (lf 139104396091627)) (node (node (lf 4093911069) (lf 136351925076026) (lf 4093911069) (lf 4093911069)) (lf 105016045559987) (lf 119311307415701) (lf 9445818464107209818288)) (node (lf 125905692565667) (lf 1144019321196298398) (lf 139103053717709) (lf 3416479)) (node (lf 7315234859) (lf 1646665) (lf 125909249589412) (lf 3195211))) (node (node (node (lf 1243039678521843730) (lf 1917034) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 101716973740181) (lf 1712209) (lf 9298240007368016167084)) (node (node (lf 2080595991) (lf 131955623329876) (lf 2080595991) (lf 2080595991)) (lf 4094124085) (lf 122609976631447) (lf 140754200232120)) (node (lf 100616656707747) (lf 5033746499) (lf 8523603999) (lf 3326223)) (node (lf 8707709976289488486564) (lf 7969930299079227113608) (lf 925737) (lf 3391835))) (node (node (node (lf 118209782145171) (lf 138549740404776) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957911) (lf 5839167571) (lf 69826438324271)) (node (node (lf 270365) (lf 128658162139236) (lf 270365) (lf 270365)) (lf 139100906021045) (lf 8120901705) (lf 2089087)) (node (lf 101716705222793) (lf 46734412128323) (lf 1144036915261587614) (lf 3195179)) (node (lf 12819226791) (lf 129207314784459) (lf 13355938164705535475754) (lf 3359083))))) (node (node (node (node (node (lf 548899) (lf 3342701) (lf 548899) (lf 548899)) (lf 3288719405) (lf 981897982156300482) (lf 130307900334251)) (node (node (lf 117659959279767) (lf 116560312827956) (lf 117659959279767) (lf 117659959279767)) (lf 855785096552530070) (lf 5839151171) (lf 132507192090799)) (node (node (lf 2885984291) (lf 131957099724906) (lf 2885984291) (lf 2885984291)) (lf 851282596235411612) (lf 119311374647496) (lf 1720444884026638398)) (node (lf 828759099802173576) (lf 11953868503918762827842) (lf 193520355377184) (lf 3227955))) (node (node (node (lf 148439304618014) (lf 3506553) (lf 148439304618014) (lf 148439304618014)) (lf 3557187619) (lf 15906513101) (lf 59930565189677)) (node (node (lf 120409073868947) (lf 131953610063926) (lf 120409073868947) (lf 120409073868947)) (lf 101717040857256) (lf 1531272257522516036) (lf 13577312605488510795824)) (node (lf 1351717) (lf 69823216705591) (lf 122610245001371) (lf 141304291885296)) (node (lf 102816082649251) (lf 5839052867) (lf 15772442787) (lf 3375425))) (node (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 14027448523) (lf 130307900350637)) (node (node (lf 10805813397) (lf 119860189937736) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 990909030104334484) (lf 679987)) (node (lf 125906229502117) (lf 4094042145) (lf 1135028616763637916) (lf 3178765)) (node (lf 90673421238059478307651620) (lf 114912455614661) (lf 811047) (lf 3211601))) (node (node (node (lf 98966516703378) (lf 98967321215016) (lf 98966516703378) (lf 98966516703378)) (lf 103915996881045) (lf 7583965261) (lf 7584211051)) (node (node (lf 12819112095) (lf 125358687682646) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 999917878962077846) (lf 25502392380)) (node (lf 100067236446375) (lf 13624713411) (lf 122610245099727) (lf 3211543)) (node (lf 3154468903) (lf 1663051) (lf 7584129097) (lf 3408225)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (lf 7583703085) (lf 1679437) (lf 131407411765419)) (node (node (lf 50031738707987) (lf 128654940913716) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 14430150867) (lf 140203773485231)) (node (node (lf 3422904355) (lf 136355548954736) (lf 3422904355) (lf 3422904355)) (lf 1135011022027194524) (lf 52232909840411) (lf 141304358756543)) (node (lf 58827831877675) (lf 117111747289283) (lf 7181475939) (lf 3424565))) (node (node (node (lf 13825851550) (lf 3375485) (lf 13825851550) (lf 13825851550)) (lf 3691405331) (lf 8707854109071898132676) (lf 68727060930637)) (node (node (lf 981886983818403986) (lf 109963645616186) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 119311307530437) (lf 141303419363537)) (node (lf 55528894308389) (lf 140200551866551) (lf 990912328639266970) (lf 3187075)) (node (lf 837765199746654370) (lf 118210990497987) (lf 13134568224772871192612) (lf 3547567))) (node (node (node (lf 12013756563) (lf 1490998) (lf 12013756563) (lf 12013756563)) (lf 11363464596172608782372) (lf 13893198023) (lf 132507057823949)) (node (node (lf 14832607389) (lf 136352864600136) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 52232641372183) (lf 1728691)) (node (lf 1026919682631049378) (lf 1441185969377509408) (lf 6376087631) (lf 3293453)) (node (lf 15906218155) (lf 114912455614601) (lf 1612349146315407398) (lf 3424597))) (node (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 132505178595533) (lf 7584211023)) (node (node (lf 14966579355) (lf 138552827412566) (lf 14966579355) (lf 14966579355)) (lf 8389107765) (lf 48934106603593) (lf 141304224653501)) (node (lf 97318121824421) (lf 14161600707) (lf 140202699612319) (lf 3162395)) (node (lf 11879702699) (lf 12175256455500821782594) (lf 6778593321) (lf 3539297)))) (node (node (node (node (lf 368669) (lf 3506547) (lf 368669) (lf 368669)) (lf 132503030849705) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 8120639543) (lf 14698602707) (lf 1144046262788145326)) (node (node (lf 12013838499) (lf 139654620758136) (lf 12013838499) (lf 12013838499)) (lf 8523341883) (lf 1558295504352788506) (lf 140754602934462)) (node (lf 10994520702001000833058) (lf 125907840344261) (lf 811075) (lf 3408183))) (node (node (node (lf 3422724115) (lf 3473789) (lf 3422724115) (lf 3422724115)) (lf 12282405043) (lf 6376005711) (lf 110016382146554406048989228)) (node (node (lf 1946378261) (lf 125356808634426) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051482) (lf 117112149942421) (lf 1153054011731837136)) (node (lf 99517145063587) (lf 140200551833759) (lf 121510733455517) (lf 3260675)) (node (lf 1417261) (lf 117661167575234) (lf 130307497435301) (lf 3342661))) (node (node (node (lf 46732801122323) (lf 1753174) (lf 46732801122323) (lf 46732801122323)) (lf 11363464596172608667668) (lf 16040714439) (lf 139104127590605)) (node (node (lf 2214846487) (lf 119860995244116) (lf 2214846487) (lf 2214846487)) (lf 846779546229620890) (lf 12617996333166656798742) (lf 141303956054201)) (node (lf 3691372583) (lf 5033730115) (lf 8523604055) (lf 3244303)) (node (lf 12684992677) (lf 119310502109321) (lf 827433) (lf 3424599))) (node (node (node (lf 1252047977422446610) (lf 128654135607336) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 11437260579666835947542) (lf 131955422773452) (lf 7449960527)) (node (node (lf 8191210140627843104918) (lf 136354072559706) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 5973385289) (lf 140754468831420)) (node (lf 101716705222821) (lf 8338874188302428700867) (lf 1004422578034032798) (lf 3178789)) (node (lf 11745452199) (lf 129206509478091) (lf 59930565173323) (lf 3424615)))) (node (node (node (node (lf 1417373) (lf 3408249) (lf 1417373) (lf 1417373)) (lf 131953275027624) (lf 14832738507) (lf 62129722712165)) (node (node (lf 120409073885339) (lf 117659958689846) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 14698569875) (lf 62129856946225)) (node (lf 15235080355) (lf 8523341871) (lf 121510733439179) (lf 141304359002353)) (node (lf 129204361732267) (lf 1026932878649893058) (lf 15772459235) (lf 3391803))) (node (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (lf 12550856883) (lf 7449731147) (lf 132507057873101)) (node (node (lf 4093878293) (lf 138550948364346) (lf 4093878293) (lf 4093878293)) (lf 105016045559979) (lf 121510330671253) (lf 1153054011731607728)) (node (lf 125906229436579) (lf 1144019321196232862) (lf 139103053717661) (lf 3449251)) (node (lf 3288703013) (lf 44535120453701) (lf 1062975421309026468) (lf 3244363))) (node (node (node (lf 99516339626131) (lf 1966192) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995733) (lf 5436465229) (lf 8855504637150434525356)) (node (node (lf 4228112411) (lf 136353669906516) (lf 4228112411) (lf 4228112411)) (lf 4094124077) (lf 122609976533143) (lf 16711876792)) (node (lf 100617059377319) (lf 5570617411) (lf 69825364451415) (lf 3178773)) (node (lf 1433647) (lf 936859236700815496) (lf 991305) (lf 3440987))) (node (node (node (lf 118209782210711) (lf 139649252048936) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 6107603027) (lf 8523735119)) (node (node (lf 1319070) (lf 131956697071716) (lf 1319070) (lf 1319070)) (lf 139100906021037) (lf 119311441764553) (lf 69826438225983)) (node (lf 6789194545579406164104) (lf 55531042021443) (lf 6376071201) (lf 3260715)) (node (lf 16040452263) (lf 120410416439491) (lf 13355938164155175485482) (lf 3391851))))) (node (node (node (node (node (lf 141841429446674) (lf 3285391) (lf 141841429446674) (lf 141841429446674)) (lf 3288719401) (lf 1053955576194228418) (lf 130307900137643)) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 5839151123) (lf 140203907735759)) (node (node (lf 2886000675) (lf 136355146301546) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913260) (lf 136354006221000) (lf 1720444884026638398)) (node (lf 828759099802157192) (lf 11953940561512800755778) (lf 193519952724000) (lf 3277107))) (node (node (node (lf 1433759) (lf 3539321) (lf 1433759) (lf 1433759)) (lf 3557187603) (lf 14832738501) (lf 68726792478797)) (node (node (lf 837756402579759250) (lf 136351656640566) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858475188) (lf 1531272257522515988) (lf 141303419363565)) (node (lf 29139809902627) (lf 69823216705567) (lf 999920078253867210) (lf 141304291852528)) (node (lf 129204361715875) (lf 5839118407) (lf 1053967672365564066) (lf 3408193))) (node (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 14027448519) (lf 139104127639757)) (node (node (lf 14832378013) (lf 125357748158536) (lf 14832378013) (lf 14832378013)) (lf 105015911276715) (lf 990910679573102740) (lf 203416228479026)) (node (lf 810742502202319010) (lf 1441185969646010416) (lf 1135028616360984732) (lf 3195149)) (node (lf 11879686315) (lf 119310502125765) (lf 909383) (lf 3342673))) (node (node (node (lf 116558702747794) (lf 100066832859176) (lf 116558702747794) (lf 116558702747794)) (lf 846777897163571364) (lf 7583965257) (lf 69826572574827)) (node (node (lf 14966595743) (lf 128657222615126) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 999917328870719638) (lf 208915598770236)) (node (lf 100067236438178) (lf 14161584323) (lf 140202699612375) (lf 3227927)) (node (lf 7449468971) (lf 58829979623499) (lf 7584129065) (lf 3440993)))) (node (node (node (node (lf 13020446866) (lf 3391859) (lf 13020446866) (lf 13020446866)) (lf 7583703081) (lf 5436448843) (lf 129207851638955)) (node (node (lf 10404224882845128286226) (lf 131953475846196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655861) (lf 14698586323) (lf 1144046262788374734)) (node (node (lf 6644129827) (lf 138554572243056) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 1558297154224275530) (lf 140203773386943)) (node (lf 32438747488291) (lf 125907840311491) (lf 6778806339) (lf 3506485))) (node (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (lf 3959840803) (lf 1695823) (lf 68727060930605)) (node (node (lf 981886983952621714) (lf 116560715481146) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064487963) (lf 119311307530389) (lf 141303419363505)) (node (lf 55528894341157) (lf 140200551866543) (lf 999919527894007962) (lf 3195139)) (node (lf 1053937981860438178) (lf 118211393167559) (lf 130307497681093) (lf 3178821))) (node (node (node (lf 14161240211) (lf 1523770) (lf 14161240211) (lf 14161240211)) (lf 11363464596172608782356) (lf 14966972619) (lf 132507057823917)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221098) (lf 12617996333166656897094) (lf 15168323762)) (node (lf 1368103) (lf 1441184869865881632) (lf 8523604059) (lf 3326221)) (node (lf 11879686309) (lf 119310502125705) (lf 925797) (lf 3490133))) (node (node (node (lf 47832446984211) (lf 117659019165736) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 132505178595529) (lf 7584210991)) (node (node (lf 12819095703) (lf 139652339056726) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 66526426882133) (lf 141304224522429)) (node (lf 101716168335525) (lf 15235342531) (lf 140202699579599) (lf 3195163)) (node (lf 11879702695) (lf 12175328513094859710530) (lf 7583899689) (lf 3375461)))) (node (node (node (node (lf 630813) (lf 3539315) (lf 630813) (lf 630813)) (lf 132503030833321) (lf 7315497029) (lf 1062978719843958954)) (node (node (lf 120407194837147) (lf 102266795671606) (lf 120407194837147) (lf 120407194837147)) (lf 3825639465) (lf 14430134467) (lf 1144045712696787118)) (node (node (lf 15235063971) (lf 139654889193596) (lf 15235063971) (lf 15235063971)) (lf 4228309039) (lf 12765570287405265141786) (lf 1153061708313116862)) (node (lf 10994736874783114616866) (lf 125908377215173) (lf 811043) (lf 3424567))) (node (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 7449747535) (lf 110016824881924623227781164)) (node (node (lf 4093878299) (lf 128655343566906) (lf 4093878299) (lf 4093878299)) (lf 11584834534455803985946) (lf 121510599237829) (lf 1153054011731837104)) (node (lf 125905424130211) (lf 860289795624386718) (lf 139103053766861) (lf 3326211)) (node (lf 3288703019) (lf 117661570236615) (lf 129757741859012) (lf 3342663))) (node (node (node (lf 46732801187861) (lf 1785946) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447603) (lf 16040845519) (lf 139104127590573)) (node (node (lf 4228128799) (lf 125358553464916) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 119311441748119) (lf 17181909208)) (node (lf 10846928735012546469922) (lf 5570601027) (lf 6376054815) (lf 3260687)) (node (lf 15906218149) (lf 119311039013001) (lf 991345) (lf 3490135))) (node (node (node (lf 100615985488019) (lf 131952670539816) (lf 100615985488019) (lf 100615985488019)) (lf 11437233557518980268054) (lf 131955422757064) (lf 7449960495)) (node (node (lf 1318945) (lf 138553095848026) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 8120901717) (lf 140754468700348)) (node (lf 97318121808009) (lf 1613893) (lf 1144036915530088606) (lf 3309863)) (node (lf 12819226795) (lf 120410282221763) (lf 61030076801067) (lf 3457383)))) (node (node (node (node (lf 1679517) (lf 3424633) (lf 1679517) (lf 1679517)) (lf 1466419) (lf 15906480331) (lf 68727060930667)) (node (node (lf 102815008776339) (lf 119858981978166) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 8043744303020015894674) (lf 7584211025)) (node (lf 12013887651) (lf 8523341855) (lf 121510733439131) (lf 141304358969585)) (node (lf 102815948431523) (lf 1026937276964839618) (lf 15369789635) (lf 3440955))) (node (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (lf 12282388643) (lf 6375989319) (lf 132507057873069)) (node (node (lf 10537361557) (lf 139650460008506) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 990910679573217476) (lf 1153054011597390000)) (node (lf 99517413531813) (lf 1144019320927797406) (lf 1135028616763703500) (lf 3514795)) (node (lf 7315267629) (lf 48933166964805) (lf 129757741613220) (lf 3260747))) (node (node (node (lf 117108525670547) (lf 2031736) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447589) (lf 5436465225) (lf 9298240007368015970476)) (node (node (lf 6375596059) (lf 138552693194836) (lf 6375596059) (lf 6375596059)) (lf 8389107771) (lf 999917878962176198) (lf 2072701)) (node (lf 100617059360931) (lf 6644359235) (lf 69825364451407) (lf 3195157)) (node (lf 3288719403) (lf 972888033719779464) (lf 991273) (lf 3490139))) (node (node (node (lf 100066162565266) (lf 100067638165556) (lf 100066162565266) (lf 100066162565266)) (lf 105015642841239) (lf 5704933443) (lf 8523735087)) (node (node (lf 1319068) (lf 136354743648356) (lf 1319068) (lf 1319068)) (lf 139100906021021) (lf 136903762043093) (lf 210015244632158)) (node (lf 828759099802173604) (lf 46734412161093) (lf 5973352481) (lf 3309867)) (node (lf 16040583343) (lf 129206509461699) (lf 131407546245347) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p2441057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bf6366840312ae0b342974afb8b3a248257cc2c10c2d2bde17286e495eb0cb43894af3949a1f8a39dc73b105e1b82578c66b0dfd2bbe1768aed94ba1b92575c6e115d3297437f4ae78b061b94572c9ed0fc92b8e110824c95c301841364adf89fe1b5a56ecacb0d9d2b6e30582d695b31a543084ad78a021b7256ac4f515a7119c2c04ad1863629541398acf90821e5e41087968feb20843fa4acd908a1cfc25249d393a6129a565c0090016169a564c7d31062203a4b7c47b07460e04267896f09492b1e16c86e4949f293c55a4ac58e361b5a561c38109492b0623d84a4957f152c2c04abd8cce1bfa55dc49d014d2ae61508286956f0a8c36c4ab588f6129a559c3a107b92ac6203852e955f0c544f14aad8e3a1bd23d5c71d0de51d063a087aa9557155437f4aa988f6129c51586e692cb25944064aa7845209d2552c29f046a099a551c4850e592a861888274953f18843714a9d84521b1a4b3c6ed059d1cbe415872e8e631cc41be896692b7256c0124a9b838206f41a74a99844209d254bc5fd0bf6104c1f64a638ce6298a1a6c0f906320d3254ac2991527088c16d824c8e8b1d1400d495985da0a6449dc6e513de1b4a40fc93b103d1cb6396895895230e8c2674a8f8c421b82546c8370e7e129a4fac49513e92a2e0c681930a22143c046c089011a2a261f583e712a91ee641487b886130d9420d839e860f0c2400e8306950f123c2944a858dee1bd429e8a1e9507012403f4a81884a10842db4a7f931e101253ec427073529de213839e8bdf29dc2f7886b0bce231a2f7c5ef0bca21ca53dc5cf11c929e653c88770bb221aa53cc5e10bb6232a53bc8fd119617b443b4a758ba629ce2ea886a94e31254297852709ce011c29c80a6879713841e584e692c714e44b14a6f88a2111435e4a6d871616ea535c2990da529a630d85b694cf0c945134a6583aa008a531c31b0e011f460a782868e871d0c3e884ce94c31bb42dc4a5f8dc229764e1882c94b71a044ca483b8e8620ec5134a598aaa295252bc2ed0dc9295618d870294a715545138a519376133a3eac8210fa9293e4b784ce949b20f43e8475b86060c043ad4a4b8b3a1b3a524c0a500a1291e0a184378b3a18e42dc4435886a10da3adc65100451ce601287390eb5291641d87430fc6160a521c4830a961442520c6cb0c251f2e3e588310fc928fe1b183b2947b0bec37c4a3b814a0b5a51cc64d004528de33e86fe946b0a8436e4a3389d21b72518c9390dc928be30d86e2945b0e5c2db4a1f8ca2287a49cc9390f1928ae49c87cc945308f419682d0944f15543814a258dfe270c3f149d98e26276438a4a2383f600b2510c78b0f4d10de21b86fe8f1720c43c54a1f8ca6008a50ec4ff1391286e1cb85ba943319cc2e64a17869227ac3d347938f2620f43d2473d8e7a207a50ac7830edb20a43b64a13903e20843d44a1181e60cfa507c70308861c02506c23705a11d4e01280910ea61dbe415876e9417140c36e4a0994061e22503c4030a59281626784410dfd280e3a1883b0e05280617d82d093ff0a7c36c49fd828616e24fdc399004527e611a829f050927de16f86e493eb1594200852e93e7195c01149f18e8620ec37f49ef903a27b6418882e93d71cec41786e493d313fc36e49e7853e1b724f2c5010dad278e2a7870293c3152427049df8ad2139a4eec9d50499276e201852e8f231d043c849d98ae2275e344802c93a7274c3e549d58f16274e39d881d0da527464e286d2939f08d414e82868e7f1cfc3e749cd8fd61e3a4e5c8310f95272615186dc938f050c0bf49c59036270e41e883a9383159c273479b8e861e6a4dfc6410de926f628186d693771f5441088409373164c36349b7874e133a4dac48d09fa138a4d9c235053e0a1a4d8c7730efb201c3be49af84460b9412649ad884e008a4d5c0cd0a8a10742158616931f10744c749a9891a13fc27049a786aa10441f68387134b1ee441487ae934716ec2dc84290c9e008a4d0c5bb0b7210a41cd499f88aa265a4cec1ab0c31266e2c6861d0bf526662c686210bf11fee416883d0ff5265e0ff802c932b1c7c3884993834a0b5a4c8c41f0a59263e20f86f2931b1b3416185289317066c169498986620cbc01649878b421b3a4c2c68713071c74388498180e201bc4a047f790161fda4bfc053094d25f61bb85b692f701243674979866215c438c4977819a0b424bac2d101e614a24b9c0a50a5125c60a8827292df25943e8496d8ada25ae2b5802c92d31cec3c5824e92cf1cbc00349658e861f224a9c007025e254a4b1c5370045258617f894a92bf184c30c81d912bb107c011495b8ea61d1e00d87310e8d2566395800692af168c201861692ab001c4a9c01b0e5620a43a24951907a1e4a4a6c94d0ea1253e3dc894d90521f0a4a5c6490c8e008a4a4c4010ad6149a4a3c3250e01251617686e292870eac1fe83749283054c0aa893f800e0094397882b0ea524f63a9802492771b8449cc73d106524de1b483650c2124d624b8499001d24ce03084c292630e44261492f826a09aa496c2950da524ae2eb888e924b248c492829502860a6c43349298bae236a493c4f309f6230a492c28d04ce248e14a829910fd248648f88ff0b9e243248fc5d10bae23f248ec4f311c9246e48d84f709e6234a48dc8dd09d623aa48cc0bf0045) (ReplayFast.packedGroup 6 0x2ff6232846112b52fee1e886b897f3196c0118bf7873216f25fac1f903fa048a5f9c1ab174a184a5f8cba50c212fbe30c880703592fb6229844f06e92fae42e8be98bb221425f3c0f101092f9622983b897b72f6c5f1c3150e052f86485862112052f7e33285f897bb03b40534bdb94aa225a5e0cbc1120a188447e4bd9864a1c0a5ebc0270d292f5622b869517a7009c2bd4bd18b4a15de11c86ce8ae715dc0148572979f12442d186ce979b03c40404bcb90be13ec4284bc987120f6a5e3c83110bd2f1611c86cf022e099a5e1c849052621325e0c61f0c5623ea5dfc00d023e101430c4bbd8b462ea62d2800e972f2aa42a284be9553130c06584be92df08ec24986ce905314c4414483d80f60a12418c4f310a920ae1b2838d0c22201c33047eb82261faa414c5190a6a201c011482184d609a40ea81489033123c20183fb0a320e7425f481784460a5c40ac12d0499204e1888293068d20462ce848f072220362018374900f18440e686188fd707240a347e184520c44149815104e61e4e3c983468fbf13ac55447db89da25ba3d1c1ed1779006e3d1801a800f1e8c003476b8f461daa012c7e100491d2e403874a8e6f201c39b4735900e1cd23dfc8070f7d1d3e40c874e8e672064399476790321d9a3b0c8190ec11eee41587ba8ef720ac3bd475f90561d7a3bcc8290ef11e0641087808d5320c435447d990621f6a3cec8310f391d6641e87588f5b20f43ec47a18f5a1e823ebc7eb0fbd1e1e3f587d68d8f205c3634785902a1b1a3c0c8110d8d1d6640686c68eaf204c36342338f0e08ca3a7c785046507163c081c4804b1d64012474b8eae009200dc74f00351d263a4801a8e6f1d2c00d40078e6e001a39ac735000d1cce3998006933b16944ce4add809a2b72558c49d15612c0624e8b00967716745d44a198b262862500c237140129ae2798a6a8eeb07245cb472b88362cea098c58b0b2a165c00381310e5620a43ba4bbd838e086a5ddc0cd0a8e26e6010830c901f20c440789b8977310043084bb788ae112435e4bb58d6e112c35f480b88021162400c80b10011ba637486d2976727445554bb18c0e14b23c6c8210f192ebe2ae88d48ffb20c43fe4bad8bba23025d5c3950b7d2ea63218611083616da5d3c0ed05a12e9631e863f00452e8e0d182ce8ea31d440124ba1839a06ba17ac2f50dc92e7e2ad870297132e242df474d80361f843a64b9d8aba120c2674b9b8c3e1b8a5ccc9ed0fa51cbe39780069483290416747b390321eca3d8c7c510561ec25cbc11302992e5608d8119059d20be418882f0dc52e4e1698243035d2e4633986fe971f11a44a6c94d00492e360d582ce97170eb42714b89824a09325c3c38b0b6d2e161d684de9707159c38c4b81892a1b3a5bfc5cf11b52df646d8b7b8b9e235a5bcc48311a92dde1ca85b696eb0b5c16780c112bd28e632086128cb7193c51c46598cb2008432d4add809e2b725b9c229064a0ad25b8c01f003a19725b7c48f0a661bdc5438b6d8a4e0764060898f00450cee07780f313510ce619d802706712dae41987e70dca02ec2c14b6983f206ba5b3c53d0a76008a5b2c17907c52d8e00f802106092d76079833c96b313ac5604b5784d6099c064806696ab0b7c45b4b3d884a11ca58ac29313b308a44b2c31104e5095e5ae871f13b22d7438f89e504ae1a245ab46a9901e1b1a1dfc3bf077a160212bcb5d0e3e27940168571066a1c44354825712ca1c7c59e8b5913ca1b641528b150c962d525acc6c90db20a8c44589350c962a7609b85b892cb2d7401680ef0ae21c7c4f28257092e0ecc27284e908f226a419a8989167a162c5ac86d90546220c440887f110a0e04252896515392c5655686bf0602086212bc71f0ae203bc19a8b5d1312279458a84e707660dbc3678b63155a095c36c4b638c961b641518b6194ea2d5646385e110e52cf65ae871f13b22cf45ae898916aa2ab4325885896bf1a241978712967b1c7c4f28b3c96bb15bc4c24b598e3e279453a4ac389ea11f45614b558e3e2d5434382490dae14043548b590c962d6e59e885896b31bcc35f80cd169b074418246a98d522d325aac71f0e221c4c2b785710db21b5c2808b5505420cdc5abc1f10d6e1af4328847296ab09241528b53866600b25a8c2230442225a5a7c48d09fe13025a6c47308461bca5a4c02d13122d225a5c02d066a2d262b88714968f03bc2734b458ba6230258acb1509cd2d0e005800d16252d06294852b06e2101a59fc0c10a592cf62e988508ea320a43a84b3b86ca101a59cc0c9143d2b263638ac9099d2cde3948710966b00940398757100e1da2599c22304992cc638d8710965f1c7c36b4b2d8c361b82595c62b07022ca63708b27945612923e6c8210f992c9611e86ce8fe320843f84b2386362c72590c2a50db92c7e307852e963b088452b828f10661e5c13a47998f5a1e62558c00b008e2ac258dc60f05ad2c6602680a6962f08d43674b158766002c006836f1627091c3674ad389e22b4a588c237149509fe13f86ce9013202c4044b0f86ca16da586c23b0d9d273624684de8f9f1f3c4e6824e96170c543804b098cd60e8c52886fe893f0024006849e960f09d44c082728eab1d540124b058c962ab23f4c7eb0fd12c0e30f86e09603002c0528ab095ff04942dd47fb8ff617ea374c9ef0dd1)) (q (ReplayFast.packedGroup 6 0x33362a78ccc99ab2974381425384a6218a669c0db006e0242668c79110722bda627c78d0f3d094e129820b062a313c4244ccd8e06333441f4c4f852e142c11182e5189e0bd611182e505e9313e57b8833105a1e343cd89c3049e0ad438180330ab6313a64cc76100b50bd617a8833105a1e343cd8c98999f20dc3f48582999b27b457b4ccb8062121c2684cc989fe2152663c3970b7d33161cb84be9987049c4aa4cc1890e00dc2684c13872212fa2fbc7730121094e431820b062a304a087c223106620b43c687810f360ad4159810f0bee065c00a812b012201541294c358eda1d12609c50b04460b9457b8833105a1e343cd89c3056a0acc380870303ce156c2ac8c13198213a43a58773186a32fa660caf7105a270c38185590ab61c0417282230f360acc0f382b510661e343e6850b140a1d2c49e87730122015c12984a7020a32ca65ec05704a5304e2ac855b1092142c6098cbc997f088c171824f00aa024265ecaf710661e343e6822305ca24f43b78a050122015c12984a7024e32ca502c48100aa129a2b1c563140929462b18a51146d2a4e2ac8a928417082c4254cbb8cd6223a65cc6f70dea195c4b14cb78b22163c3974cb58aaa3282105c20b10c132ce23f84810e5d31d63a887550e660dec3a249e1823206b22f5c795107e09d4381806d13c1082e2f5820b18e932c6320859d0b71082e1058862995f11ec4774cad862222aa3e7c7cf156932ae1ac86a89953120402a89d286f711fc1bd84a4982713dc42f4a93886a160237ec4f70da5082e42482971092304c1058a930a92155437e8cab0baa32a2655c2ad0cc61bd437982d90a722ccc182878b03a232b2549c84904162a4c4208be28417082c0968be30a9215542ad8cab195332a432086570c96258c5b6849511d2199c4734ca991ca12545b68539143e32a2655c2ad0dea1bcc29c83050dea074416c86fd0cc632ac3c58cad8f4e0d1c10786b710b932ae37a81d105b204ac09386630446142c171824f00aa1adc42e820f0cce19c41a387a70f3a0ad41598c9f812226c40cb420b84160c9c64f4ca9929623f433388fa8417142c1054a938f1a2a4a609cb0b195215642ad88410f1a0b8c2858c1299531bfc423874119520c9c64e4ca98a16212437f820b908220fc3ce88470e82082a653c50107c5082e3c682e304460c5416d83471666093c15a82b3040e082c093805501221df63b887730efa065c3998ca588fe16643c04ca38b4a06843094ca188f6134264fc8470e82327616d80f90691326e23d878085c7088c1718c8d80ae093a609c8470e8220fc3ce88410f1a088c18a82db056a0acc1278347006602440ef8c128bd731d464685eb18ed326612780b50569322e2fd84130bf92dbe3b7877b032e0ae401980908bd70ab45b7887d11c2245424785330dee1bcc5b681d90bd6240c3208c8b06092dbe5b788dd192f177c4364b6f992e0a5c29986f319322f8c2a48b6e9933142c6284c978a661bdc16c848f044621e464c8841181e325a64cc533091e2db42a48be2992f1e3439e824f0da6014c27484c0991b31d4646886098a3211c3a0883f0f3a21043c68223062a0b6c6284c8d991a214a64ac05b0ec21d525b6c6f70de62db42944c938066313a648c5e711b5323e4a586f4991b0ab459fc5330dee1bcc0ec848f16de2cfc32086550046322e06080c90a5a1314644c44f0e552cfe29986f70de607642478b6f167e0324011898f0a5a01045ee4b3f83b2123c29984c1098a140c214839d00460d9459f4c7598ea212a643c7a1108d31d663a886295ff0ddc57f4c7598ea2122170c22305c132162ef884898eb31d4641cbe31903153c42b4c75908e1d04420878d18e931fe245873298fb166463dc4890d5131e62ef887c98ef21ec2ef891298eb0c5416d8297068e05ac5994c73981e1b4a638c4630b0131be09285be98db16ec2db81d7028d31ae32586b498d32a0423942e185c204ac1264a7f8c8229fc5b386f294ff195c2ce86f503aa072c2de86130c2e0e442288a7e986313ac23d8841108a1f343ea8c310f011d0e3a1881a98cf1fa42c04c658f3e1f7454582b2944b19ac5128ad498c7167432086f30dea16dc2138c61819a150262fc7350ed131765798ad298b713ac27888c098b326ec37f4c578e82211a62ac45f12b5314e1078297068d314612782b5069202cc01980d3189f024402d87610ee131362c986730d52312e41f86fe9893177c4374c4789220e441ba4c458b2623ea621c67311f531063658284987f016c39a8762987b175443e4c3b9082162c3c04c398ec21d2261bc7d91852144261ac28d0db530ce472854b11e130c63f484cf06be16023f0c81b14d50ef610787e0800f0e1c00387b486bf0d7c25384a500aa0ef420a8c22983b088c2c58c1c985f1e641394c2d8e5a1d7402c4c2b84461aa2614c4d10b16036c354808f044a309e3998770984b035401b80b3011d308e1c387af0b2e1cb2610cbd9183f1aa441f4c1d8d8e1e4440b4c1b8706129260cc8790baa23fa60bc8890a96221a60ac8d50a96234a504c3151412205a609c76f1279304624184d0981f0a6c14c8864902f0b6c40b4c0d981a153c2aa88e2981b23bc2a588f8981708a41394c09833a1852603c56f0ae200b2602c44908a60f82601c00f06de138a600c31105be0d1a5ffc1ab16e9) (q (ReplayFast.packedGroup 6 0x201431a4dfb80c2018c0544d4d891e35345434df989d6015c65e87cb15691efe1f787bf0ee535ae1108d6a9bef088414782729beb11946e24df38d9a0a0c14380ef0101351e1f18d4707bd37c602280689bdf03240324ded910617644474deb8cca22326f4cbcd0515379e432887f111e0ef44404d079a0e22c26f2c26b008a2d5a3bec3530ef9378e06680c305a53786214839c9bbf157437f4ddd883e101a6edc4f11521376620d84049baf074410d4dd58182029a6e9c5930f0137460a289a29b9f0c045b34dcd839206b26e5c6530de9372606180a89b8f09a413682a3029137162aa858092a70e0c1be89529b8736841424cd199a226ba6e0c71d0e2536fe07480809b7b0e8c6ddc4830a96133a6dcc07d0515362e0b081fd1b1536ce2418db29b6f19cc3804db588b6080c35c47d180da1f426d9c55d09a136c618f895a9b5f15743814dad8e3a1c526d5c4830a9613426d4c52708ae18426d3c68b0ad61c6206cc0d701b21c0a6d2c1f10435368e040828a9b4307ec0b04d9f93da1e9a084c109020609326cec22d09021aa26cdc2fb04d9366623e84a69b2f0ba412681bd837a0d1a509c4f305d603ec5094d958d021ca26c9c1a905ad36463a387649b1f1e9c6c6c9ed14ad30be3638151185d362e0fa86129b1307fc19f4d8783520cbc16b4d8585da0d1a6c1c1af05a9330e110828f063201c413a412b8256330a646c2eb1919284e3698a13069136061be873293df27bc4964d7f8b261e126bec07f09cd35ee127878d1af320cc52b493992721b8a6bbc6790ea135d60fa81ae9ae714cc6b8c48f098935be2a787030a220c3c04382d09adb13bc3694d6b8b162b226b4c35507d9359e03884d0993b1d6440d431386263272193c327173d35962778ab49ac710545604d619ac20d2405c8ab49ac302f455a4d5f8a962b4a097c12f05d209326aec1a90c25356e18d82728b5727b437089cb0d5216ac2524d5981e603b41694d578b1e16443964d55950600a41d94813841e204a579c47b15222bcc56a4d5395a6354639d87e49a9f1d644164d4d889e14b26a5c3b309cd352632286430045351e1b68447077124fe1d283a7127d35161808303004526b637a86f306020c0c4d64a658dea1bcc2dc80cd14c9350e21480229a831aa43e94d3f8bb621f269ec09d0a5920be176882e9a770d8c1dc4d398d521e5269bc5cf122125a613a89690f2934d6176824e9a670b440e582d69a630b7c1de41e583ca041c0ca4d2f941a0b540fb8ba09a5b0cb4167438588220e12695c591044a1e024a9c12912a534a619a80809a4f164411286a89a4b0a7c141427781d201fa0f4c27503d209da5f7c6cb17dd324e1c98c928abf157c51b4d2389c6114c51f4d218aba239268fc47d0a2106e62778ca0832f04140dc81969a3b20b43d6850e9a371e8441c4d198e7e1e1268bc1d9060927ce32a89f29a2b270c5784d138b1a1d62688c01b0f8d343e2468cc4997f32fc4254d0d862a33643814ceb847e33aa173c2e70c5e1b8a685c88f1a13176c4324d0782a2302a673c36508360e72667cce9098933362d0813b0b7133266678af6997f043c4314c838446320a65ec0fb0b0532ce1cb8c93891a13f425f4c838b261d625b7c03100e90bd624785330981081e24785331989043e0878848824f27b43ca410f840e0b9411182f5062a33344298af7105a1e6c4e182b50e06283c38080df044620b43cd82b303ce0ad4419878d004a1d2c49e877f0ee6043c2408cb30122049c65e49399272093a17ac20705ca088c2508b6f0a9e156c18a829705ea2bdc419882d0f1a1e6c1278c9305693146246848f18192dbe2508315199a31443814a09872e130a3bec485099d1de64f685ea8ce32bdc105cae50b01081e4248ce704161de410388608ccf11ec26742e180ee0a12103c2230e42081c3be831505b60a5c10783470f521e9c3d2878d0f3a270c1278b3305c20ad43818701141e02d409380df0a9e19c43338b6f12791df611188db11e6341c2a7847d062a0b6c41f8a090d521e743ec88fd0b120acc545850f031224141f286410c2d081e2858c83108220fc423879d0e82342c3c6822311b60c5416d8297193a0d1c1278b33056a0acc17082070066049c3be8cbe9907142c111885d17c6156c18a82db052e083c38083470ce2199c3d487a70f1a1e74170824f16660ad41598033016a049c64f48f78dd6149a3bcc2230942332464188f70a9e0c5416d82970e06210441f88470f1a1e743a0877899071284673820b0e42320c420883f108e1e343a08d091a170c54629c2db18a534263ce822311e60c5416d82970ef30d241a3824f16660ad415982e101f6081c019812700b61d743bc872d18fa065a683caaf11e53326430831519ce142c2508c510a66123c3818a270a9233245438ce9098134166748b4e9a07140c6624d01969e33a45434ced99da149a67fc39719fb18e42db4cfb8b7a33e63f5861699ef127412086ce98a30a5c6284cf5847e33ce2d286ce99e31f6428b4cef81da0142676c0ed0a5933ae0af828299d302fc020806499cf321442f4ce5817e1312671c2db0569338632086f899bf0dac22683b299bb062430941bb85ce1b8c0dd82b28417082c42542b785660adc118809099b717744414cd9907e335e4f689f684a71064239420b90c6094c105831510ae) (ReplayFast.packedGroup 6 0x239409b8a1a837f070c0df41bd838206f27c6c0a9004603ac17e819f059d3e2e389871503f23e2622b802c9e770b2c79d4f878d061a140164f858ba2177c4394dc985aa0b3c0758dc8993b11ec64e8d6c9f0711fc24089409f0318ec30a4f7f8a6a14c40114f7d83aa05327bdcd450dea3de60eb826c9eef15bc0164f758e2620f41454f738d9210a421584c49ee3050c4fe85bb085238827b7c31b12213db626e8be69ed70c6c13a4f69893201fa7b3c0cd06153d966cf8e4c9a23160465e8d109ec73c644964f619296184a7afc2ff05fa0afc011896307f614aa7aec14304d53d6e22884950a5e27042938f5981863b827abc5d711493d567a984e1091a12640334f53807e01fa7a8c32f059e07e438c4ba781e62e9a7a7cdff0e913d36298852c9e970c6c38241ad8c2e18440fc81ac9e93177c4344f3d8c223cf430a4f4786223d1614a8b069e8701cc02c8f418ebe1d9279fc68117e218543898f3d8b4a3cee0fb81ac9e7314dc29c8d45191d381e70386f29e6f032c1344f358c962ddc5324f33872e33142db85bb155210ac798c1d7004533be36586c901e233ba797c44d06d61012796c00d07fe06ba795c07b05152fd609b8bf49e53090c0074f2780160202770c0e91dc13c9609281da9e4703cc07585289e43027416a4f1f875e137a5a9c33516a53c762c985f89e370bbc10683469e33335c40e4f178d0e1c4278ac0ef00a13c4e2aa87db09d611ec420883f108a1f343ea89ed0fd22b0455a84cf0dc21b946e28383017a0e9c3198d1082f705ec0084f11888a094a787c6e114ba2952786c56d00593c2e23d847d110e159c4444f098a02337a783cb0b14ba3932782c6a9107e1c1a574cae9151d3c0e0ea82ce9e03225477fc67311193bf62ea88649df7393452e8be29df33b744454ef7910208a443f4ef5883a101a55fc4eb157d3bce2e7888a95430a3c5504ef18b1618ac777c47b1ddb353c3704eeb9172173c45a4de791020b7c6f34ee981de0cda773c52f0a4e030c0534ee5803a151a771c8b90c5622d2770c047014d3ac638a8eb10e213b7e2ec88829dbb173c4474deb9bd6223a76dc5d51db3173c43b4ed79da623f476ac5d9118d3b4e2e78ed18ba6232a767cecd0a5e149c06184230a8d3b36222841908e93b2e184852f0a4e030c21385469d9305741414ec781920c32762c2a105ae04640b04ec388f613ac56486c7074e0e943cc8b069d7f0ccc75f4ec18ade1a2c3884ebf8d1a1c4a75eceb912013aee0ff86929d73173c4874eb78baa21ea75ac3df07c210841cf4eb383e20612758c0ef133d38d64728e318baa21ba41ec1fd00591a4603e84e086bf1b041af410f8492043a1f8c5a307e11a3e120883c8a871a3c01586908a7f14fc00f8542985333046144c37890630da6ffc6c31bfd043e37d810e87e30fc4718482b86d220aa5dfc6cb177d31c627a8c7098071b246014e298b4a38a21c2c355070934b611e8d2c988f167c62349e183ea27822d7c5af1c6937360898dcc84ef011c13b4eaf87be111c1f14dbf808e36fa756c8df122e32d44764eab8aa6133a754c2d900a609a2753c47909493a96004813d16ad3a8e1768ae3851e2b8a750c05309553a7e12186ce9d3b12343674e9b8a9e160274cc62712b53a5e1b884049d2b08f419682829d2700240324e91846a2d5c72180091b853a3e41986e09d1b127c3674e8b89ee207a172c2e51271204e16f88129d1336343e94a378ab228da743c2e50dc53a1618d8df69d0713cc6d54e818226052273fc1ab0c25270624a89c09cfb056c1414aa786222a9a0f0c349069e07841084e7b86da0ee273cc00902222d5a73bc4c7098212441ce4e7580160192739caed0e0135466a885829ce3155423d8e5f099d349611a8d249cdf12545924cb589d632d2736ca5f1cd139ae0c3818502220532734c54f14a9399e1b583b29ccb18ec3794e638442093a730c4830aba2a42415c3911055397e39d87d29cbb0bc4372437f86fe1292729c3e51ca516ae2d583869cb7046416b4e5989361b3a2b1ca4d1386158a4b9c49d12e5395e09e826c9cab0c7433f87009ca7186c3084e51908220fc3e689ed094a29a6370837714d1393e52b8a2b1b31207e40f86d29c9b0b7c3714e4b80ce09b2724c4030a4d391e1b386ce9c8b1a543094e4384d600fc5ab469d86de0eca1a5c69d069539061b783b8837f06fc1a34e3f814a0b5271ec0b91a2334442344b298c3e2ca271dc6d5030938e6052852c9c6f0da41ce4e3586d237824bdc04b12f508ce39a82329c670f8469d83e29c63190c1c7861108aa0dd2717c2a10db138b617d8237059d370e6e182869c57002c0334e298356185a710c26b04ce03247104e27846e099c712c2f705f2008a711c2390b4209ac13385b90b7603242148e2183b2008a70fc2431c3b09140074e1b8546004270cc09d019d385e282801107b938563eb88449c2312347084e138b4216f2708c4ff097d383e24e8e0d8936003a65bc42b019a008a63fc48918fd07ae3ec850f1a3e1c0c21e80dd006602d40f5874b0eaa24f43b98733196e023c11786a89c170bf437a4e098dee1bcc17f8a1e9c0f252c18186f688bf31c42c0858308be02ec4ad4e058b3e380e2d0800e8afb1b9441988390e7a1d04369857d069138063808a0f01b2078c49e4dff9b3a08ac3994dfd8036)))) (q (q (ReplayFast.packedGroup 6 0x22fa4efc49513bd407e80f8914995f32bc4705101a2021bfa85ccb0b217136a62008da8a22f1554458511585322252889c235053a099a15cc2b90566037404851118bb62122887c02d01360674011510d8bba22622fbc7370bed341e458889d0622341a885c31111494426188889aa20f0554882c06f127d440e30881f90c2d440633588a517b222e287fc8b915ee223a0cec68d033a184a87ec0a1001d43ee2e88900a0c300b40ae9061051543e609f8266a1ef22842e788a4a1eb114439550f3839609b2878c31b112d43be27190ed807e003a875c5a5034e184a874c5a50342185a872c097014243940114ba989c61b3c03d8ba8a1cf149c86e852ca1cb328c00750e3a07a09b2870c8ed1522233a77bcb511ded437e47390d1144d4376076903ca1b70e9426750d9917a24244548673128d435e18a88b4a1ab339c1ce84270a4d434e18a88bca1a30c5445b50cfa1421b945478b54a19b19ac3398904a0c7418c7dc50cb83ee07c40ed4d83865208f46c14f8986d20d9424d8617208224dc165852f01e63e22864c1a30c2d431e2aa88e6a18b0cfc84dc0f32135430e36585a5214543060168f8708021852405c56b0d16202a81ac5672069424611b9090a17f41040d186130c2e100434a50bd92c60bf465c50bb8a32184422b8694a1732aac4584d1b85be346c57b4de79bce224a85bc5190e1e184285ac8bb15ee224284ec49b21393fe63678bd11ff142760058403213942ce2ec88e8a163237c23d88eca15f23646db88e0a15b223c581888ca157032c066826ca1530a7483350a783fe1c42852c2db0779346e68d82b2a147014400750a193ee22d21dec8bd1152243c1de887aa13f08fc120800ea13b4254297509b805203ac395852ea133351458950978452327284ac0c301d6029a849cce105fa0bfc15e80230836185a848ce2504d9409e8138910a11f03ac007849d0a5142364b990690a4d422e016844f1c73127471c50898bba2342570c23b15c1421e69f8910a10b342c08788690bb622e2841c27709cd420623b8458a0ff106c1b2839aa0fb244c83dc5d7121d41e633588b8a0ef17844345075918241ce2ec88da99c7088c6715071915a41be2ec88b8a0db32fc45f506b80560cda383c6730e0d41a61b2800ea0cf08d4135506591560a4444a50638aca00b2172c8b905ca223a830c0470101417e3398908a0bb0a6414788a6a0b715ac7078526a07b010481e50599236237448988eb08f62ca227cc8c909f2236282bc8bd1126205c43d5055803e00841855053987a240a828c90d209f17644664bc18bba233a30ecbc10c3a2402826c24303f6412e0d28122a0930cc4016461d92121874487504791ae41162ea886ca0871c0c380866b204941060ff81f70c2540fe07980eb0a553bae65f8eeaa07b02fc05341b1803a06c2493c927119a13c4475503b82361b3a81cc8db08f623a281bc59311b140d624a84dea06722c423d88aea06315ac2954fa585463e92817c8cf0bb2243a816c2a304cd3ade75b8900a057245c2aa88eca053155447250278b9e240a812c9110aaa23a2811c3a31195408646885d9122131162c58c44965324344838b2911b9407e2aa88ea923b247447f501d90aa13ac429501b91a623a459488e6a03322642ec88a4a02f0bfc011501587a210841cd501394363312808cf190da5403e11b86130c7a2e94790ce251e41403607780e905ad392612282d68647126c724432186420c8c49e500b8d92138c27084530d39372e1808dca9b3708dc6cd5009891e3534395852ca00f35dc1365005898a12fc02984e913aa093a801c533091e32e4379864113e603040648d4d0a5a1cac26250019582129423e88e29fff009c01486929ffb120c2a584f3099d3fee6bb86ce9ff308ec0074ff78d9609aa7fac13713413fce18483dc9f5f1c747d74ff181da08f416b8ba7039606ba7f7cd1b05693fb611f800e9fd71db40474fe985ae07d41454dc18d12370278fc4fd1e3d3f9e0ae828a9fcb0cd40164fe389862aa40324f779fba15c47bb4fe1847e056c6dc4f779eee3f726dcc3351b713f7e1768348932f115c07989969fbb01ec24c84e69fb71af435a81d304313f6632d86b89faf100c0d64fc58d123f127eac1850306073c10d4fd38d161c627e8c235053a3b227e7cb5700ce00740a44fcd865a1c627e5c2150d713f2608d8115030135de11d8239001d19ee33d8d769f8f2d7c3898fc58d0e00b26a1cb4f1c2203246a14fc19f8214a27e1c48f150e3f06293809d07f6008a7dfc7970f0216545834fbd8d92186440389e094430d1c510824c9f770a840084fb989fe27325d1c2fd17453ede2818a349f6b0a7411a8e209f670a544264fb19be6056c0074faf950a1d6c6e74fad8a062cba6e7c6f51b9e1bca7d5caef0e013ea60e581b09f4f1b242488493072e003c09b85ba9f4b04d41334fa38dee1d6c3794fa18c561b82683c89d1a0e21ba0d3c1a700593e7e2eb88e897ef3e7c180830317ed3e7e366826d1f3e12cc4f986f89f3f1b34031826c9f3b1a4c38c4f9b8d9216f41cc84b11f331be47cbc2ff05fa008a7cac6f70de60bfc4f94a398d9228e21f3c3e712b52fde364802313e62fda5ebc02917ad3e4e17e8b669f231c747044de9865a37a438c4f8f8552099a50dc48d0926124400786c90bba177c2e888c310de) (ReplayFast.packedGroup 6 0x49ee5d291a2a4f30cd419991bd0059337616f89ed0f3a3934159861b19b949de11486a89e9f0e947a74fc7865a3f1a8cdc51b233549d60058406a4e725cc938cee5232d49be23d9224a4db22c44569033152149ae1998712a4d318847265267865e49965ff800ea4c720744f68e4d103a27b4930c9451101497e2478529207a131250ac091142a084292ed25b0ad611ca79fc01f00423cfa92dc6810e2136a62d184031b5149664d7884a963f1b240528b1f1c7d46ae00e91aa84b7096c5e752578ace1c4279fcf3f0045203624d880ca4ab23b44fb88b0a407480c4674f3f87f63cfa79dc70d1e7614ba4a9c05512a5494e8738d70a4a3252c29c924f92c21bda926cce92011492e766847508961842924c1a31c7d491e0fa811902cd312e6158c4aa48b0294007524387f63e5a920c4951f612ec604e8bb11e4148fe1f983f707713ce679c8e06a47b201c7e1523ba4163dfa7d8c49b093a3ec2148c291153148e60d58122a46f0a644255127921e449c45e4b85970a35da91ac84f224e2172919c84f246327dc43042538d76094c30a522f89020162916c63d240147fe0a48117022647fa8f2c7450e8e1d443e280f923c9469629780cb234948ae0d48e3ea453090c16a522783ee0b42912c2230eb12aee2938abb0a55488e0cd82ce985f08a46174a858a662a1473286f3143e2ce406090091ae14886565921f848a1b3a90ec48f097d486e4b185190a36485a90cce39001d485e17e81a321921b2c16a5215810e338a909c2db05320d1a908c8b10446221a73ec23f1cf94826904800ea41f2f8c440520d82ba00b28fec63f23f9482e17b813f046e099a904c5a5234648240164fd7801a168c7eb52098d0a43aa903c1330342076a902c5a30806201a901c9f7115948061fd8e28a34f032c0114f15848a469c78a802ca3ff3c841fd86169e4308dc7908022a3fb0bdc10b81a3027e076a8fdccbd0b021d1c21991ed8f8a47b28fcc1a312c547de69991c4a3eb12540528245234e27d416b91f38ad247c60d4802c97ff16941218bfea3df09148d344cb863a132a8f6c93d08d203e42c24fc39efe3f0a8d4c5a3080646a28f3c2371c4a479a8f5ccbf116938f64b184a70b0616040da8e3ca02f479c5d19016a3d3351437c51e785a20b3c04e91e2a3cb11a42c3480d8b4620328f1c1a30045478640e89ed1cb93a064b18fc09b63072474044cb9cba36c221fc43b1ad10d7621f84cb06ba0ea20f2c1e50bf9477e03d83ad001d3ed67da90552225477614d8848a3b701846b851d9a3b205144b18ce0a3b30754320859d027a35141fd81aca3af258c37c51d5961622ba421c8011085474e29780c31a914746061852e999f47147bf8ccea39f125458b4b0d893a2c328d5c48f235547367078b0d001d46ae03191aaa39706343a251c98e061bfc3358f6ea38f3dfc6a6515da2ba24528e2cf7f150d470e2038e38a383027418651bfa332416a8dec56b1e2d46ee46783a311d945e62ce81d5217e45e467050bda17a1bca8dcc2fd12c5431e19583290059280e4e18a031b6e431a8dbc24305ae08048dac0a3005938fe1228e3ea36728f40a28962a363410434a514188060dd43088455228146be71481ab0246100430981fd0d2946b652f8700a3573dfc2625197846e02948cb8972a3530eb41ba51a7814a25cc69982d10a5e3dfc06691a5883a151a4a1c943001d35763428d5c9e073c0c0a351a388021a0c30842f385e61b928d0c507097d467e11b848f001202944b98061232e14c48cec14521213f767ee8e04a33734cc7bf519987fa003a772c0211dc913ee27b84faa32f14bc20e8e25232b283416a919383ee06ba8c8c1d50619463e24d802d014614ba8c6c2ed112145868b08160a3170c5465651898d9a147c699518788ce23028c2ce25046e392a8c1c6e505da42b28c0c86d02a2226a8bfca57111945f609f826aa2bf424411b81c922bd45ee3408936a2f34324290916f1c3a34ca8bbc1cb0c2d45d623388cea2e722b44358b15113145860fa916093170bf44c55171846a392a8b7c243033e0b5a8b6c5e710f545ae2b28569005945a611b86cea2cf454c01651658dfe19cc8aa50e39baa438a27dc4fb1181458e18888b4a1a3434437f44f989f223228b0c1ef03b5457e71282ce957b1c0c8aa8abd1edd457618d88a6a2b72954450515982ba080227cc8d911ce13e48abc47b1521455652a88a29b53126c6768da9220600b28a9c71f16bd45461668616a29f185c16686ce96371b2c2928b1a971b090c5c6514d858a185a8a2c2432289452e86686fea293149c294841b013a008a3fdc61f0ff62e6a7b7cf6f1149406e80d88eca28f0bb45cd504b8d9a1b24825514583560b5a8a1c3992121412e0168159209600b28a0c61122061a52886d10d114d44fe45a913d8baa21a25e9c02b17a544ee0ea8268a26344c448b5139a1da370a89bc8a518a6219a89ac48f21ce40243959133805240f256cd1031b522b62898c8bf122221f469888aaa25f2c5409389f6a25b08d414f90670d9e045c4104c5b98b6230c27a88d2a257272c560512993ee297458551278cd62c2a58ac1511629449637282df14ae2202891c2df05da2202890d02f16ab1b943708b550c3e27dc45c511f8056058288ec31511594346381867321a1446e22983b2a233011c0074cad995a)) (q (ReplayFast.packedGroup 6 0x4ace294852f083a101c98692b2a67f175443b533d94f623a299dc3a108b60f622f6c5ed11853cde2978ee5083a3d9c79b85468bcb17944284127824e4cb2998c5cf10b949fe56b8beaa27f162c42c412790c2049c38f8715237a26543448b2f25f61b64146830f14b64cc414f82a3188a433c419882d0f2e341c93f847b0eb244fc99cc22910994cc6093871f0e2a46f44ca8689165e4bec3318a5b188a4cc486752fb892a140401680eb01de4bec297533196a620cc77b833726621e0407583e508f214ba998c833106a1e04400933108f623944cc88e6a663235c4cc88d8824f049c996c85d263b173c42c53198b9e3b52093c861263a049c996849526321384036933110954cb614f82a3265a44fa99bc50104ee1382996c9f710661e5c426932b962a212298ec1270d324cb20b8c7811af1049e09393190db9049e093869902e14a0e52b858b1a9d05c699788590b164cd40b88880824f049c941931ca54f065c134826b20aa4a9a941c6dd0a02125494192fea63b049c34c931d16ae4a0e11a85290d9e065c7fb8269225a04fc9414b57846a127424d8df325b62d5a0cbc041017e019a093c127092a4cac27086dd00da065c45a93372662220299bc2a32279065e093932b0dba0a3424a84e100da142c99b8cbf10a64cc415088952542065a99bc12726561b7424a84df1dca3d9c70d92d3170a0eb453b83e30846151c06590ab1b8e045c367532b824e4c662808b5a92ff087c362897f04d12d165a288d682e34cbc45888bf117a40cc45a84eb0aaa3c4c89286ff144e20cc33f831f0f9a1f546958a05127e133a093c699024e05c498e932b0db905c636a884f0a0a4cbc98c817110b2162c99ac8632666088c9808860a667221c98f889282e33b947b3823504d2099c06580670a8e0024005803f084e108c0a489b313f205c40fd83dd067a00a41dc53318a16213c429828d197e0a8442c858b032e245c4558cad16394cbe99088aea603449441989b18f02120623d8854864f1f6c46741278d321b6499689e50a16049c98088b4824f4cbc1468127054621642c5885310c6065e43083151dee449416f8833105a1e343c089c30f3612046db83270e020acc15a884b24b219fc0cb82e31361049e0938a751201049e53a88732142049c450532f853e0a8453a91eaa65b4cac98ed3192639049e0938b14a6570a7c1509329997e213a98ec8b1263a22ba98cd329122e240c4558caf26314ca64308d0d264f155442a53258b164c8e1c08d18a643237c47088d3263f1554686531d917e22f445a889726373c4c52c531993ee162c1148d4ea62f10ac21186bea0631c6c9638cb90e2a2cc45b686f3093619044f992bb1d76030481853158e362cc437986010a554a5694a86c90c2d4c4e47285e710dd4c4656e930ca61f29dc24d92aaa61b002c24e92bb0a5d4c1e38d87150de62dc4983530b99724b1c6a253098bce21f268ccd1909494c1e81f8abaa60b1c846e589631f451d6e3ad86f68f271e4c6fb53038e2a1c4475f833525c5429685288bca603174c45652ff892a14a42938cdf21053b4676888fca5fb07ec0b352fb99be139a97cc42b0cc14bde41f87fd17bd15de2d08576a2fb476c11d806122fa3dfa97ac80d25560eda979c7150e2241ac75d52f19ffe1c62977d0cd0cca242a976c2350d9e4aac1b98b531eb227e2897c8b910ee44bc45252eb84723a92974c08500a14b9e0e781d104d94b962ec88d0a5c71a2c01652e190ee229493b879516293a4696c829f093a126c0078e91022237ca96fcacf04f14b7627f92d28bdb17b443752db8222003a529c3a314a54b4e24a92d309c14b6614f8bd1046a44b43678dc30b4643b296bd0df0ce642e296ac00b00fd4b4e26f8cdf1eb14b46464867311a1310e6218902a59f236433988e0a59b233c2f0887aa59723042f0886ca593123c2998b6ca58b1c449628714a58f195429b86f2a58b3d6c75d4f598a4e3d6429752c38446314c960c7410d8d4afe3018122a57b00c423d82df0dca20b411180570eb2165c399872f0ee21d243b280910c5e3fbc03950e992c6147432490e892a7015c4a9496980de01544b44fef84520b7c72683111fdd326e64d88ea8277195c09d85bc990740e44828c83111d49be43a859310da21bc9378864a577114420352b9914a2c5443b52b791462c5443a52b5828642a2959c00d0b3e2c4a958cebb0e294abe14a88a2a55b2dc437c506b805241aa955c02900160ff4053852ea553338429492a783aa030401152a5986a334a951c05313a5327e1a3834903be034c64f49b193620242950c58b11154a7e4b186ef027e444a94ec45508a20dd4007529b8d3a139a94cc1d904d94a5e2ee88aca52b14bc87490fc97731a2c5dc4f5b88aa3d6a558c047156214bc20e8528a5271674367909f25230c8c77291d2a51f07244ab51d388060c8c8e98fd6a21f43ac887800e97bf164c5ef48078802201a946c71503fe3f927a3c2291e8d3b8e37086e505be3b8a93bd03924ee2292945c01f08562aea944c331001e47be24e91eea50f193c32d809d238949762ce91a29e7f1a0431c8f3f24ba1ad2942c1451efe4682941c0c106154a0620e852ea4ff22bc8c08c0b113549f65438d7101d640f293dc24523354746200927b23a2252291ec40124793e060fb8f810a32399292dc71d24b5) (q (ReplayFast.packedGroup 6 0x22f448b90d9159e4d723c9c12709a6352c6f386d5214a1c7c24a84e100da0134151829f051a1e4a852c495252249fa3c9c793117e22dc44b88690636054496f8db6a0ef4d7c7ac4de7809a134c36b85011bce352c1518a789e6f1c4496287151d821a3497d4de789a61b5c2808d4b009a0a8c9668127009a352c14f8e1b09a61b5c28090df1b4a1e4c83b88ac8f2744a4431404d9a96134c3c98861009a1b54969404d9bce134c0938793092a4d542ce92910d9e26840268f369bcf134c0938de70f264b1498193509bcf1e4c09390711bce1c7c9ab4de7824e1e4c83884d30dae4d5c6d2c7110e2a46f434492fa8f27352c14684d3092a049c28086d709c2137c03683af075a4d643928f5926be1674367821f04f601240078115023616ec2dc83c90c3619143008719061e36940c08de7214a379c89b88b9112e21a41768151041e1e4a89bce4d106620e43cb874104ea44da9afcab10e56101c7029348a6b3134c24a850109be0eb409386d70e3e4d5c93fc49509c2167431c86cf0b72012479bc115001d352e93f935909a6049c36c8ad70026125439290df1e6e22f448b905f161621043cb8d4b26bb49b49adc8a9162a21ea79bc12709a62b5c00986d926b249fc39284951e6e22b46a59077a4da41da79bc12709a62b5c36c935924fe1c9486f8f372253216c33991289e6f49fc4314d4b846a3cda026c495009a01244fa8d4aa6b3134c09386d915ae49fc392907126af21849aac86310b619cc894884ea4ff134c36c871f24fd4d4e2ec88aca6a312542ce92910d9e268408a8247009a01244fa83b313814d3e4f69124a693107c2db53418286444a551c4871545388e09e8e22a66b176c4365073a0e6216a990c5db10f54c7e2ed886ea5af212495fc5db10b94af645b90738aaa3132838d07120e549b60a182a31c46061c0c1821502cd473642885e1109144be1508a78a0e7167431c85b70b7241fc67c4b19851e212a269c4d310c12bfe2ec88ce89a72c6462d84d315fe41cc45788b1117e22b445c855515e541ce2698ea495ff41cc2698b1918b6049c86f8aff116222fc2aa92d7137649b257fc127163241cc2698aff18b6406c99050df8b3a18e42db85b920fe051409e81aca037437c89789f7113a20cc80d87970c722c544fe886ea1bf167486f512f93ee20cc80d87cd0c7225f4560507389a62c647528c5b116222fc892855510661f5493650718b3a18e42db85b920fe050409b81ac8a3b41fc2db44d3963214742698aff853e141436e44d396323a9c57f907081c7455c26980e3257941be2ec88c895ff049c58c851d20e6316c28291cd0dba1b2423c828d15fe212a28ecb190a3a22b48378ea78a0a2cba28ecb190a3a3a9c28289c913ee20cc89787970bb245ca28ecb191dee14748198881115a4afc52d906ea57f22dc52b85931a9d4a9e3cb87810b264ada28ed0731632049c75385050a3a1b5a949c13d13414a2e83f9259a206373430b5073963223044578ea720e53cde9538f370a51437e4fb901b905a406c4e1822925ae22aa58ccb191d4a213a80dc833105a270c96b8caf1ba6242a593d01d10a6406c99a859d0c721b0459385b6a037449499a882d0b26270c86f890a9d4b215498f88629633213c9a0812716323a9416f8853239a1b2423c849d0936406c92c92db1be63eec98186d51a8e0e542da924b17720ee41f05259a03a16ec593c377164d406e37288330f9a406c1bb85bb0b6e075c32f841f08564a2c81f92f0a0374074560901aa39b4a4c425822310b6164c9804ea5853e08d475292a716ae4afc596c59d162d2c669a08127165a214c58c86dd1502496470d851c95ff334457f8b27964e449228ed01d0a392a0676786c9150211d422591cca4b30f841f18d3b08aa473683587189633049c9a08853165a13a436a851d16321b3424e849b1d4a003a58cc5771632167494891cc963315dc6f892bf254e1b2c11d8b19003e0074061865f24b2149a95fc5290a5e3b9420e85471ece197c06582690d9608ec92cd0690b6d37c60148fff0e3203ac84d85290a5e3b9420e865f080e28ae2cf85b68a3b4d1c16f925908f24d246f8849d0d924afc77b830705660ad40c480870a3a1c646d3868d005a3bdc95f82df056a021c04180f501fe031c29586010b6e0ddc42a8ac11456449228ec6c90e161864309851d1a924d36067934b81ca03f29a4cef70dca20cc3c0859310b5496692c9347862221329a2c00f0d9e4d0e08a85b8a4b34afc77b82df10ba0ad40439258a57f1e8441c9124a4b33bdc16f850b0a5214bc20e8547224a02c4419882d10721f343cd874105660ad44258855140a11ec3c0884d0b26165c1478f1b193d2cb69a081270dae1b6438a871125e613a40ff859d10a60cdc0758b2d0546059492c86cd093a126c007813d257e16e292cc59d25223fe2596c59d051a0a9492c8479093a126c00781370b7216ec5968377164d49662ce852f0c0244942dc8833024a1e3492c5341909e3a9e38f8715132a1a1c5a9871f0e2a049c36c8b2f09d22654343868914b60cdc07588531d4e06c638f87150db22654343868914b62adc0b293410d921b3424e849b001e04f44d181b102454d06075909b0a5214bc20e84070b3e1b3c12c85ba9d4f0b7c15292b30d92127424d800f026e16e42dd861b06ee1b9c41b873f1d4d) (ReplayFast.packedGroup 6 0x42662759098a26f08dc8ca4ff1804e3fc27bdc0211ef537d62758df49a5f08dc69751358ad647424a1ce0f128544b6010915ea18712f489a508f81e6423a631c6c921852a861108aa094270a645094a7f94fe318a5c2c6cd170913b62769156a2531a3493350e9893646a2845d08b12e5427684e83229f4b08e47d24d4383b2350a78fc48d1e3d2fd62d08bf49b7b13c46de4f4d891e3d325f9c5a517e5437e156918a8277168409d50d98a66487221fc411087d3cb60158f2c9ad310446b44dd986ca376265bc1d9196d353e1118d4f15ed4296026885ea133015c3e750859cfa056c1998fd4a0ef155c7f6c0f90b053ec62eb88b89dab0c7433f87049a9717444814a538aaa2e421cfc98516a636b2184c71d24f236b213dc63924b905ee6c6881c824f353c892404d809a049c6a5839f009a049c529817b10ba40ec98c417b892a140427084df0dba1b5c7ac83ad1d9a09ec1848ca71f760a9413b817b16ca14a44b186ef0dd6481c0ed800f0c1e01245c0427b8b3a19042dc8b81009209ec08a824694a70e7c02681271f623fb481d8ed514a541b676988c694a7316c5294ed59da63b5281dc59d0c8216dc94585b89fdb01340938fed1a973c246a54fed9f620134093839f1a9628e62ce86410b6e0e54925885d109e19ac320859d0b6e0e5453285b9024a0e2c81d8cf725b63fb43678df31f760a8436a87eb07c228e422a8d3aa0772c2c420878d10962134819c2db15c53c262ce864123b216e2775c5cf118d294e45c903911d2232c18a8a52990f0c545858c8719c52ed65da852720fe16ec2df86cb0caa38825dac6c90936268255dd277107d049e55d804d024e0e7c5da84950a52149c1f28c4b1dc2030437c861b10c6217442d92f72469312e2708f0909cd2ed65da8abb009a0e7c77590331896213a819c29f046a2d5c36e85290a4e2c5c0cb8ecd20ce09a40a185b31a8a48fc70b4c4b90aa0e7c7d88853219a11ec425885b0aaa164c6254fb1824e218a775c84f10aa049c431885308f6213411490729ccf1bb45d58d44976b2aec5da8e67092a14a429381971dd60a7c11a912d20ce2e0409a83730b4d3bae24a933725fd399e5da8abb1cce0a7c11a8b570a52149c367819706e6169c08b826a9ccf049c622839f10c643344278b0b107e4c7493b4bb5957601341cf8bb5092a14a42938add20da007477080a709c2139c01485011ccd2ed6093804d188a2aec1cf8eeb10c6433481d82a11f6214a42938add20da007477080a701d60a1410f8bb5116240cc95e4bb5976a218a836cb6d0df20304182503b90c63bdc4278bb5976a214a5b6c41f0cb92aee5b68abb009a1bac37789630a6e0e7c6a581450b7216fc36486cb0b3e40b4133826d0736004436a81970a5e3b34395844d07c13ea614f823516ae1b3c1348acb00cd2db66a58abb009a1bac4b1839f024e3ea45b68141202940c628084e123be137a7d4c863219a213c431884b10a6088c65f81410b7216245da4f3784462ed62fb8b0a96db12542dc85bf0b3e29f428084e109be0ebc83b4abb824e0e7c55d89ff0db20a8480a4abb824e0e7c0268bb50de62db437b86c90d9a1b6455d92c7261627cc0608b410056383c7d48f36a02b42148364f379dee0a34152884f026e462c091814f10c6433458588410f2e09cc4264abb809a2db436b86d90de61bdc0ec849b092a0e7c5b8865d131e10a42128abb00520ee45b182a31c2d2ed6093839f009a14dc29c89631a9632e498589f303aa29942df85890b3e1b5c53e85011769379e76988e49a9721641cf9330976b3bdc42788532316215423d86a9107e410c431439f824e01343909305073e2a04717932895031c84732863b0dea258c98289b103a21adc34286bf03aa1b6436b82a507ae06040b390e90b4a40ea537c7211972192c3c986f30b3e258c0ea81d10b7e405435f439f824e0134390839f1c5e4c1499449b18a6e14e44b18a1f0dea25a60e886f0873f01349828721073e12544f286d916da0a9429b853912c6085c50f86f18d7e2ed4239439f809a4c1477b81270e42213c8c5839f1972192c37989630dae07440ea85050d7e0f442df439fa60a1c841cf8cbf0de2214a1cfc7210de62db437b8a1f0ca2126c06086d90dae0e7c2958b410a0a29bc226844502f60f72378cc450a72258c50f82170d6e198c43187010bef26c44204127809a1c6c36c81270bee3ce414f92f28bef013438d85f72606013438d8715166217dc19a899f0db23eec15086d7024e3cdc75d850508960f744b48cb9258e40c43788a6510ba162442a884f0e361c541878853109611ec961884892d32cc422893070a724c3a2fbc04d0e36049c598871503fe17dc19b80eb262a14dc29c8963213a323c4a581cb252a1824532932c8bef013438d92f3024f013438d8715237a2d4c026930524b6095c38d86d70db20a34598871503fe0c3c285833701a203ac09386c908f217da3c9d2c70c9629922fbcef709d2141479a8c45109e134e426885310960b6c42c885512d248943c087c90f4a1e243cf8c1b1ac2365c2fb8ce2824f46f492d8b6d0a5e4acc29b85392622101c50f800d06e64264556404d9a96134c24a8127009a0a7c70d8de70daa138426f87930e4a2a049698f59194e2e141d78a4b0e551e4e6a58de70daa013470d829f09a6049c38f90a50f26))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac0074b5d91a6237c44d88e115de296255dc71f22a6412438a4a698452308251cc9cb13da29a45ac49978286388c3adc187030607bc0b346c38e3a372c4b1875b0f55038e071885e8d83167467e45f79b9a16e2093c4331a21038e42781270b26162c36186c1009a152407185f715762f4c5ae899714723374784903711ce242c86888410faa32d403689f9241e4a9a66ed31d11f928e60268549265e337469f4997912a265c950888d147240ea55dc04d0a9215ac2b68abb1a121c6c79c930b18893426026854910aa214c66ec861167b13ac2cb85950b160b7c3728833106e1f343ea87e916b22ad42768ca10b0200c46b180069577164c2c48887110a4a84446802d03ba2aec449871b16792aee27585970d820b7c3728833106e1f343ea87e9156a32842679077006224fa2fbc58b0b1201342a485f717a62d7455d9305265e337469f8d09053e08d46928e231ee2058269fd21711d934262c58cdd0b261b0c36085891a1227f486f84eb2036245c454887b17c629441498fbf1081342630d863912123bec4854cdd920234344814abb932e29bc95045f78b2601342b5856d1cca2aec8ef871f156e164c66e8589005a17dc42d4cdd8b161b0c2c48c451202228443991630d022c5466e879495771624950888d0bee00b2093c84f009a038c42981271a122f4c5ae8abb1d4a221c474829f13f2173c47285db13fe388c43787251c1e34fa752c04d1a122f4c5ae8ea5197e34944fc816100122f32752cd09009a2f4c5ae82a11cfa212c4fc8e0f00da11ec2a484eb09a21f544208be3185a245c69fc0f117a600b42278ab7253e36fc2964abb81c6214c0938d09009a152455d888711de23a444e91c910821e5c58a886f241e29ea55dd23f01c6013442981271a123c2c23d8ea521be152428584eb15763c249338d3f22be47245288841107e21143cb87d50ffa1fa495b84cf1bea0e948e58bc3160e21328e5c231045e1ccc39687bd197a472c54b526792224ae456791c8a47f038c0268853024e34247858abb241f0a8c0268bd30286388c0b3817f1bae086c13381d30d9627f255dc0e3009a214c0938d090a924c744888abb23913c2e23d8549112a3bdc60f920e9d4b3a94684c127009a3c2c38d92671a121c6c4ff4d098ad615b438d9267111e48fc684526790962adc88892e09e1701342b6856b024e3c2c9338893005a243c1998fd12641499e02681270ad615b47859267110e00b447483331fa24c7a933c04d0a9230b292ecb2d25b1492e4e589ed0d522b1c4bf4c2d89d611ec4fb8833106e1f343ea87810fd22d6455a877d046208bc65e8c2ca47f38bc15092078e1a00b40ae8289050609040404f0b9e1621828f5cd3110dd3c2e42a884d08f608a43ac882d13ed049e0268549024e3a949828721112a221c907847b197e21047178ef70f013a967528860932f4ccc44a4127824e4c144254127809a15b42b58127009a1c7c36c828d10c215ac2b691df0e3e2adc4cb8f370059265e4cb833703e2481c78551df805a42de1998f36a14b08a47614f0b9c9a20cc785879708f6341a785c83326721e02093cf0b005a224c79b8b531dee049a839c1610286390a7c0c1fd0e25332614f8b5716592ff67e892d8964f25445268cc31bee133c0a9893e81c7038c42f4b099f023702269c9030c82242a071d0a509a6213c0718bd30b26162c2c48549164e2f54584921711ca239c4768641196237343094b0981c62c9c360858b0d8615245fe8249203a218c42c885d1612214451c907297fb214c2c5854917fa2182593c0e30b1609245938a6f0e4231148f58e2f15012c9e1248859164e2182071c56d0ad6038c38d802d0b26162c2c4885910b62cf6320868d20821c4a071cb3d10a615b42b58549109e142c0714bfd8d82092427591250ce220cc3e687d506be133a071d01d005a21840ee88550b2e16542c5885d199219c407c80fb01c62ff259ec56d0ad6164c2c5858923bd1af635e8b3d0d6d399638f858914de31143408e650c7642dc38951df805a216c42c85f78bee3cde38f86890e25134e42784d310a6477c79b50b3a166230a79bc86310ba19ac79b51dfa14a477c26988530a92218442a871b247e38bc96b523f84461b6414693471d86213291ac6410b3a2992753d31d267e23f261fc28f15c6093c0948c3e89a7134c4274e3d8b3a17de31c904089a7429442991df0a92134c111824910c232fc3908e2f10c617dc5ed44d3a3be134c537886089a742948ef84d310a517b62f688e489a7152443088551d4e1c7c1dd847b09a6216423d901d0d321e943c4878f149a1cfc3f484cf074e48d460d8e3ca46b092473285d524dd1e9640b884889a71c7c36c828d0a1638bc80e8223049248943d28313268e134a537c72114de1b5a8efc84f23be214a90ec42508e9485e68688eea40f186c35b51df8446092498046a583aa16fa2e0c5c10d494746346802c9e0f19ac78340e385ce20cc3ea87cd003211ec2538a05094a1cb43d783870746038a8d4c057094d07ae23e81eaa0871bec82150938c82424a7c6c0091f192d5e24a8b569fe303cc7f851958c92485a631c5a318c5462e23e8514a2bf1a649774d43996e350a795c2411e552ec65d88022a2af123c9424abd8df62af278ac0a51e29346e1118d1a9f1b3e340564af389ea2bca528c3a714a1) (ReplayFast.packedGroup 6 0x479c71280231f120cfc5d3800f093a017478a469b87f619f61c784272431172607086d101c608dc2e4866c8cdf0a8c7b8466d9c1e292a2e4c59d046e04f40d591af0c8a190c7904563846e4c2c17d92170a42158c2e486eb0a72258c8d98e4b093a029471f8a01033643142df45c985f628f44f986550cae02747908a011a5e069419f80f300522d022b1c52105f608dc14f8e2304ce46cc4f9809d1a5d14862ce8641236616e228ecd2b1b4e48fa232c59d0c82119485e86ef12c6068c86490bf09a7148416944658c8233846d491df1f2d038607088548697089400340e18da2038c2b185c909a6214c28e886124f21b4407186630b521994070834b111a1674695896d1a561c643888331005a201c2008f3a869719b433786630d361f343cb87d509d6330c5ac822105da0a3c3e7805521321d543d9834b0a921c641878df702a631d4317882f1e350d2e2758af30efa0e1c20b846481c3199436880e30cc60384446887f0b3a19f2070c4eb08f61a6c3e68a050d361f54336866f0cc6038426885491f9a2132070c2ed166a03e483b80e10fca1fb44f687410696251234dc8330d36251233ec23d065a33dc785451d90a61b4407185630b92147443186630cfa19fc3518eff1976167431c86c10c22184c49b8c211c3e127452546a38aaa13ac52b8833105a20dc3e687d513861fa45028cb514aa41dc59a451d8da2038c2b185c910c2134e3318a6f242e134c48890cd0b3a190428e44d3a42e29bc33185a90cca19ac8af84d30b3a1476351851d0c213cee4ce86191c1e3cea351c6410b3a485c65885b707160e548bc8f9723ad1a8669981ae8b931b4407186a30d42172443285db24dd292615286d88b931b4407185630d46485c35085c91066295c990927e8d47172442086a315562252351c5c90d4621044198aab14ae245a351c6a10b9221042b186d101c6444435146a18d42212a351ca6f1222409452987051ede2412350c8530b9220cc3f387a90ac61b440718a49242e13ac7a58221051e49e443082ed128a426483b86a10d4618bc3168581068e1d1c2a983171279441e52b88609e97485c93c8861109a451c11e82a12482292c42d4a498b9221042b186d11492038a572c91720563d2a524c8630aaa294c382885b06361674572884c8b93212c524911110a64a143ea85630da2038c88388610b92218c4268cb5047a0a84572806d24820a142cf85a106520cac007908b014a14e403580508b9311ec2758221051e218c3ea87970aaa356c2e484cea50b212c36880e30ac6485c4308a490ac6214c36880e30f9a13ac5ac83770bb6212490b87d508f64a14426823d065a0a84572828500da3814650854923dd4a16176878d04422b8c09285bb0b121e02524c7d50f9a214c23d85630da2038c942928b111e22542758a6f196a224c0368aab156a394402986c90d96167c2d08a49001d4a2e94291070ac62184537885ca50b1b4493c80e2a4ff243c8a9871f237a1b64016856d054a4a344ca527995762172883d10710c549be55d888ea4cf15b41988714905f20bc3d34ae5964a0a84920446588ca16045728944a4cb262491fcec50059485e38d920f99724b1c7cb5201931247b6016856d0e292ae611e8ab89edf0c3c7b7823d1746405c69f89630c8e477e1fd92012431158e2b18858a397176c43951b9959633da8c7c6f323721bd2883ca5714ba2aaa82dc3311d89361e66e89891d8a00b4695cd2b048a02946c345638ac64cc280dc0270ada358c9444ec5804e15b405191ef228a003c6b1c403231d34ae34681a92252168c684c4030c3133762b58da708021a2c4ce8e0f20b614bc77292f9059618525aec9a717bd289e77292f88ac71b44071856310771c84398ce090a6e14e47cb8a1f0de9158e34c86d101c634242b18731110e22144458893112a3c4c52c8a27155621fc1878eff047a100454f8e39014a2eec168473190c2215468488630ac620ec42c842f0d321cc254fc4010d0634fc4ce800e8e6311ec2758a57106620b43e68d2b13861cc241dcd0910c6158c36880e311ae2a7c5ae84010d0608f44ce8d3f001e38e40528bbb14ae0b44416830f1075158e68486990da2038c6b1857b17a603b407880f319fa158c43f8887110a222c449931b1129158e36880e31a12358c5e9857b01da03c40798cfd0a92158c48b89010b16337267ec23d050a3b14145456390c6215434c8cfd10b211ec2b14cfd91ae162c67e914516ba08f47dfc28505160a840b04d639a121a6436880e31ac6221c442888b112622547898a59144e2aac43f830f0cc63bfc11e91ef1e172ffc752cd3f001d358e6b188609ccb0a3c3cb87d5198637dc13a9107099d358e42a8d631a12218c42c847b0d32158e2758a57106620b43e68d2b1386158c398cb59140a289c1c0831d0e61396638186ff061e198c5ff4d639a12218c36880e311a6235c54f8b5d047a34fc5778a2715560c3c33191ef24c934fe2d18e589a131b440718abba2a61c7c8de8f0d1575335666a894499fb342454f8a570fb620b467e89c31da92a7e96788d905da2aac52e8a9e9a2308847764d09a05223ec5778b9099fb11ec275855514a233f411282270e631554275847b14ae20cc41b87cd0fd2306c5ac873123d933f63ac8c4d105a45fa66ec8ed11be22a4815831b051e08847614c218806)) (q (ReplayFast.packedGroup 6 0x44c7908b6d1c5a10a4212830f207e0cfc33e802b10820ee43ea87c31c2e0f62220c32701c21b4407182fb053e2d5c5e2432781a2172407086d101c60c9c30e85e70fbe3adc370882d1386110484347df846e0a7c6e188211c8636fc6d8826505a9179e3928ab6888315548e4432781a2172436880e301c208dc17d83271596169c1b787df0882028c04e8e4b1b620524716802103ae0c3c37a85e709d629dc19f802b08ea2b644108053156a1f244e190870cfb155433e4ad99c361b541f08a7894ef172406887df0da2038c070832715960bec220809d1f51179e46b88db0bce21b23efc0d10da2038c07082fb046e0a8c8168269027e2bca3e1c47b099e173c81143278da2038c07082371e761b4407180e105f603442e48237064e110404e8e4b0292075c51e851f22d11c168e588fc8cfb43343824441846e44dc16a8021003a36c48c243278da2038c17d8237205a04fc4b18cbb226e28f4214841f014638342938ad9001d034636880e301c21f7c1938abb01a10c9e11b85a5035635d48078683005a028c16a922d1c49034607086d101c608dc33e8ea50cfe2f4c3ef86d101c6038411b85c9260a19f4364832725b23a9434c80d11f0e19fc052833f005a422c69982d1089232dc10c86b881a319fc2a4823701a22e9c677901d05b23894029840d1e7211041d18a4e8cff02943648b1f199214ba193c67d0d9203843ef86d101c608dc8fe8ea5014a0c9c5e981a90a5e0fec79043278da2038c07082370b921f7c982867d17fa3a9405282a30dba13a42d186990cfe3e1c19f802d2116479c8f782d114ee32dc206846d0a922f9416c86b91e720c9c3ad8ff70026014c1dd8ab508821f245268ca100e22132193c6c90b1209940bb805107ba01b423d8ca10fa6492c19389008cff1b4407180e1046e17243ef93050cfa2ff475280a505461b7427491fd0d921a6401480d118423a44282902d1c4e014c1dd82d9081a0fec297854910a611065728a4f156a11044e587e510c619fc3a887c308d237125fec5a30d921b44071800f1e960ca45fe4f4b9e963e1c15185a3046e00b484584011ede40b47fb8cb721da185415e89f89edf3d2c01680a50d92100429784491f0e0a8c2d182371ede38fc134860521da1ae40b689b29edf3d2c01680a5080214bc224908b1f0e32dc86086b9057a05b46924f4b865601dc4fc4f3b893a1b3a527c47b149d3ce6470889b11be2bb452c4ae5956a1f243e689c310662b92785c0a5067e00b484582d1196e468a610c23700523a441328e3f174e3082748c0a5093a01445f38f149b0f0b645764d758d0a06a48074ae58dca2b9445447df8fbe038436880e30b92361c38d8f388fbf172436880e301c208dc3ef86c90b4616945d88725001e2df405284eb156e3a446ba8f0b1e762c7c5068bd3174e0cfa79dc0a5046e389413083fb00a22f9c2974f0b8d923fdc713805307f62ad429787c90a92270c8e488629aeb36c40a481d51c7d2ec617d8bb12492003a5d8c963147a191c5d847df8b921b4407180e1046e19f40d58d751e1646bc09187df1d2205940fd81fd16e91f7e5be861b0da2038c11b902d05460b6413580530fbe3af2785c6d101c603842e4867d1aea1c940d5813502723a448ff8f2125f2107c4ce8bd50a56028c6c48b8d04be1b626bac1ab001208dc17d8e2d1f4a0b5404e894b1c9642fc8ff467d8da2038c33e80e099930fec71249918cc24be44c84c21814a127411b8fc123de14bc15e83fb234e09a256ccbed0af51ece24d840315b2450488190bb1d9519f611b87b30d9d172636880e30b922aec33e4b778ada4a2234dc64d16ed19f62e486d101c6038434d867d184235d42d0859f0d921b4407180e10ac638147858f3b199200847728e3912e6113c2034f3b8b42167c36486d101c608dc1338e270dba0bdc2829197072a2f942df84251c2d3c2e0528237205a0a8c36c82f7232e15ac2b6870d005a0b5c0f681f502fd35d661085a10d9219f436880e301c2172434d8d751c0937462cf800e9aeb051436880e3046e02948cb91370ada09949744c218da2038c07085c90d36158c11b86cf093a383c09e85b90b7610a48c2801d0cbd19f636880e301c2172434d8237053e0cb474a89f90cfa167c2d08e0521da02948968d7505ad19f607086d10cfa038a34dc2370b3a34ac337869b02ca19b4403c59d046e04f491c466d846e19b23d9c49d1d491a6e2ce867d853e388c3d945c98da2038c0708563046e172434d8807184219f4364859f0b4238140528cc91a66193c0a28ee505ee423c865908a999308dc8cb80a517ce44dc13080508cfb08dc661867d001a04f44d1801f21560be404e8f21141a069419f8029080e40fa33eccc30cfa32ea661c01d1ba132ee7128023013a44da610c0e10b921a6c36880e31c463084010867d0d92167c36e85050fda0e5423881431c2e2f948cb800e984308dc7128e2704d20514579c197226d19f6326867c905f492c41f467d8b6e106c33e48078da2038c11b829f1c461b743d986c90b3e14143f68143028a16cc0088dc31b7e381489b91971c4a2f9423883dc8fdb389c3e7c64d17551ece5928cf71c191a6e36880e301c2158c34d46a3a66a236a34dc72510ba1b6415191108b931b4407180e10ac608dc2ce8cc90b9209ec36086391aba16e409e81450d36) (q (ReplayFast.packedGroup 6 0x128c127403d8f2e3bdc427884b109a216c18a82db16e6302c5508cbd194a3134669803d02a6309a5f0c59d19621f6c0928ce105b23bdc420878d049a212a5e2d34f107d2e4e151899696431ecc442428988ca03441448b210a02279c80a4afd95fa26ca590ca7905130344144850114690a2615080d108ca01342b48565146a1364009828895fb288c4fc4289805a0574759828894a715a42b282a1146a1364906828705121b2c11f8241067a07dc0ff8d09001d11960688afd0a02119453c456381a2125493892fe88cb158c0688afd0a023b5c52984e90e4a1b6415184650a922c82232c5630e4a03442328afd0a023b5c36c82a314a64bfc7728bbb172600248f791931c7d2e4e97f84951726312c297809d004610ac21385bf0b6e04dc6e84b9384ee381403f86cf004e03bc5c94bbd835e0b4a590d021239220fc42289ed0fd22c842c09175121d294e11e80d115fa158c3928465092a39bc2cf85a1001e029403d80511c5e370c14f8a53019601aa5b6c27716af14bc77a85289643295c6f64afd8ac62bce39286d68ac7158c9964ae598062b6608e828a95770f7c1b48eb4955708f41948ec89533175443a4a77851e0a4c43247df8df210b47cb47b3851e2a622b1c7df0f6616842cf86cb0ac611940688501001e294c29b853912c629f47cb89f31c7e07242df4a53814a12544b98e390aca13642038051003e01aa513c53912c629f44f98991828216fa3efc7b30b42167c365856308ca034400780a50fbe15942b4802d13222c844dbc0a5092a01ec194805105a20324035499181a211943d9859f092a168400780a50fbe15942b4802d0a921b2c2b186dd0dae0a3415089b71c7237744c849b792c61bbc0cd8e3e9323029437c82ff00d601440368863157a2104417884d0442212a417c84d0f2e3daa3efc49509be1384558844d0a5d1ece06887b30fbe140453c47df8f66034424a8b250ac62c823d9c0d1092a1b3c1228b250ac61ecc28080691c3e1f6c97f856901fa1f7c4f982ff1c311f7e2db86f9071e3e5a3edc53912c627cc0a085b88f671254367824504862c9436b800f00d218c42b480fd00fe138c1b185b713e61bb43758e188c63125426f84e106d6188e13b852e88cb034424a8465046e2f4452586cf1a7e2ec400791f5014a19fc4fa8569218e00b46c481a91c7e389417b83fb13221852232c46501a2188c36f86310b46169400791f5014a27d486390270f662c7c5dd89728f6702944fa85490ad21ecc01682d924551ece57691c88c63188c23280d1092a18c474f87b28f8707cc0c247b3892a487c007474f865600b2318c6df092a100c3d9861b144e0c8c296854922d602740d4861903fe18cc167823d0c62218a319c1d9061918c6370882d13864722311c46501a218cc75b86230da21b2c5de80a50c6227d416a91f3163d188e31186d08c67119475e86330da349448c7463381a2189431186cb0b46169400780a50c6238fc58f82d1035215a419f46318dde3e5c1fd8e388c47125431186ce8c4b08f473782a11a7e1694007868f014a01ec19589f514460a1a311c4950486091400784030c46252c3758d3c8c4736a490d8afc88cb1194068886310961674737885d109a0c6c3358faa88cb119443044d389a643222e4c38f0b6d0fb62aa914a864f1004707852c8467406c01640d181a22152086c143205903863e68781094a08b41158d8081a317241f69047064e1b440718abb07da17240708327260a1a64068810d1d6e216411986e1105a270c61e855514a64552119c62117c215547899154821b0384193930501a20fb42e486990da2038c11b82ad053e09c42858623188a09242758631021a3bbc37088330f9a2d6455a837d00a600d441081010465188e27587c287db17240708327260a034421f83ed11ae238496788d911be1554574443f8e3e2ada1f6c0e1064e4c14068874f0546172434c86d101c60ab4285847b188a13ac3e186230c4a3bbc92586e10fa61f9441f8833106a1f344008c1b16b22ad41be80350c66242c455907704561ccc3de83ed133219d433b875487db0fb421f89b68c4b13ac23d8917205624244548a5920be29446268841107e1f343ea87fd1836133c2fc83a507da37fc3de462389d61f0c23d8c450c62188c5f086210aaa20bc8aa462389d611ec48b902b1212296462686250c46210441f88450faa1fa42678cbd1e9d1d3e28586d101c60ab407085c901a20c9c34c9305054609c4717871f139213a4318847b188a0924086924b107e218c319ce710b8e2aaa086c47b122e40ac484905f189a294c420883f0faa1ff465a84cf0bf600e41d2810d046518c63e1847b188a09243a78be10c6218cc2aa924b0fb63c4c3e987e51daa47ec267474f88f6245c815890920be294437f8c4d0c4a188c420883f108a1f543fe87e9196a133c65e8039074a1d243a2874f0f72043454b47c388f631144818901188620bc5554705865a39f2193c6d101c6172419388590b9e49e233ec22d0e6511066df82d6864f03442e480e1064e179c220890326122442220c61d219a155437f883f13da1b84480916d121d0c9e19385c90da2038c070823705f63e94382867d088234da33ec0090a72258c09c8e4a8883172419380e10da2038c17d8fa508821554068904709d61c140068009046e28f45b88e4b0272) (ReplayFast.packedGroup 6 0x37b41768dc5128a20cc41c878d0e8240641a38ae304063c92785c2a324152f269648659043a076c08b85a7002229e42818bc89d9706c42b591bd25e61b5c36c8503225d06c676581b10d263c3438841b19d9606c47f291ec83633b2c9008ecb091e3c2c0d8843f23da2c4e19b870f01d614bc5ab800b001a0dcc58941b19d963c2c78a86d9054a47b419b870f03613c567d68b609e172654389856d066d3b2e7658fad0d123cdc0f886bc9deb0bb41264ecf97263f241234ecb937a2faa764cfcf10412ef6297852701864aaa5bbc0a3066215b4013802916ee1a8424d82370a522d047728bbc9d8b32dc35c4ebd93722eec8e14eb78f2e1eca75ac96317753ace19f86a09d6307d451d4ea5804e003c12286a095db2bb437f4e9f863622a2350c6a105ad3a4618f80248c7f068c31f86129603029458089729ce31a6c6e8813d0a8e032c8484b4197762d044dcc01f137139be0cf82d496034a045804e3b936e3c52421c5f910861c0270cc0ff01e9385e4458221114138364b9800e89a714dc7cb89630a72252c0d184d2931b263436690170c8e0fec37c914d0a5526363678e81131a192437c4df191ae239448190290ccd37766e8809d13e616dc37c83951f2d37462958b4108364d226e2cb191099369629780a5059238143674d8788a22b9429780a51c0a4a726b5c3a31ad536060168aab85422aaa6bac44d07b1358e12191b7059e0b5c0e891c09abb00441f14d3799de2412679c5db10e933be2c985fa99930fdc2164cb5936e38fc7944c4b804e00ac70781372095307e1108c1e987b169c5924943953a2f144a14a3b848a28ea5e2c38b001d29763818a5d0dc52e2e0eb814c81a308f45928a810b3e029471c84071a6603424aec9b112ba16da5adcdbf05152bf66df828495032b946e88b2494df03641a449b18b76075c2db497984420a3c6bd456389b2028c8f79145001d136601380291ac5034600f830c809b034424a803d0ace013426c8501206a13841d783ad1d621c6c38f8ecf09ba00b419791ef001e2b94765807f0a0228d40088ca689b3034401e856709b21c7c6d286d689bb00a44bc83311d8a3ffa26cced701a200f42b3804d092a485c57289b125fe3b945378a8109b22aec11944d981a200f42b3804d242e4bfc7728a8109b206bc26e8e050ac62eec71f4abb892a292c6d382c913e92a0690b8567065e34ac8f784d91c0a1372537c0d1007a159c02689b1092a2b9490b8623002629bc540802b02ce3f5436a925708a2115461e4a818ace00b41978b830e2a20f40f98e3a94df2b94014901b1be126c624a8ae5242e159c1968b2523de374232fc01f003a198226ec49515ca1b3c11b81470b711366215865e851308540ae8184807b0a240268549007a137498284d91361294e5678bda9363218c5ed883f107727b49194625a6b622f226cc4dd01a20a2402685690aca0a7c57e84d90db913760688289009a15942a4803d09ba20ec390862513ca26c424a86f70de62d8c50f80c10a5a101c005800d06e6091c5c0483b90c621843e7cbc517b5189626e8a8100791376144862526ae137401e80d10e421a3c4f28b608c4b0344144804d14a64ca226ec0d1051201342b4803d14de4d5c2ce90710d8218e467b838b24110a2601e862501a21404144849510761b7426e8b5b046e386c36787cf15760ebc1d6867f16da488475b85a70a9215a4016811717160b646259052971708dc725809d136d19fe24a82370d9e2ff400780a50cfe15a47b6802d00a209844db47cf846e140424a859d0aee167c5b6800f0aca15a4052802d136e389412f87ce96b7137431280d10a021b7414482a495cb168474f49b7a44e0b5226ec0d10c4a140401e86dd1076125411e8e6f053e3eec5ad89b7157648841d783ad001e431c09082cf15ca2eec26e85271d96101c20c8ca6936f08f424a859f0b4226da5adc23d01a212545fe8d3f136f40c400789b722d529ce16c900693d71afc35a81f3043118c653988c68ac716842b18e048c4b4734144c8630c4a0a24068803d16b614044e4849513ca28d43908b6d0a92218442c884d13d63c3c310888c8c4b034401e8b5b0a02272424a862517fa279439088610c6215242b28569163e47d412280a5005a0c3c0fb82d51b0e1c0a58fc00f00fe2e2a318c631001e25cc5dd849509c218c4007807923ea091458f8f0b03ee38fa625c6e5105a270c8b24c3d892a300e841852e93d70884176831b051e27ac2f54bfd848633ca3e3c7c708d12d6e1448b5a8d1f1c84717428990c6034401e8a6f05121254347850113922ff45b68549180645925b6c49509be138431883af16d92ff63608a4b0716387a347c0d1007a29bc144801324da1a3c41f89ed17f9308642884f510a52ff65378bfc8c471254311468f807a0344610868e8c47137c2708cdf0c45308624a859d0d8218e483f8d5d229e45ac2974c03907e27b45fed10710951a3e426831b1b6e216a232ca5710fd0a2624a823d054239bc555859f0b42003c052807b0d1e014419590c7211615948d2403d807a421c01e828908ca01342a4910110821e5c88884a297c30f841ef842108e9128e95c88b8807b217498e8465051203445f585011392218c026854915ae1b5c1468725220221143f4883f0f3a21042858be110a61e3477b803d109e212c42d82db189a)))) (q (q (ReplayFast.packedGroup 6 0x14cc7698ef5218641444938ee9125a1b4c8868a79053205048548dec9deb41444938ee90da629e414689b102821b2c2df8e21053224aa774c81d13da4482769cec50a363dfc2b58ed3131245ba769c5670ad60edc6d08ec50a32311c2b6880b00593b160688567091e3b147658ed1a186141c2604ecf8bba232a765c48f0ace03448d04ec59b423abe2b380d1091e2b9471a8c890722486271ac48f2341368606889209a2f2dc468b4bdd95ba37549568bdc9a77088c16d8299200931560508b5697933fbc4534b2d9f661b4a231c81d104a27b43f49203219e23b42c1858120ee03ec2318c5490331e2c4f690cf20ae2402406c71d1509202e197927b001d18c623986b88c57241c47f8621122514967bf85310a36066c10984731d8a0b4a174c2e90e6d14767ac840716ae007c770433781f60d22170c23721220bdc0e482d483630884176893881a3123c0d8871f066e03442b3851d20623edc5408ea6846734ec5f040d1866e06c438f80d10466140c36e83971f763abc2924233866e03447db81b10e3e3a9a068c1b10e3e1c6c817833703621c7c897823300260cdc068859d19ee123c5968cf510320cdc0d88a231a5209061c8800e84670cdc0d8871f225e0344247833719ea06c438d82330e3e1b7427482e10a9215ac386870914460edc96c862b19ce12dc415852d001e36fc1208dc28c570c1c0a5880d001e09046e1828300da00fc6b88f7f22c2186c37088330faa38d426a83a30c610b860d8871f066e123c38d80d104661b7467a862b05c24b646678021003a11dc97a83b51016003c1208cf71b863d6403b8609005a2b2e199871885c30cdc24786dd0c5633d4170823522fa1b465e7800e8c57123c86a84b706450b8619b81b10e3e123c38d8233002642146678021003a11dc97a83b510162d4c368909f05c2003a119c32d1a562ff46d3823281a30cdc0d8871b091e18ac0688a81159608d414f8b170b3e003c030906704d205142d991ab06152b2e0d8871f066e2f2456586d5144629e26c2c29710912f260d8871f1bda123c19b862b150203440098acb0daa36146678d2913621b2c6e18f5907ca216c42e861f179136160d8871f066e2b2c24784b70a4e0f9442e8ded1792187c8374d29999e05040c381d30b7d333e2478cce9793251441a880117912b2e89786dc950308fc4c340d1866e06c438d848f065a08f454080a523de28a42b5919b01a240248ed462b83621c7c19b848f14f20a84511862b1f9a0cb411e92211ffe0204142462b83620cdc38d871f0c5637b453c82a11446187456583e5128a20d44008ed117932f7c8374acb83621c7c24785270a5e14d456e909525e2029a511c56b0ada481a315c337091e08d414f86cf159618ac08e800f06e6288c0ae8369235625b4976923b0a4d288e0b081fd1b42370c5e687188c570a7c11a89b31a520a0a19bc62b03621c7c38d83370ace13fc26e8a2316da0cdc2b384ff0c45288e2478d2b17fa288a4bcc2ed12f10cde31581b10e3e123c19b851d0a060e5c79985250ad63814052852f1d9a35d2511c02d1053123c2b5868b080248f429785a3248918ae31581b10e3e123c41484ff25ba2db4996896b8b3a3cca414c51d066e140c31581b10e3e123c68183970a4a3ccc29884c3005241ac2ce8e05207a4c3438c481983621c7c53c42478b3a025c0508d492686091a3e1c00b001a091c5e746d18e321b446d384510a5e2b7477346d1805a20f43e1462b8ad6159c0d8871f066e1474292c48f0a06340c1cb8f330a62390423a83d88a3b06c438f8bea866f06c438f932c85cb140c4e441b18da206c471782e4836314740d842e5937a3b2c0d8848f167e25ac17287150e220c3c34686d70db20cdc14680eb0a5e14a48e288610c0218343048535096e257418385250406076c0928659214243fc3158bc88cb33bdc419878d1dea212a292c5250f4e27b476990a08a4b361442542e5836215ac2b682e523a21c4a172c6d10ada03f459f896b060e26f400981b1091e1c3c19b82e503ee07c42ce86cf1052184c30c8ecf1a92149402180ce85cb2cfc4de886103621c3c2b6833715be2f9c368906b144607dc0f880131dd225ac765865910320b9442c8d358c562172172c6d9002625ac7658ef70da206c4247828d030205340eb802112ae0e742628053263a0b9240cc48f0a3620a425c86cb0b46428a32ccb3f091e1b6c40c828d0c2a186c32c84c300a621845e48ef710661e3469a884a9dd3123c2d28fc90d9d25ae55b86d09023369c01646d183621b4475f88110e2a369c78648119d7e0cd440892e30e21204619a896a8da306c4408851d8da214746959267149225ac3884a498d162622408ca4915be06c440887150e26369c2b691d0902326f4835848f03622f441db8ee90b3a20444b7800e9dd306c424786d71e2a1c4484e868d21aa0cdc774927d1ff203ac25c8c629e2b123c5e8856d0e1e0cdc0fb8f151e423c9667386590c293c8640691db001d3c567bf8519105212e430a86cb03ae4a62765c1b1237a3eb43408a5b0ada3b2c35e821500593b2e0d88a5b0ada46f48b381b11f5a3cfc5b04bc99c9a498232ccce70b5e18620d8c48f036200a4015856b237a1c5438892c9061e267c22584510a4e14bc7bf8ecb065a369416482bf0596187432c86cf17923c2c36b8503205e) (q (ReplayFast.packedGroup 6 0x3402980d1177a203441481b31e523bdc7628ee91a753ca634483331e513ba649186e905be213a414cbbd042a33a402980d1101a0cbc5148ee905a60a9c10f81f510523b1279cc0d11e6f3c8442f4f29842a4562790c5d110b104d609a82a89e3732dc7bc4ed3805210047734ed1a0ba248c4484ecb86663f9a021c043001d3b164488913231a417449c4e138e521c52701c44d06d62d5a6f5cfff01d61c626cfc13d1c25346e1979222994702947024c958662028c6994bc181a2217a5dec0d113ae217a41dc83b10392576702895c93af175c42e49a59bd617f2414cb2d103a1e2c491817f024a09444254817879206021c2c385134a35a2318ce251d89149620a858089bb22f4912889288c7118c2928681105213742ce863904f631a430985b90d7207b46e644dd81a218c423184dd0a4a496c4898681105222ec24788ff13ae00a47658c950a6a3dfc2988891216a2e9423988330d721e3410b881710f1275e068863108c61374292925b12261a0441488bb178214d47bf8531174a275c2008bbd0c2a22440c48da7061e346a4ebc9d700592f0623184dd1b3e20a626e84631f8634ac4148bc124c918c626e84630e1a1a047018c950c62167431c827b0d82330c59d917b221e471264ac48f00523b2c29a8f7f0a622e9465184730d72071c0e881cf12ae3ca2318ce030e1a3254231868109ba367c29a8f7f174a18c45decca3091e00ac2008bbd001e18545f780611b9a43ca318c70d192a18c40164ecb8646149c29483fb012e2e948724e0388c61c343408c951d5e167431c827b18d216e430986b91b9a08543f5463188c61a0426e86310e31367e247832321aa497a318c48f213a07c486a927d0a6a14c45d28630992b118c26e86811052262438c4c0f8b3a26c2414c68b080226744144bc18a66192417e86f889bb0344231856b0a4a1a0426e896d119a17842e9887911fe08542ce863918d21ae226ec4630a4a137475785dd0bbe167431c89fd10d513762318525101a159c26e85dd1186220c535881d13da480a292c0d10e1a4142173c2e71b3e3c6a26ecd2b12d9118e068885f192a118c26e92d30a4a12e42748c0f1efe14cc0688e0317823cdc419873d0da62cb414682352276419a701c729258934a68488ecb04d1303e2928533192a118c26e92d309d212dc0098bc1224a20cc39e86d3051a303c6948eae89bb14942998c950a623dfc23184dd1d5e123c9438ae51c06003c2cf83911361300e1968ed089bb03442478729166e137438a832d1d76267c2288c02992b3b4c64a80d1124e14947bf853517d63c8479b88330e7a1b4c1468b2d046a004c79c8f850cb605142df90c304d53ce610b813f030d3cde7bf90cf0dca330c0a285a10b3e0b64794cae1001d3c86292853317813b4e2928533192a03444938da197824494419873d0da6177414c8882992b14942988f7f01a2368425e8c95046e3894896909104d20cb4765c13f055132562928da10a623dfc231848f192a3abc9438391199a003c701c0a516024c3429784450d72071c0e88e3e992b149429980d10942380c187832f06620cb464a4e038a4a14cc06887291d95368606885250a663dfc29a84631b42380c757928722ae16fa701c4631d5e4a1c4d885bf0b3e46440e48e3f1c053b4611e8fcd1a661a2434391b49b430344292853308c6123c25087291d960c3c1978331065a325411b8921233e1b3c7028920992b249c4918da1221a1b4c40e881b104e1e2c4a88741205e37b41768fdf04421ecc0168155049e02e407c8031085e3252765c4630e291496231848f0a4e14a466f85250e1a3b2c273804701d200b413b8fc5237e3f3492f8a8119cd38d62478e349d973b2c068848f1da23b4a69dc8931a7622f2765c70d091e118c2948527013a3b4c2478ce7211a452432d8ccc9c6b14a46748d709b434434369881b12a237dc6f6470d8bae3b3a292c48f08c6149c66f85290a4a1a2438684e717060ccc13b49d7842618c2292c02b08c60344292872925621c42386c0d1091e118c293802b0e564682292c02b091e118c293872b0a5203446b980bf008224844f98f0c88c715ac4eb853108e63dfc29a8da101a215b4231802d119a1a2410986b90cb63b2a231cda101a215ac4eb853108e63dfc0da8535101a159c493854912da077434482130a4a1af435c870d0cb6073410084631f0a057459645258ad61a24197852493af275c6d0880d0ada15ac2b380d1091e3ca4016891311763bd471a900907220e6404384731e42186c32d809b001e2a045e44f299b4203444eb880d0ace249c2478eaf1c6a430c8048391073215b42b5802d0ad611cc790861b0cb616d404d800f1e52030411c826c9e532f0493186d3051a303c0ac821502fd3c8634486b90426008c04d8e0526893c562e888fa9d5f17442ee88c693af03444eb8eaf1de93c3670285b69deb2334765c5d311fd275e2478ecb1912402471c89d707222b9400749d79b42123c4eb82370d9e25b471b85af0d12108435c821516c1275e04e85670ada15ac4eb832d047a41845b049d79b4203444068567124e15b42b589230da620744f689d717823bd4239802312da084c35c861b0ba225144454ef5871a26e4762800e9dd3027406489b712d93b4e0688e349d8b090c01681a513120b3a6d0c0d10ace36847628f7f0a62) (ReplayFast.packedGroup 6 0x272c72e8b590dca41dc29282ef12b51ace2e888d68c63084c2b6856b1c0a1a6c661863119751ab605381350272159c48d856d0a92118c3568c731ada0a344918a231f8d1ab60538549026a1a642b3891b0272118c09383bb03ba207440d8825139629343f4866703722d642c085830a4a10cc23480d512991a46113822520ee24fa231c8d9206e221446f82ed053229ac374881d10361cf431486270f1629345b587370e8a1d8c2318759099e089c11284f9874a1cb2231c6c5090e06ce02d824e824f029c2b3812701c61acc05385490ace04d40d986c3024e038c5d682490bba232445688cf08bf164c6164127814e04d40d986c30ace246c0ee854908c6049c47588cd122613b43e987d513da1f9c372907705de117a093c5670d66118c0d98237065e029c09a86c30ace246c34c856b0a923abc0938d6d051a388c27c8a3b059e0b5c702800f1c4a146c634864d071e332227cc91b03ea3a54596412788f6207440d8825139627b452687e909f2199c8708b590dc2160429283bf0c52049a231c0a708c506ce2b380a7123606cc0718da1026a1a242b5871d0d7a07c46e041b3826a159c2a480a708c604e40d988eb119a244c8c684ed17321b920d9c1350ace15ac35981b3014e04d42b3846312361a243488c731ada148c49146918ad604d4348880d014e04e42b384631236207440d8a4d0d5920360d98e048d67177446146ad8ace152423d8a3921c11a467578ef48a4708f40ae8de882730cbc09c8f9088c72eb446e43d9903a206c4f68a4d0cce4952109c689065e029451d8a0d03da389423886b9196e107c71c41b38016029c19780a5048a370475e89b6826b029c026856d0ace029c0d989d701c60cbc09a8921046e1b3c70280a5147628043948f8a8367217c2b380a70a9224842eb88db207223a4482888f14d6164c40e881b149a48940dc88b900da0cbc09a880f065e0884452823d0d9e3814758828a83330b6457141598dee345c379413992c6146c4c541358d9a148c4c98e0e8267174445a40d18d6607b430940a79782118c05383971e41029e5de80d1014e1b0479b40a7826a04cc2318bbd091e06647bf8531014e0e5c1c484bd0272056411a8b171e364b9c0d990f50d0e169c7ac8b5315b106ce5de8463091e2b2c38c86b9213611bc0164159826604d40cc8f7f0a62029c25e813901a22ef4406821282732ef406882371c4a300c69440a783323dfc29a8135177a029c32d8c18814f0564231813503323dfc0998bbd091e206458b80a70d121a1c01683350e2a1ab409c86911c8104e61ec83dd0972004409f90a8814f2ef42318acb0e320cd401691b90a6a123c955846f1efe3b9c053800f1c0606cc09c83dd097242a4008481981a22ef440681590266084e109881882b3118c09a81990a623dfc09980d1177a203411b8e251806325468d8213005a1a1c11b8e251a3600b4237815921223c6c0e786b882b32f1c25c83e30022085c35c861b02b220744f688298dc221820ccc0d108c606641cb8f36833304d48d591db091e04cc293895d1e7104d62318135072e3ce209ac1990266118c5de848f026a14d47bf8f390cb633344d885bf0b3e073c00788290d0e11bc35c482998aa00b2348c4fd0d21202e701852e8ce306bc696465986621c620d9c46f1ae906660688bbd101a04cc247802b0d1204d429a8f7f03322b2c0d9800b16ae021c1098bc70ce2196c2df812502822f0c63b8659224919c61008bc88427118c27e8b6c836703445de8689026a009c099848f03323b9c29a80a71c062b2c406807f138220620cccbbd02661a240afc32f0e3104d671a813381a22ef4099856b0ada00b409a815f03320024005880b0ace203440c419988c60e5c8dc415f8266118c09a9009072e2b7209ac13302be04d411d91db00c23dfc78d8c18826b03442b3813302be2f1c5de856b0ada00b4344800b0012152440681350a6a3dfc405865b042616fc35c814108b606644148c72826b2ef423186890016002424781351ae2017c873865b080e16fc01084711f96051a0afc1330ace123c0af823b23b6018428d805123722f9a0ccc891117619c4489415f977a15ac2b68133005a0664004800b1016159c40680d1178e057a0ccc56b026615b4016813501a2159c0998bc7177a20340afd1b9036504d60058bbd101a029471c8245065e0b444dc8406826725b4231883b07260e24099856d0ad6159c5de880d01a21a240078631026a3dfc109819902be20665e38818826b15ac2b6846307260e240078631218608e42b380d120122f3469d8dd521c604d41344c19828a16fa41dc13323562ef42318f391c0a196c516481990be080641d8b2c8367216442f8b2d103a27b442d886124d2213a099c96d08c606cc1c4839701a22ef440685670d12003c60c8f7f0a36084c0cc815f04022f1c1538133103220740accb2d10bd04ce1098159026605fa100c32f22dd057e199815f040130660d99009010e118c1c4800f177a0e5c068880d0ace2f3460c8d3b1e422f2645d89130c562f2269dc33302be08fc1454c1981a22ef43448463072e15ac406832f034a358c0ac8f85183106ce0d9896c9053319c41241b38ad62ef4231848f1e7238147998a2d0b761a6c4d884e90c36196c7bf8d7119d237bc2968407001a051c2b58f7f091e35c4674852d080e))) (q (ReplayFast.packedGroup 6 0x2cb44eb815f024e1a24053810309ba13ec5c181f10a1600ac27c8acb061e15b40ee81e5103a27b40fd8f21103625444fb8495004e00ac4548c7704520a5413a806d138213840dc83b3079e06140c08143054d079641287e91036254440e87fd13da22f445b88971cba1b842c982951b3a186c31386290d721cdc3a6874508b61da43bf85870b0203e43a880750cea10ec0f282788adb237c45788d911360b7c4968229052a207440d91e10dd21e744a886270c520ad495282748a3b177c43b44fb92363e7c3448acb0b85137609384dd13ad06e600581b889f3125405384e909f640d427083ad0a39057e093832f0f8e057c19781271c25057e09384dd1a5600ac0af8127020613747cf415f892a2c0427c892082730eb46be410383ba049c053850b0992057c08180e31a560cbc3e381388acf04f465d422f9226241c2c9847b11fe18ac5478eef106608b411587d501c215ac3aa893f1d5504e648989070992243409c90591606187c2a98557106a1ce440087c11ad22f7a081c4c9014e057c48d81270a161c5c790822f0ace1a2456581030ada1a4678c8b2c8afb16744be456d8d122b2c34c84c903ba225c2b6892d0aa6155c40e875513962d641bb857d0d8222da2bec92d103a272c5ac847b0b260dec40783791bfd040e23d81dd117a22a41148295062235b440e881b104e272c3ce8951149a1d044b282750ad635840a9806f127e1a442a987510e96040c3b987450563334c1584567824e057c2be80a7024e057c38b8f210a16132448d822f08f6009c0158b37107a07cc83d85d7117224142b385930da6353c2ef828d111e271c43b457d8d1a2cda117c4c911be22bc49486891596442444d892d05be0a542be81bb0b2608ba41dc0a70d65206614a857c901b40f42944717824e0cbc3e3871686f724b441287e9103a27b44e58295033a32742a98557045a08ac49e872f0dca39741bd82ef23c91c5e053812702be0cbc8f789210992246c70285d70bbe21dc625890f12b21ca44478717046e27f40a181f917ea0b3c65b908d0b751f1e34487188c63268c0a080228ad7155c6b3415f824e13740af885c8acf24142c980270056029c40e881b24ee159c641415f814e13240af85d701c5159e5658333046a20f41ec828b093a2ac21ecc2351b45057e01581271a560cbc2b3890d1242057c0fc8a3b1c0a17642ed88cd07b221e22b3c32f1a5600ac093892102be07e451d84f99c0a1c342eb85df07b221da26ec6891305118e7668ff287b31f6c6ee42b185ba0d1c0db82b082071d2c3b186fd103a1e2c4e5801913a631d402c8103152906e624d836b1dcd049e093896c833b13ac23d829512b224b44e9881d1036209439e89cb13da29343f48b6b16b21b94665858100b210541778c38824f029c02680a70ace246c0ce8549024e34ac071856b0a1613e419981b911da256444385df1fa221ba0dcc0a70ace246c0ce8549024e34ac071856b0d5a142c27c827103ba06e41ec86d30532218459e846287b3029c2a4856703ba049c695891b01c606742b5850b09f209c435681b90c6220720dcc1b90ba229ac2ef88b51102291c43441b9903a206c41283d9139629343f483a7156a06e483b84dc8d5b029c42944f98be606ec27c85c3a4aa27bc44e44f98d3207742b68691074e0e9427c86d30b860a6423144f9903a206c4f6895109f11a4633387d30c6327b4918456d912e24b440e882507b2272c3f483a707462d6483b85810e7214943e341bb91a6237c457889b05be442414a892d0452478440e881b104e27b43ce8951149a1d040dd82b3056a302c0838cc1193d15ae3948ebf1252175c47488b9114a442c4878b3d052a429227ccf47090f27dc454419d824e121c0938afb024e34ac2b380a701c6246c346856d0ad624843208f09196243ac0ce8fd7125604947078963001e1b3c6708cf7043e0b6449189dc89bb332c59a44878d1a1c745844139920e244c46e88eb1236243482c861f1606176441988350faa20043338bdf0b9e0e9c4d34135a4ee22e2093c0a7009a159c42a80a7024e152409c81350492214c23188610b262cf445b446390c230b44274231967a30b2117c2df103a206c39e89ed0f3a29345b58e4d0c52189c3a282b90d52133c118822f09f10ae63b686c5090e2a8c0c982b8826b029c09c8567024e038c09a891b0d121524231847b042631cc6b6828d1246288c9354213903a206c4f68213116e223457b89088427164c89284dc8273159c053812701c604d448d868903ba152438e86c3042611ec93589230da6206c09c8a4d116e223445181b9062201bc5934139814e152409a86890ace246c09380e30e3a1b0c109856d0ad6207440d88250fd204e45268667074a0e9c2c981b900da11ec4a8863111023d1c354887f043e0ccc7ba46318b2648940994213910a29ac41287e90ba2235c09ccc6b08b61602093c1270776159c09a80a712361a640ee85490272084c48388eb11ba244c2c9847b0d22224431888ff151e20cc41b87cd0faa1fa460d86670b0241dc1d38b8e8d2323ac52b8833106e1f5464d87e90d22199a109c0a7026a04e409385671236084c4768959110e18c4291c5d111c9084e05381350272049c2b3891b0d12152435682130c6220347c285231659203635981dd103a206c4128a4d0fd2199c87d83a713da) (q (ReplayFast.packedGroup 6 0x6ec0998279052a0dea13cc47b0da6207440d8827139627b43ce8951149a1d0424381e50ad608a418889651ac209d40aa8153127a01bc3b782b118e906ee46f81bb115e226c88482df103106760ce8051024e496c7cf419d80a2049c92d822f014e09e40ce859d0c8232c481d8cf70b6e0e2c2eb85df001e04dc43b427980a2049c92d822f014e246c0ce859d0c823c242db892306ee1b4c40e89cb158224a2117c22f00a2049c13c868b08022cdc4ce8e0f226a14bc36580a5153d09e613c8331020600b213cc22f024e01442b18103102108be0938051045e0674907859d0e16134c4c6422f824e01440ce87190b3a19047af861323f233820cec12700a204d692d892081c3068c30a4051826a040c09380a700a2038c07088a71f9a0cb411e87150e521a1c016830901462d0426e40e1814e246c02888dd024e04d4475819d0fa60794483859301c61fcc3f287951226142c15c889101c216a41178833106a1f344008ac106ee09e44868553198616dc2dd864d0acd09e62ec861f16b908be2c986e50dc2397458183d905de189c18b81550cee1d1c2e687c50ff20e8c23485f10b020a4c266827881c3241c2c9891308f623fc1178a8f0cee20cc41a87cd01c2200456087bd1ad22662184c2371226241c0538103024e00b45bb80a30662137416b82d905f2062408981210dca20d4933871910021ca43318cef134618aa15cca570442326c419419d9226029c46e89cb13da2ad45608a570dca1b844fb805306ee224416c861b0c5622ec11b826d027a051470791971e19014642a82b9033a029c09a891b0206014418482130ba2177c014812710b22124053834d02863b947b391128613246c369828d1e42084c11a8e231fca0a0c8398284842748dc36940518d5a11ec18482b9026a0674053891b103a084c2b680a713da433c11a89cb0206049c5aa8d6515821b94370868700a60ddc16c861b14721c6495a83f304d21b24702827d1dca014410c809b0d7211b42a3456d93da433c081812714721b242cf85a116ae003c050802c87e715b43648e050a52149c04d83f30cb63064011456d962e16ec09e8e0e869b08d414e8f71256a1b244064309826a218215cc19d014e04d408181271f9a0cb411e87150e521a1c0168b770146137416b8b4105f2044c08c812113463a5414e8f84833b029c09a891b0a16067421d83090572228c7b188b6857310ec48d834d1e420ae418444fb828616fa15cc2b90d22225a1a6c8af221215b2184c8df117a242438b88a8833b029c48d81350bae0674081830911a623b444e88e7125a0a542c9881d10362094413895913da36744a887e90e82221c3728e5d0dc208dc16c82ef0c36189c3a487450ece1374016842f0d0e0d343a8831702aa01d413c434d81f20d346da858689bb028c19882d08613029c48d81350bae067409384dd061213ec454895910fe154c2abca39103a2cb22a9c0a70d9238142d0927289f7029c48d81350bae067426e830908f6029c0ce82951ada20744e5886116b2274c1bb80530572177c43a8d8d111a050c2df864d21210ae614a8d6d08f6274c40e89ed0dca39744ac86e105de189c3a487610572162451c430986120dee2e888a08613311414a8d6d103a208c40d89ed0fee254487d85dd0ba223ec372837b1cba1b84177830889bb029c09388df113624b440e89ed1076177c2ee886d118213742378687014e256437088850c3627f435c86c91c0a168410b919689bb040c09380a7131200b48f78b77014638141218d3305a239c475a8dd087b31b94370907705de3a620cec8db11d22414452890f0b2624b414a819d193a2074411881b0aa6155c116822b139627b43fb89510dca397437082ef18ea0c26313874902aa0c5c33b8674857320746ce8058826b040c09380a7026a0f6407183091f9a08f415c890d08a2176c2ec892110f2233429184dd0d921f6a1ecc1350206049c2eb83d90cb223a21ecc1350bae029c093874d130a0f6445c84fb0bbe24842e1887689f7223c64187e087b3175c09a81270e9a261401480a702061b0c48d832d07b2223c535881d1396177c38684fb10ed1d360938103073e3f947ce47319b5a1a4a361c8db0cb336b44c28fe48b874c2c94f930b053a050c5da81431cce444a291c6cf194614ba1ecc2fb1c5a280404e80a507b245c408c83a7839206ba09ac13510bd0ae63498659005904d608181270bae04d448283a70e623c5209ac5d70206049c09a88e9074e1cc429141358bae029c48d82b90b8604d445285930d86248c3a6413585720a542c980a71ada207409a86c30e9b3bdc64e4731930a1b0c38e87930d9236b458987108e2f164c11482951939170e2eb85c28ceb173413983a51bfd13ee4908103024e13ec7ce45c3874e217215cc0a70a1640dc46d889b052a1b0c44286d30442207440d88270f161e744a88741074e22bc1888c0b162a489416d8a131b2e484c0aa821105721e0a1d3c71d0e6107961d381e489f71c6422884dd12c62b048c483771b0d13764b9852b1c0a250c04e89f283cb154c33341b9916e0c44451415fa2c62282081c0a7009a040c42f4139801604e2081c1b903ca1a34053810302be13740938acb08762e0c71e8f208877246c2e141e5824e06e434684dd166d06e605384dd02be040c015812709f613e44eb86891596) (ReplayFast.packedGroup 6 0xddc2df812503321bd23d5c82d14ad1e4e32587aa8ec7130c2138b4e8e6f167c2d083971266003a398c73d16591bf614a86fc8e5b08d47b846bd8d7a1cc47ed434d96e20d320f5c1eb0dfd18d62ed88708b573d94600443b828616d46ae43fd884e09b485584bd0a810e0650d84c0849732dc06685a3084e0d948bb8022817b12441c884c5196e16f2001c9ed139611f437286e1094a070c05e84170e8a1cdc00d87630f6a20141c0800300b2092c1fe843b0d51000e00180350b550e064e5847d094a105c3ec838106f218d41fe8059006a00cc35485f523150ff64e584a5082e28141fe872c8eff15542a588ab00a2227a3b3c48d169e130c1cc854484ff12344b785770d9e45a40078391048e09fa3a6cc6710891cc6239802104311c5e00e85448d870644159403f904200fc76446ad938639a2348ccaf00a20cd233bc2d5059e03ac6c445f1861e0b3c33a43358be20cd44694675995a437c87846599816213a311c31b113d17c619a8b788b87437c605459b805608622c3cd331d8e0b422baca5506363adc42045638f9e15244d4806d0ac644922b3c54f113d158e2b1883280f313fc36e82a1051a272456f871b09f215d42c383970722154c03c8b4f0a47148c7a9407984ee01b45b386ef0dd6050466685b91962003c36580790ace26dc7594599a19a15b442085638f2e158a2c3cadf1c222d9c37589908aeb13e499645639dee158a2b3cef710c643342b3856d961643c43804567905e21022b1cf6b1099155e1218e6e8aa713fc2468d231351148e01480f1147e3ee227cc72115bd137624684c31fc600fc00589a92236138a269c72515bd121e261848d1a8d0ea6092825486a70d4c1d4443b9aae166431a43fd9a4e089431a83f38b361aa21ecccb71b9d0ec6078837a86eb1b2c366837486f715d4028857a869b10ac2a0433588fa11ec471430991e636ac47442ef827a0b8e2488493001d0ae623e88f8856308dc1348e2700c63cc2149c4a1009909fe3668c1284f70bb41078d8f068d09e6384870b01e9012626f84e30ade15c4024800f005a1a345df42478b3a35242de8145027a06b420e8022840f4a3c7eb40d781ae035413a41058a9201444908207120e24544898abd108220fc423879d0e821e34028891522ba229c28587272006483c65c930b11ba22ec16c8ef711222dcc159905d05c6093c1268313006602440828ca5184d081e490854900a2175c488890f114a2af414a88410e7a24b438684e9040e1bf446d4201828a16e209cc68d159504d60a089a2824f0cb438a410383260aca053c68924d50146053804d00a102868558e4a80a3014442f407f81462d5a028c051092a049c050813500fe3d6c5c18139166e3c8408189c11fba09fa0b6c64f0d71040e0938f5b092a00a408180a7075e11341d884471dce149c2978f59213e3b9453e809b0cb61ae42df821902ea05b414341bb852222a209cc12700a2028409c807f81420144093807f1f9a1a1c100892080ff04d4050812700fe06ec345827b166d06ee028812700fe04d405081bb17061c54117c6870e5106ee24a81271b4a2b941fe81ba80ff04d40508051014e01fc345840113ea369c66e899d013a0294165800f174a255a03fc051092a08bc4e080a10052488403f422f814201441d78eae8377040c09380a7001e25cc77281af232e3ad471f4135824e014405081bb026a080424a8a810052040c1178a711eee4662117c12700a202840dd8495130a029c1d7844d0762149c5138a78840312547e6823d08a2148a09ac1bb014201440938139157604d209ccf5b20d62e0a09ac1bb01420144093898500521254081920f15ca08044e084df00da13a409a81391afa43b413b8a8312e614bc5c086a112c614dc37783e50b120c3c1708e3f165a062440e881b0ffa254442d884d0522269209ac051024e04d2100c49508aa11346d28b82837702840938985124104d605385090c4504ce590889a8143040c093802d014204cc09a83350525067627b8852826b01440938495020600b40508133052603bc27084e920b60802099c0a1024e040c0288495005a06ec099909d01de3c8c4e084e112c60ecc1e38c0f026904ce093810300a202840dd8495005a029c5c18715026604d42ce8cb11e1240ec2db8b8107160e5408a909f2552003c123853900f2386209ac127026a0282099c60111ed0286093810300a21254016822f17061c5434986a7026601f44e084e1033a09e41d683c716ae427c2df80a125b60a2a0cec051024e040c24a802d026601f44e084e1014e14241d68b570142003c7f08f84826701440938103005a08bc0ce813309f2080213cc69d147e16da117c49501de03ac40589c083771254740864903460bf471f895720922e34007419d80a212540818127014e4124099802d01462ddc0068b568267014408181270e622e0a028c0a7045e038c1178051014e246c093819d03761a2c2008da70e2209e4394827b05621b2424e8fbd1772186c15c86d3103a27b487d8e4d02650ae61468df28563100434580a71da625242978ee501362e9479e427983760144117906b1b4d06ee093810300a20ac40288279014e0674117891b0876029c28585f3037616742ab886084f3049c081805104f20ac60ce8fe505271c646ca871484f3029c0ce822f00a217cc285891b0876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x366475486e48bcf1bec42580670bcd0666026853f00ce066442547a395ae004a0ccc04d0a7e0664390885710ba013429f81990e421bac1df88530e36218c64086ef08fa1e8c3df885118422b543e584a50fca1f8c1bb87d9138616dc2df85110f221b2c2ce85a10282021c6c182d08f7f11f4264850115ae28d4146884d0f2208842ba8841107e2b443c087d90216143c288836101b600dc62f80748f471f244e589c30fca2b544288501146a47223c8ca55109916364658ac311f90efe026853f03321c6c3908067066a4074431884b10a6303442b8855055a1e44420883f108a1f343ea87d90fd228148d48b59099e347c42e877d0a4a0efc614858d069631323c8cddf0cd62172347c2d5059e03ac19f458d89d637e4420883f108a1f343ea87d90fd22d64502877d1a3e143c6fa8383a0ee160404782e988621efa0ccc853009a14fc03389830f4603e4347884d10aa013429f80671096013429f80671632407419a82ad0442215c3c888630dae14144c5885b033221642c687850e7e1e1c502856b05d1066679a864b0b120662174c58d0f0a34643ac873f0fae0e0c3c484a72352347c4a9808f049a0ba43b9498b8c761a0437a86b508e23e5a3c8c2211cd21e446fc8575108220fc618837d00de1f5461b40f990a61b5c27486d9051a095c4f284c90d1e21344288863063629544208845108e1f343c687970fd21d0465e8c710b0603e442582210f6628146cb8d9100e91e8e3d186d9054221323e5c85910a221743e588568f47214c4c1804d0a7e019c3d189e504e2212c42e885710a211f456a87e70fd21f344c58ac314fe21623d1c8531306013429f80671096215442e885713221e8c4314991844239a42e78c308f47013429f80671096088442e88550db20a344c8830f13321e8c42d499d8f2a1f4c86d8b069333164c7614991809a14fc42e87150e26115c1bd8fff0f471e8c98e49838a92013429f89830e221c540ff8331005a26144c8899390ae152c42a499193ca2faa4c6c47d10ad262e426885b044235fa4c1c86312fb0134640496d8a9e2baa4b2c5350099017e02f800e86470c8c706495d97b62536455887d162a22fa26bc29f1c46050c4a482351b86279c04084d7162d252611a829f1b86009c07781611a49250e24d89da927f06ac91449339a3a1b82495c59518f524a62dc85b7028a27ea0cec19d10bd24864318a5d10c123fe0eb814891f31b346f248f79206153c47848e381e62d1a04bc0970a59229619a86fb181a21645a88c3b17b5178e2f188da913f3cf438c488d93a22f6243ccdaf137636ca43bc427019a1512434c9ad0b5e2c5a417c5f50a1d20867bf9252903313cc2c147a58bb222623d1c59d0c821bcc2db842714c91a7634887590f121e9442c44b3a0d61c4c22b8714815f02bc212c0fd019d08ce21484be839b00ac19f41c989c2140434e4067905e1c8499680a100ce002441787210e3608dc17d810d0392004421284b3136e28340e68ce10c8216745258009021a05840058045009609a44d986d5067e16dc014823314f912ce05081c9105e0bec11b810d0022019c3908099008227cc1348a3d0daa1504211842707c629e2212c2fb046e043400881c90142019c004882f09321b3c52581cd0132011c02089f304d2366c51e86d50b66150421183e32015073611b82fb05aa44dc00e8021039a150451e43db853e09a20e4c067105e08dc17d849300c22b8413481450daa2d9c26040a180ce002c004804d091e21dc4b98e3923b62ec46444067905e1c84996882f046e0bec03382690daa0722033c067147a190417d8237021a028430d882f0e421c6c0cb82d5141a06241879087219a1c0441f87fd19de33cc69b41c985f608dc086801100ce28f441787211b3604f42da85b1001e1b3c1b683df14f102860338a3d105e0bec05089f30caa018c1588d9b0daa16d426340a18142019c51e882f0e4208dc17d81c907b612cc21280230cba018c0d58dc6884b10a421290d910323572259c82f147a1c84259865d0852436440c85ee8967252c32380631ced0f6e41787210f4608dc17d86d50a06099c1588013022636c432381af03ea06120e4c82f0142019c51e87210e3608dc17d8e2d05aa03ac0e48269056237ec21490d90a063b5a0e4c23705aa03ac14f8e1b0daa0cfc015921d033e1244246848f1c6637ec6f084c6833f12fc2608429123102860338a3d105e1c8432b8f0b1d4d019e41787210e3608dc17d86eb10ee37240338b670a7a3c2c29d81c9033e0044133826d07fa003c14f86d5096620842df86cf00520dbc23a83db16c1019e05081130392003c033883b0b3e391c2db4067801e019c0118dc7084e28aa417c2fb0dee21a441788778a660132434c2fb0dea1bdc215880d046e002441d8c8f004634bc0208f7a907700740658dc6905f0bec37a86f70856203411b8dc9039a2d9c01180a10196044c6e34821846e02a44db833f14191f2e3e58ad4903308dc17d82a31f4a43e413482b100c2018c3238d2f0152009c07581af1c5920466028be08f971f2c561480d846e0bec37a86f7137e27cc32b80c3215604f489b48058c4e1b823fcc52509491fce320859d19f51f860e9821a8fb70bec9a047cf92961be23e3cdb30aba31623e2c54917b11ef61108d408f2311f45668e68833308843638d190f22) (ReplayFast.packedGroup 6 0xbc42640f98ca23bdc03c808d0b4204dc65889a110b614342cc90cd0ada11e46e98840805f194458c83130bf23bdc03c808d009a00bc24c8179002640ec42d80f9024a26840c08589040637b412b884f268e0b6c960834681f3308477b82090f12213c18881930b2603e43ac44f9811a013461084f910b905e63288079011a013456b85010b3216743208cb10b6e05e492c83951e5e13922ccc08d00f214340268ad7051a140477b859910b601b4270854904ae3132328cb9305461e8a2fcc07910a50c4e03c81991f2a214c03c804d00ce212c42b808d062621742a78a250f7e21422eac54f172114364f283138e36218a104c84d109640cc42741938f161e9c16d83130f1e1cfc3c4879b0f1a217451083490566215c12b885b0412083407d819318ca153463a44f9909e21442338a9f10ad0f9e1f483e6899b1bd45b18a2687a3153c46a42b990e211f44364257931a214a0bac483118a1784438411791ca22c44438c1d10dd03e6444847d1109023639081171c123e8c04680f90df64ca207cc08d0e42045c7d183d10dae095c28080f91c1218ec0ba8c450d3a31144ae4257811a23c207cc08d0e421b5c28188f0811b1c8471783d1022e1bdc59c8fa31c1219440ba825708f202344de850c811b095c046803d0572320439081171c123e8c717808d007a05d407c875684af0f4439081171c1238bc046863b0dae05d412b850110c621344278c45264e29a212bc3d10e42045c7048e2f0c761b5c2748fa302ea095c62288591dee214c991885084af0f4439081171c1238bc046863b0dae13a47d18ef702ea2a1427c8c0d188a17542fc87811082218c383885a811b1c8436b84e90db20a3408b8fa31c1238bc77b83d10dee2ce416c86510c76186c0ba805104ae12cc55e84cd15823eb43318c450a1a11e42ea85f9062202322fcc881116222d445988ad0a9635aa2eac89d11320e8c3bf8ac88a1b13146f08e371685023677b87810cfe1e7c3ff82b50566216c42b81070bf2063404644cd8df6095c34880510e4212cc0ba8abd1582198c622884f268e3bdc36387850f0e1e643c087ff0fba2154426899104ea1334545411787a2194c3908b670a1a1aac08b82570e261c4456081f106f608640cc8e2f0965045e1e8865316ce258c0ba87210f4217540cc8e2f022e1d5a3d0c721022e0f443298b6712c6218c2ea8c8101f114361e8865316ce258c0ba87210db2045c2ea8199054214343ab80f91902218a3abc84b114a218a286c3d10c76194c4b18b6702ea17540cc81170e421b641508ef70c361bec12b883b0d222af45608663188a1b1c3ab87810f4220043ee8a8b0a92204438a830f10b6215c42785f90a1a338a545c84f10b617ec545885695831c4c0798710957b00b41bd868913291a76445869d1169257689e8efd0d3b088c34e48f182ea2d8241dcbb7130917560ba88590baa2122204c0f30e2501de03b800e822f1c8436b84e90db20a341e8865316ce258c0ba863b196e287c328829f00ce2adc41d86fb04ae12cc3488117081208e411d800f188a087c36387850f321cfc3c38d0710a640044c8837707420dd241dcc45107614045b042b98572238241dcc0d066a045c10f87810d8e21043cc895c822f42ac41d81171d191c1e192870690ff0a8c134481583020a9235fcd2111e11a9643f88a1102a219a1e8c7210de61bd406686d707a2008c0e886f10a06013451343d18e420334010853b084627ac0cc8ab7060905d6390864b07a21b6437986f5019a07440118427084616fc0ba89ea87a3192c39086bf0dae1bcc37a9317019a1bc401183d10d492aee4f687d90dca144416c808705a52ac60fa8160954715745f149c78472271a3a6c74d17c52a7e557854f0e9929c67608ebf169520464438c170aaa014444a47f38fe648d2272c81117c2137c27280291ed1299600685a12525017602e84d6947721048214a39893e15da515c30313e5289e3798c610de926fe2d0814687fb0ff437c480d847601741364247901a190470389bf135a03341234a2380ba003a50dc6570401284e24f8ae493f71c6c4f7c7150e263ffc4eec45706f5276e49a916893a3017404c934d1419271e11b823b20d206b24cbc9970dba16ec1ea8012931f167430b92590fd63e5c0cc8ce08fe7191c379898f084e1fca08fccb5136e047c70e49c18b6613124b5c50312d526ee2ce85b70b7249643f58dd908a2184a120c59d17fa292c63682450481073601481cc9367140449a84e0934708dc16a48ff854a060400983cf07aa0dd233fc2291a72302a0e4c6c90c26114430b4149839208dc01581a9136e0b3c19481ff04ee268c1368269134e2ff4367867f029223fc2d184ff004230240268404934f1b2424b8495134b184c30c841f080919fe015823717fa1b3c271814911fe168c33f8021080a30224d1c237136e01040cb848d179e2ff400741c9846e072413382691b620b3c16a80eb134600b20e4c237053e26946d881ab04da24d436785a3001e43b402082d1134e00b407981c911c5269e014833f0ade3b0436a84e0934b0b3c16a868f01d609dc016856f0d163b0436a84e109ca1b2422686189347010405f81970152123427f856525b23d524cccc1f14a92646267898b8a96215a4c1c3291b25254e014802b06791f8e62e8dbc8f971f9c3f287cd13da)) (q (ReplayFast.packedGroup 6 0x1164370845b0415128e58880e2893708dc2ce81ab027a2e34826868e81c7190431c861b0e4a2adc07186d887030a8c0a1899681c70a7c33a913101c61b848d688330f2e19ac25140e38c4a2b3c893409b94be410a01ec64500a2029404d80e309de00f2071c09b0b3a0e048e78639014a35244eb80e28703026c31c80a50c8a352430d866d0aee126c2748bc7099206747bf8063070115de028890d122a22ec453866b14be251a24dc69f092a014404d8639014a19142ce84ef161a15dc007849b0a921d0c386890d122a237451288cc8e870e2c874469f8cda026c31c80a51a92186c071869f1c460a3440f469f8b3a026c58680a500a2191431c800f0806126c69f8bd517a62fba277c59d091e13bc4b7869e81c7038c48691ab072e413a24dc49b23a519b6320863920f9026e31c89d700a2190431c80a50c8a186c2ce809b121e244448688b9111e00f4743810f091e13bc4168657138640948808a8119ee003a04dc09b009a217a04dc0510c8202943228d490c363dfc277866d091e340c02892e5091e340c57f93530cd6123c681809b107e27b47438ede8137123c37f89470a922a1c680809b048a2a04007469f8aee003a336c913122a3c1c45d457b8136003a277c48f08060e4441043f188f613bc3a18d6c814b0294336804c864f4ba400740a58c7202942a4861b0dd20c9c48686e1105a270c0288af112290c9e33686e900a218e41f880a50a92352430d859d0d3e0c9c52e8798864f0c9c2a480510c36445452f8702864f027416c893f00a2186c3c780f30f0e0c9c2bd802d092a281c08f478781e60b643cf89b7005a27d43c3479f8a320b1c3c3861903fe45aa3c7c2d90c361e3c169469f9a920fc405286e90cda027430d830f0d3e0b6416982d1047a248c3c7c787035245aa3c3c91b103d1a7e31c83f1014a152402886e90cda1e1c30d86e3105a20dc4e187e90f1e223c44a84f70d3e1bfa3c7c63907e202942a486e90cda1e1c30d878e8f33175c488478f85323a2a34fc69f0b011e1e028861b11b6221447082ed0dc63454416466d9a920274322866c8dd31904430466d891e3dfc2968403093b387c52540a587e2352404e80510c8a190430d91c5009a02948a2893f061e0b6406685290a56125420090c710c2246c24e891520ca1ba224eca5d203e091414a86e8814b352404e89431c3e19143208323014a003c65b80cb093a38ea1f8cd49013a190c712893f0cd902961918e0f080214bc06180a500460fc400743a98df216fc16c83a88eff13242a5877f20491e163658287023a370a05dc0bb10311dfe02888f28eaf339c4158de10c211cfe56789708e431bdc29e8c8e849b28c4126465780f2134a231cf2f08c518762478f7f097e1304804839312310fb602680650cae0144269933d0c3a1b8441689c307da409a363c31b19a9197611090f68caf019448080651d71107e18d8894848b1dfc44e406580ca0132050c2a3125d01960468051091e14cc03280a121b235cc28190e707ca091437c861b083e27cc32b8063199e152481090cd229620fc3fe8f1d10b5107e04680a121b2140c0098065167e14cc12286f9091e35cc873841f0cba075c36a81d3060b061c2f742458142436428180130a66123c0328d7321ce2cfc36a808d0dda046c2df824523b647a412e83f70d9e003c08e81830bdd0916299848f21ce33a439f8b631a9a49d208dc0c903aa099418240a180ca2cfc299808d00a2430c80482f5010e1b54281801301420e6408d8d45018237b418281d503a2061c122411b80a214cc80483910026021c861848f0df216bc4f985b50d9e026c137800f1bda046c0c18245a10e213c8668c868143019486182f50a0614cc804848f011a339c6768bdd0a4d0196032808d10b901960508533091e0234028872109fe1b1c6b98e3519d22f4c6a6857b1e4609140328def0e7e00741698ae5035d0916299800904891cfe0328def25591b1e2999009013a1b1c98e47218a66028424784bf249a0bd2383c05110c51b1e1cc89f31f3109162478051014a09144b98d4d17a615ec79186a08d3b0b544db81ae8d273e545b386571c150efe01783bf1f29011e11e832d024e1c4c22b8fff0d263dd40fc8d2d05ae0bfc02380a88cff023453c45f98d3229e227cc1fb02c913966c2884a869b314c4244159869a056224cc56f1e2d0ce61768a5710661e34571884c8627176442e41a7926a069c4d342598d1647420bcc641005e32c40bc831309fe123436e8a4b04b204540218e1f05ea26ea189c59d0c8216dc658903b20fe019c67c41798b3a19042db8cb107220e3c1b2903b00ce263a017c02f01f205ce24b800d00162b5c28083ad0542137c27180f1163d03e60468bea805f0c4c01784990df613e44f28ad702de03e419c81fb25fa090c2d0811914c21a3a07cc02f15ae05bc4f2831302e6168408c811b01f2259c2dc4173805e2b5c0b98313011a140427283af00f2013449a8167001e05e401381f51c9215e413b89b289f30c4c01780790b324bf427c45998b423fd227cc6fb062600bc03c804d126a059c007802b004e07d41d985792106392427c4499862600bc03c850d10c61c6c36c816f134216840b392fd1f010c4e046820990ba064e1508ad717d100be017808d05422b5c00981851faa07c46758f2b001d00be18980f9001e) (q (ReplayFast.packedGroup 6 0x27cc32a806321222704367425593aa095222ec54d08ba16023d2c7110e260cbc60347a39cea3a4c19c47a19ea64b541ce84c28ef3088418d877912891e7e06482d28f3317844374247848e1fca3c7c8c91736232a3c3ce2f14f11dfe54c88fa8ed733a42614745863e2e7a3a1c4271c6d1c2618f8a6e8dc71c7c8a984f389322d22157c71f13fd035627f829f09b902ee2a5881d103620944f68a4d0fd21b940e187d909e6120c26880bb10321aa428880d500721d141578fea8d5b1ab441646d189e62eca361c483099f3a2426743f384560fca310c85b0c42216234fc69f01d2082234fd11901d202a22b0c561063e1c0a33dc0ef010119b65e8800e8cb31f9441987030b060d04372464580d2154a23ac397243a11d451685bf004226fa26acb9110821f543fa84d50fa22862321c72d256a388c31ac59f001d189638f8e2e8b87154c26143d98e420f64703456389fe27246e285628887110c0f187508b830e1c3d8846885df0bbc5fb44cb9cba20143a284cb0cf61c022d5c55b01b2160a001c9cb000636622cccd49125115fe27e8f32864308a4399872f0eaa0c84361409380ee024c851451d8e361c4a277c2e30d9d011e02880468093014402444b58df64722258c5cf1e2512b604689fa852f427c5d4427b852e09ea249c2710b8510ee0768dea83e700342cc41e589d60792068c1f301a10ef603d8ea4867324d487743079c1e4232106c2390875028611c80a0813f24d48184061847a260a007c061001d026604c800e8127024c007407b813e003a034c07b001d013e027800e808b011400740418082003a025c04b001d002e0058068815b002c05640a9801602a2041c00b0105002600480ac841300240544081801202020d8c85d1092314c427417f826e05fa09cc5d70a39048e015802706f604e2039c59d0c3618e4320803d00ba126c05785f30246214c4c9882910c221740d88335203a09c441b87e90b02118441987cd094a20dc3f48525094e20b43d687d510ae215449985111b56332c3be83ef01b601cc3b587c08247126c320863910c2082401e80af0936017431c861b0b3a048c0d8c84b1b8a05a442e86e1106620d441c87cd10121d0412b884d067208840d881251dda01542dd813106ee2a6c10684a50afe1702091c853015f126c02e803d0c8618e42ce8577015e048c27f84dd146a0e442a986571d3a355402441238c72190401e885d093615dc30d886110aa214442b854b1aa502be24d857700ba00f43228d490c8218e430d859d0926124400781370b7612b425a84b1146a1b7414684ef10ba2bfc425885d00261b340918307224602bc37180271066086c3cb8181029e1e9442793470cb1048e1de81ab0d162dd4091830f029e251441987971bee2132277c49b0b3a124c248800f026e16ec2568a35091a017401e86410c72186c43088630b56221c44e88e9063613ba2d5c5ab0aba215a2d5d1c9107e27b44a2884a8aef3e9c4b545718dfe2f8c83c44ef928a20b44e1866b0e01135e74f89168947039406743bd80120034894802d13120ef224dc63925ad0ef604a914487730a94505438192f6020a11dca9110a1026e5e187970faa2a44683405d813608d42ce8381013608e411d800f046e08d4366803d1a92190431c861b00ba018c1c884c30a0613fc42e8bc310c20db40ba849b1d1d0176320803d013608e411d800f046e08d402e86430c72186c00883b9094629e41c58ca687730924429885d07720db61b6889c87730ee442483bd112e08c445443bd909e21845e1820f0b550ee6122898b06db23b48f588b08137017401e8d490c86190431c861b0b3a19bc3678479013600441dc8e2509ae0ef42b8893501c613bc80e853f0e222744007836706da351c1ee86d508b609a402986350c4a15da31ac8ed11a62a3437046258efe152c31a4577a03a16043f385770f9a129c46d45778fce1f3425393348ae3167409e880717fe41340b244ef8c8638945d3859d0d9e00f46a48641126a038c1bd853f08a611244e88bc507b9135e346868b0c0600b419882ce89371e5c3ea91731a0e13c41d18990887704f409143b987720ef62ce866f0c7229e21dcc59d0cde004404d805d0d9e11e401e8d490c86190431c861b09460ee483583bd09d214042818a3910a613bc2da8e7b07b90ef6008861b1c6610ec1f18e9d06ee126c42984a900a609b416c83bd0dc620e43a0884f109a2174409884889371f243e6895110661b8431243b98c72190c02e809b0772128c2ce866f00221b3c01e8d490c82186c24d85710daa301426b45718dae26f438984e90a02214c29f89dd147203b407384ef04be098c06744ef8b760ddc1c59001001e1f34406883305b21b8c1de44d78daa1c247198571034d126e2ce866f0022026c02e86cf0e2a3f4c38c86d50d1a180c719843b02ca048c49a43b98b3a19bc008809b00ba1b3c32186391c421b7471185b5126a038c28284a307ba0db41dc8be50935128e23a8449093741ac7e940e392de1b4204dc59d0d9e19bc321829f1c42388c6e1804b09ad01766a486430b3a038c11b8e2501360a7c552805d04d1082e2ae831b1139026e2ce80e30c86389424d89db007a352432086390c36128c105830f10c2026c431420b90c230342b982370c3628341678099012a06a43038603001e00b45e7836d203a) (ReplayFast.packedGroup 6 0x2a0432249698a762d9c3778968931f14f44c749fb996625ec4c7c9f3131d1f062b78f1e82a305443e0471780421c5a2ccc59d0b3127d61968b5b1451277e00784c093b70a944f449b1a196488a48ac37b005a429c38a41b1909e0c540d8480b8f7624f22cdc9eb0de2166c23940a5873202923f6c5e111851f067348acf1ab51ade1cb842b08462d946634653928a2e4a326c11b0b7913660788a8287ef2c5c620828b053a0582183d245060d06ee11e86b7005904160a1829d0fd9029632685be80ff123c01380a300fe003426c80a5046e1a84079852f06e61b3a052c4d900fe0034051848f014a1b7c299806519da2a1c18383f71fe204144ed8f970ca61be2052c4d900fe003405281bb0a923fc43e0883f13da025c43041bb804e028c26c81bb0c12014443180a500fe123c543852f0a6a0dcc592808310c2025c41680ff01ea0c3c50147c180a245944314609891e45ac4058fb883771364052807f0146009c247860922d614bc4058373164a009c8b5805113be273403684e90f822cb440e881b13da254404b889309ae06ea3e0c8a7122622448ae8b1c89b301fc24784d90806168c6768f7f034643240ec8d588c1301fc00680a3004e182411e86b786561a82304c051014a3b4430486b7205618aa35bc09710661cf45e386d28c57224c26b88ed122e1c0c4e28a6a8c13245431789130c5645748c68a5c812f1884370407f8146025c54385331c3e471402887c10e4601fc0d1868f03a232dc247852f014a1b3c30486b726591f060518097150e14cc8e280511c3e34cc03f81a30d1e0bdc16c832b01de0c3c247886306762ff4851805310c21b9441689c30e06091452c86be812f01fc70f848f01e603c48cd809719d901fe2478e1f005201fc07980a305ae0ef409086ce814b123c3e080a511e9025e05182d11a660fec8a28097004502964d880a512ae36a40d18f7e93630e442cf800d0f82028c01386a1046e26c48e289db801a009c2478f7f035e33b42628d5907ee3e5c76348f595ca12741de47c1814603cc8e2848f11ea1f0405180f3238a03bc247909b0722029470f8ccd214523d605180f3150e471424784bd0f8300a44d88c0f0b3e01fa3dfc59f0b4222ea317c8eb203e152c02888f48c5b123c3df44398fd2225a1adc7d913da2c0c37086e50a22143c317862d016e0d6c21c801b0f810cde175833692031b7c2c588f28f331e6446148f391fa023448046bf91da25e4443455da67a157435f88f293ab3b6443949d18d8e3be24e0c8450fd22b4c42e49bf8cb624a20f5c55d1bbe171c5278667100a1f4c1be81ea8cf738a420e82f485070a1c33d8282937b1c4c16b80ed13b926ee30c844f134926ce34f84e2935b11f427b89d2934f1c4c3889041180d16ee2dd85bf0d9616842cf865b144609b24d0c59f162d264e27e8a089323050c4d685be931f331c0a08b668cfb08ac33e403f853e1b3401f8dc2931b1f6468f498b8356068c03d809507f2008a347c0270052204c34747c18f820fba4c1c7751716184a4bdc4fd072e3e9c55449758d9224d44b9c1110b7125be09d84c507320e446a2900692cf3e9c66249638c6a13124afc14304ce1b2c5368d7692bb18d42dd49478132008a4a2c29d0c85250e11b8aa51a4a04440b0802b03ea204a499c389097d14866588521143619042db92591112106c83f8b6723d1148629091d884031674100492f8806387a491c5e911a124662f489029223162c47248f78b3a1a0430948f1824a3a8a46ac3a309a90d5e1ab8caa919b3dfc8cd8d3304ee26a2462c3891cea130a45dd24505a904d67bf8535026922e670f82d4860f383c1838c890a591186230854d0b0122d62a88fec84971304261824b07391c864598f930e4122ce92786f2812f383c06680c9012e100c85142f5801a1694410420783aa032401141378b3a16e41038137091e0144367811500860bd4579413789fe16742dc9259040e213c1fd8051116604dc431810f1096051409e88b4826f04dc0a088b5804615ec8e248b38b3a16e492c840100a22f4c6e68e449163383c922852d24861efa105c6ff04161c0235fc5cf0d7d188e47b85cf0a9e23ca1cac0730b3a16e41ca85b68417082c31148ad975e234a452cdcd005637621cac7eb072a0e2c410489796b213ac1bb85812676199a1a5c8450fd221043ea87cd16b213ac6fa877d140a0d2c61848898b3a32c4320874fa4b216dc6ec8395071600ac6e68820890f08f424383e319d211bc2c380610e9d220670f86ce90e30e4424e47a1891a13fc7dc84e301e21e8240fcb25047a2f3c17181ab1042072440f483b81d60822414c23701c606ac4af893e9043184c30b84510809207e4dc8813a18e0b3a406c021085627aa404c7251379201e00883da900b199c89587d28fff230c47688d3165623923a1c48d09fe2d3c3a184c28fe72174332885a8fa308f469f848f164a33d4191924500c214b46a6802d211e2c6a3dfc7bf136e14a4296844f00591efe051897488eb33a42c340bd84d602f413743db872e140c1f183df088e11d2180c23507b502f636580bd1aed04ee5b38301027518d62d08634827714f45b389f3028a04ec13686cb1aee1ec61c885bc82772d9c0a2853d13e612f409d43fd8d2608dc3d88b670a661bac0a283fd04da04ee2de813b0c691ec611b82ef147a)))) (q (q (ReplayFast.packedGroup 6 0x225c4414341852621741a089e71de50d06001805110ae04ac569847d05261b9441688370fd220cc3ea87cd10ba0de46a78759109e087c196834106950de648884eb0cce2afc2c5835e86970a14036834b09d629ea1a5c6e510661f546d58a7a86830a847534293965e000a0c9c4a500e615f2095c12b10ba064c88841eb824a2552095c00300a2215c312871f165e0abc4f286d909d20a3402c884f1092214423e912510661f34252837f06f2212c6688a05235204aa02cc71f14dd000e0f586990036218c149885706960a7c2588a330492153c00187030dfe3b542b086630be21f942c18a9306821d54372876100b117c62a7847d13da1f6492586e1012e143c2c48e5289630a7c23e89e709d212c441f8e510b12492a258c2490a9e343442787031daa158418784b105b21b9441b80590fd21d745498750896308f4086894280b311f4419882d106e1f343d687e9094e144465e803300b112a611e87030dfe0c3c3318eff17fe18e4360859d1496184c49b804f0352012c67e434b9096006c431829310ae153c686884f047a0d2a24dc83f13da10e652b884a88270bb4425434b8a9e11f436f8a5705da20cc4168aed0f9a270c3d687031daa158428785111ade0c3c21e808713721d4449e8d330f5e1dbc3dd8023050602c472784a9011e13d41aa8411044e0e1c68983ee83d71b7c00d8b1925ad052642287e915aa230c1a5888281bb295c77c401b8942006c58a40b786ee3a8200dc86301ba20fc4f686e10a9e11f43ec850f08261b940e18511016e21143f481eb0b5205241aa801b0f6a0e1c27a83c31d35052606e88410f9a11f40a484a11842129206ec8630a9e11f40f5814901ba10e4252837709361b048b2449b90c6452c2ce80730b6d10e62508c20850700cc05a808e81bb218c2a7847d0f921f343d688330dc21b940e18511016e143c20987030dfe3b5406e843d12b507ae0a484a1162a07ac431854f22b60a0c27a8ac313961f3432c42839cd222620f5c29310ae218c41f89ed012e17cc37286e1038621143f487d908fa153c2878511082602dc0f588c715aa37f20f5c8410f9a2b0c428414990c6128402688570a9e343414181eb25ae1a6443184a1009a215c2a7847d0776213c0a48833105a20dc4e187ad0fd21bfc3818ed522b6143c288843d01ba162c49e87810ede00ec0478017016610d42c241498942013442b88630dca0b641418097029207ac96b86990a9e407458d800310961c0c72c8237061e17c416881a3032e371a141c14903d64b5c34c88630942013442b854f203a2c7c425828300062f6c37f870322ca08dc331830f0d82126c2ce820116ea2fec0d482188007000c41f42838942218c02688570a9e1b74141843910a90a0e5ed870322ca396411b830f0d8210dc525838b04be013c1684149909a052456b81eb054a4b5c34c828d10c6128402688570a9e0a0c686884e850716a42a7847d046e12c441f89ed0fb21b84372850f0a22070c20980b7109237f43a4828307d619f2258d1651cb224d4525414990b207ac43184a1009a215c2a7847d0b1612c44268a69109e39a4736883f0c4227b456381488963218c250804d10ae1ab442541eb8942013442b81eb0d5a218a0f5c4a1009a212c43188571642272415184e90a0211f40f58e69107e44fc92541eb9142227425881ea9643218c2508b1f009a215c4268e69107e27b437282d910960a8c4af4b1f90c6128402688570d5b295c356884c9637218c54dca57109a20b454d885496331c94717439580a20e5258ac04d10ad29be53781269627153c5228bd884af3084428885310b2095c9924b0f818a03fa21cc84108722112586c5611daa24f2584cba50346491430a8061080200b221ac435171d2c1e0e689a49437140c50d4a918a062a42580c4050c29244e0888160921b0cb45ff46659226241c48685930cca1fea57fc18d0e312bee01383310d41125e2cf849722d12bde2cf8b0e847308e472b4ad98d962b62579c0c10d3d25562ce80730b71015e02a805712a92b86026848f24b92b7679390ec95b3167c92291f695a72b2c42a4137959621ba01ec03d026d2b2e2aa854b10c62b060288856925f1c5438883310d0e2452316c48f0a661f3c04e8d3d125e18b2536cf2f0766115430845578a762d9c2998f971f1a155a0e7c6c90981061623883e28307060c0e78184852f068c6e3409f8a0608f45e7848d052e33d41d7809f00d215e4013832b14d910e63e687d50871148e2918e10953f123427f8e111552151254dc9c314b12a6638d8ab683e707cc0098a8a9523282c7dd8a24951b1fac7814a8b82860a8c0c1818703de375c552875a950b00bc541c08d25ad29be19690b71f8e03c4536c0ed19f90f9e31c8611088a1ad20c8c3751c3d0636015802706f5022e24f8bd0811302240458191031a0f9a295c5490a563032535c23b14c313c44284523969e148c2a94283909a054442b423f847e0a0a220c44113f1293e22a83b694730b8c27f80d5146a28c42cf8391162e1372518d09f00d2370a513c00f12923c9a512c39707be0f8c2238e411a8e3cca35ec71f132a1af42248fda944708dc0d584ee9017202c1f74a2197ae0cf250dc3971a06351c7d3801093ff35642bc480780f2023440340d593fe0e4406a4a07895a1c6c04689151d762b024ffc48d01aa) (ReplayFast.packedGroup 6 0x5cc0f5854915a6273427084dd0a460d8c036842716460e742b3813509a507ae577879110c505ce51a886315361b7c51a886305da09242b181f310c61b7c51a856302e6387c0f5830f039a0cec0fd861d16da152452e861b0c4208060a08cc683f700b42bc84e11ea609dc26084c310ee26da0f9c1731c3e1b5c3928a350aee2ff40f592fd039a0cec0168f87042a06a40f98f7d1a86060435c83cd07a60ce426141f3917626dc4ff911909c107ae24684750982130c466818f884e1514061897682e3218c12482ad197e363451a883f17b5059611e807f091e2ff47c387d1179e25945848f7e826b0e44247801310c6158c29185531c3e127409a8f7f04ee23342d982170c1207ec0c0404987320e441cb848d00a202bc2ce86cf14da01220b1c1ab171a26e417a412b9262127208bc31b11350436018827481e7260c30887e1030d03760b1816509f207f45ff400381e6217400180dd021a173c42c86512221000e42a810d01e6045c42e884f02e204ac06e82a3094240740f5800300a2215c08680f315a621742d4895f02860b644cb8589031d05c60f5800300a2043406e80f315a6045c42e884f049204ac0b880730b3a1d3c4aa41eb8dbe000c0288857021a03740798ad3022e217442782490942316c0f581f304620db20f5c47d09421b7c11887fe825721341148ef110b1045e079811714f2128408b8c5b01e60374001823715a6014442b82a303e61f2c42e8ad51dd5045e07980dd000608dc569810d00a2215c23e84a103d6080480e812b094e1294029837705262e4c14b87d313da045a14bc4a1203a11f442e83010fca0d6c6dd931e8527004470d8f5c840303cc99641eb83d603cc06e8003046e2b4c028885708fa12842f9808b040240741a08293094e014c1348dc704da386c01081a303ae118c30a429381e61f3441988591f422172100c4a10006014406e808b0be607ac36f823715a614fc42b80730b3a292c59d8341040218440118af71d2e011404c8029084907ae06e8003046e2b4c0288857094207ac2f9808b0d1a1a2c0168331052601cc2ce8a4b068216dc506836700f50a4e00181eb0d1a1a2c01683310942014406e808b0be608dc0868ad310ae0d045d382cf05260a5a1a0c4a1203a0ab423e82d91c4a1b942068833105a20dc3e687d50f5a1fa425384a50a1e144442a8cbd19960d541c14293961e065c07a808321d907ae07980dd000608dc028885708fa128480e812b094e014c0f582a304d6050c99641eb8006014442b847d0942407406e812b094e014c252837701e62b4c00881eb0e1644b41498a1316d22aec3e987e50603128480e858110aa116c5598666852703cc75341eb9ffe27bc48a899f08960f72095c0f30f9a20cc08bc85d1606216a079c0dd00061c7c21f811713ca00440f58237125e2d7c0958ba701e6389417b8713137a11c44f58681035e10a40068be507b907ae06e80030e3e045c4f28ad3087e0924086884f02e2296c34081938e3e12cc2048abc82e305c441989f682e32f0c3cb92b708be341a095c71f16be24bc55e89dd08de3f6a08bc0dd000610fc8e640dd90960374086884d1af20884001805110ae11f43c687811d46164c092895510b50376001805110ae043408b84c9025605c406e858b0cba000c028885708fa34d477640dd88fa228470b80dd051e25e4419882d107201543cb87810f5a1d042ca85970e5e1ccc3b28771032614440f580d706323f7a0f5c07515420a0a0c9c7650a9a154449e807503d105c60958117021a000c028885708fa064c0f58170849b2d7c27941eb8dc62d420c9c71f00a2215c2c48c4514b61a042a48c070f4a269c38981f72246186c30c86e707ca34720b8c00300a2215c23e81708257045c086800300a2215c23e888b0b9e223c38f86e313ca3bdc44184f52649045e086800300a2215c23e884d1096088408b928310b1045e425810d109a088442a84a1203a2b4c001805110ae16a46e286c314ae0bb41d1824d03d60d02086c003022e1c7c9968293022e1b5409584a1032608d497583010dca0b64134810d1b86252456e43018b520a4c08b80030e3e04ac2508505077613a4569805110ae11f4419882d0f9a1eb425384a50a1e144442e8301006610441aa8c23031d064e2d48293022e1b54001812b094214141dd84e915a6014442b847d069620cc1a087cd03250d2e372912505b208f41968afd1451045e001812b09420a4c28283bb09d22b4c02888570db20a7c15081170b520e541a08a57224a0164856434188fa20cc41687cd0f5a129c252885b0a1e1444019841106aa164c0038781044a212a08bc2a1053e000c0958ad300a2215c23e8ea700b2213c08b8b3d1a9e212a0c7c47d0dca2b9c419882d106e1f343d687e9094e1294287851108c2149456a803306aa034c1c380070f5e1db43dc875105060fbc334818f0ff50a4e149812b05b2000c569805110ae11f418087c90f5a14440438a2913ce448a180c2d905da21542758ab500a60c0442542938526000c0958ad300a2215c23e86e5106620b441b87cd0faa1eb43f4851110ba2b541a0835f0eb200ec1bc89e706950de62d48ad3044a21542758b590efa1494003435f868216a414980030256014442b86e5106e1fa4569885d15aa20cc3ea87cd13ce0d2c42a84eb0cce0d7c55f434b910e)) (q (ReplayFast.packedGroup 6 0x8f45e78001073a282c7db85031f76063c19583291f0e00b423783e10d723cbc0708218813f052411e8bcf0dbe027c3228a9e83cf00040a4823d179e1b7c30d863d174a1b8441689c303ce027c6f08a9e83cf052411e8bcf10c62b4c72c870309de0264187860505ad005e0008149053e282c0f380170c7a389415841e7829208f45e786c90b4a19b496c874310fe15cc1da8e2503ce01dc6c08f8707ea07b6236845883cf08f44fc82bf2145005e0a4823d0d9e288c0e490c703ce27e2000c6df029208f400080af0b3a207c277820d027a10da000c6df0292000440487250f0d000643188570a9e05240008945002d00060a481ed09fe279c24d89e710c6215c2a78149000212a20f6c86310ae153c0a4823d09e60a7c4f38e2309d20b8c6e1806d144e36fc13482f91c4a196c1cc84c5084613e437f87030cc60c3c35c844103da1a8227cc84109eb1f546d5885489e7218c42b854f002f212c577801689cb20cc3ea8db310a9134e42b87c70bd908360a4823d015e288c277835b041905261e7808d02924b5a259c08d1d4d0f5e2d1860501320b520a4c04d05422aac1e7808d00ce0664258814907ae00bc56b801308d61f3c37c801d0fc239aa235c2fd1bae39aa1ebc3cf0dbe066402684b1029208f426984b307ae292c50986e90b3a2e1c02543d7879e134c2598dbf00da066402684b1029228d42748067011a2aac1508857047a13941878e7d17460b4410d8e6b1f2e25841ea83d708d61f7c01683f900ed13964318879267912ce1e784d3033212c40268c0d029228d4274885710a611f44318067011a2aac150823d050a0c3c19590431b0203f4420883f0f9a1f64259846b12962584253851100a6021c067446b8df20bf47cb8dd71cd611ac1fa83d50fbd12ce36f84b289a7141451a44b38dd2167484985b689631c6c4598046892f157c58643cf90c20c0600188528293218c04680670a8612442d48a35005e284c6068573066a452c42988450fd220fc3ec88410faa1f342748aab10ae2174288850f094a16040a4808707ca0ddc22d81bb06020f3c22c4491811a4cb223fc00d092213bc1b4845f9cea13121b9c065008e3034046886308be452c41f87fd0fb215cc2a187f3047a019c377853d0a760ea417184ef0b4e0dbc1b9847f136e06ec22c84770a06231223fc857010e02a4288868f0906062447488e71336239222fc08d08bd011e046871b008d118e1d090231f7223a222fc6d90dae0a8428185ee88a318d4212444b96ce0d2a097c299025d10f610b81da85d70bac12740d3960a034c16c8b88886b08d41438e791b851096262896f073216d48f443458c72167451686111e221ad20abc5a51cfd00160ab8107000a2a5a15bcb3b1f2d0436014929a806b00d408641b7862a38041a2876f0e8e06dc15b44118c6a16cc8a144098d9204ec1cc896287bf125c88c43dd8b3e1ec21e6c7210dd60f321e9c6f9079b29040d18b6684ef1a0438e82770e250f061138732875314f42ab410981820822048c0ed15f5015618882db0442207440d878b0f3a25446468aa113b2093c08482b500aa036c04886a90ee211fc399434b85c624cc1a542ab801e0aaa1cac2e312660d021c3ca01032e366a0f3c23d1026077e57982d682d7478c41040df8352068c4c5802d07ea3cb44a340d38e3a192c5568e09084e3e5a05ac319127900ce16d82230f521e9c3c6879d049e0acc67181e701be00cc05a875281730b6c1118299108220fc423878d0f3a1d0454a824f0566338c1a48d97068e05ac05c81df01a600cc50a4241865a08f434389dd076203b41204243848648e21bfc85310c2000c0ce837e8707237c4ac88dc86ff3714891893b10bd0de641689c30e06218a1afcce9040e0b521adc6170c262f5c228883c869f4634332434b85c612fc260839300be008a1a0c2e313bd0ce603f8da91c3e491416b8d4d23e10a4e39085330526387c45840bb903a1f644f686e1105e02ea18fc4b3140d098e4f4848d09fe1374261826312b90a5e0088a0b0a060e5c51283df054a12341d687371ff50a4e299862d0dda36a2148cd7b00a6282213bc331065e00b4343863b130a113c30a82bd0de909067f88e5b051505560aa831704e508c641387411036254418c80d7069107ae14a8221103a1e2c12788270e82206c4a88d9705221d240188c9883d31a346034147828e331a0f0c54b103106ce11081e882e7168436587eb028e1efc38b4171898a014c1d4412d904a1fa440d89c30b5502c627e9012802f1bfc339885a8003218c52b88330f1a1b7c52a8249026a32fc427817309ca0bb442b80010e060c3c272818f043e08f412086a48003218c52b88390e8220dc3f488330fe21bfc3318703063e3b54176800322962bc451b87510f06000400a8017016203ec0f08ae70b0a0d3c22d84350782080c7ec8c430c42311409685ac80032c343af8a5710661e341768171000208940d9417194ae20b43d68703063e3b541768b0d0eaa1dbc63f8511050605c20c7c4750982063c26141738492139443186df05da11e4366848f05c6215c65f884f15de1c0c37f8561061e295c41687ad0a1e35bc288843d010e2c348b7876f061a0a0c05881719af6089c047413590c6000c51a81350d921b3442984ef18a205c44278aef1cb2459209ac8630dbe09240018a3510a6) (q (ReplayFast.packedGroup 6 0x5c52581652659005e00b8097008d005e04b8059053e00040328861047a052424786cf00a2218c06a80b3061e005c50187ab1bd902ce2cf85a1248a1a840c68ad8802f0004028806510c2052411e848f0d9e005c04b8059053e03542cf85a1248a218c03f830f065209f4501802d214620b46a684bd00be196c37285bf05b205ca04bc0591f760a7c0008065047a052424786cf0a06187400e88c5012e1684504924508ea28941948608812f060c000806510c2014402c8149053e140c30e801d01663a4c11e848f0d9e073c04b88351002048408e81010c4206d400b858910c601fc15682d723360a2c1678dbf05b2074478f91b7005a198c0ee8aed0ab6156449e877b032a17ec3bf418380020194430805100b20524281848f012e20b44e18fbb10c60c3c863827d180a1384091cad30e0502ce02c829f0292140c000848f0c3a00744628c3c80b305245058149000208f424786cf002e011c2d0859f0f0a1b7487686d900b212dc1834059800208f40a4848f0d9e16842cf9245002e019402884c50a6214d47bf82e10e4a196c2df919102e5011e5b0801780020194430805110c6052411e8fb70542005c18786dd13d21b6400984e915a61c94501882d008e3dfc42a8f0b042e45fc0c38a8f028202cc4634047802e0c3c0a48fb7054200044f486dd00a2218c11e807f1b02004c0238a030fde123c3678ab9023a01944308ad309d210bc2c4850b0942353404e9245057e167c23f86212226049402c85d311ca02ce46a88fa80b34b4446388c910860e142d64047850236fc0c191c6802f2aac1508001047a052424786cf00fe39f414286a1248a0dbc8318dbe800308f4000832d00b20a845558705050a005c350869f003a0304338401790ae011c4308001065a08f402c82a1050a01b40a4870505c62f3c00b911921da28a416c812301661302091c2d910ae03342a28427098602ce27486e509ea20ca023c001008e052202cc00102920164023c71b0e42011a02cc05901660004196823d0e2e048c06681ed1a4a27e434f8ab105ad048e196823d1a5a28a4061869f15620a2a02cc0b3000201641968149047a0ea438b812303b607b4514843b018608220f6c0cd0619076e000832d047a349405789f882472e342d281ab135502ce000832d047a12c40598123121a2e348a281ab04b2030480689f902c718cc0b141238292000411e80b309620cb417184ef14964b6423a818f169e131428181231c6e05844dc89f4816700041968149047a02cc27781db03da01a41b48e1083db36fc16b8d330d422da457f41db8002052411e84ef05c612c419689f9050a11d40c78b4f098a1b541b481270e260ef44ee40b380020164196823d01660a2c69d8b9519fa030421d8208816700042588059065a052411e80af1a4a11d40598b4f010102ce7ff80f11f9902be08c81df172901de2a784831bbe21143eb850f0a221fa43e385830b0202cc612840f186900060f680af00022184046885710c6052411e81db09fe3034106872100ee1bbc5b381a317460b541878087208620fc3ec85110297120c42a407782920004430823d015e07b40ed84ff041a2f3c0a584ef05c601dc3e786f900be16bc26240778292076c27f800110c202bc0f6814b047a08345e783b50e421b54009857309d20b8c4318f970432370c0368dbf00ee43b42698061005a131433183f50842116210cc067011a2aac235420d829208f42778067011a169c1b9847f05fe4ab20edca350002218405781ed0cfe052e0a4823d09de0b8c033808d1f6e140c0a5844b003a076c46285a683b70bf432481a303b626c410e41ed800221840a4806703da201c54841ed80022184046823d029202bc1718a4b0fe613bc2c48863147230342b981ed22960a84555884100261fd47ea814f0b9a2fa423141ed80020862057c00110c2052411e83a9015e07b44c3848d1436083410cc67f10c107b60578149000221840f68079041b0a8411f41ed8002079a057c00102b602bc0f3c861011a3b6c8e588f2815f00040a4823d10c20474367848d0ae6046408883a9001a02347ca80af14363e6c2a183b50dda1954409847708161162057c149047a02bc2ce84ef03560d6a00bc48d047a2f3c5fe806880030004996800110c6215c00b854f10c6188439d883f0dfe310c42d8863151e20b44e18b9081c30a7c505409f89e2215200bc0010dbe052411e8bcf002e079c40f85a5013e26e40f6839319ce10843228573076a038416782d1035244647df40e186560ca407041ed813e052400b86df03ce207c364823d179e08340f684bf031e1374211841d06560ca42b983b501c107b636f8017041a027c4dc814903ce207c2d286c9047a2f3c00084ff0ae60ed40098219098a33a423a806105aa0cac016860f0c1607b210cc14909fe008411e8bcf0846107425c821921460ac415086d513d50ac611e8dc3050a38bc73582cb0d5e185210ccdbf00ee0184070cf8708b200b204fc149002e1b7c0f3881f0b4a1b2411e8bcf10c6215c04f8ad301c208345cb84e90432004c15884c50a8a030c06690a305a201b418784f90e050ac60a4823d179e017c87680231b86068c10b835f030d08660a48b97047a2f3c15086d50de2166c0e8871703460b5402084c4841b052450585031f76121a070c149002e1b7c0f3881f0d92) (ReplayFast.packedGroup 6 0xd8c00984bf248e1b540be81e68243011c303861b010a387c11b86cb002e2ffc08e82e300022134430812110562fb438c886300e615744e8412190c2014c30d86cb10ae21345f880cb0292048435f414986ea12ec36b871f0d6215cc22c412187420d8c22984bf0e3213a44318e5f173902ce25f8b97085610743084085802e2ffc02381a305c62f3c2778a4b02420b440598085068212fc1a58e371372005c5ff84ef000202cc5e78047034602141a58523076a0b8c26090ed00be292c25f8e3708420484307811d035214742b980ff08b203d40164085802e2ffc059812105a2011c00084ef248e183c2c482e31496047442b81a9109a13fc2818013010a0234033851d0e42375c3ba88630a561b540be84b51a162104110814b0f01021600b8bff179e048417180850292428a042c4ff15a6005c5ff8047023a215c00084e900da0214078871910c6000442684f914a902ce00b812105a20b645ff82e3179e011c08e8857034603345b3802310c2109c05981652146025c261806d076213a438c886309ca1b920b2c047002e2ffc0d18b6702420b8c5e781488167005c5ff804703462d9c09082d1019a008c1718bcf000200a405981498cda161a059c2e30166428a090c0470002005c5ff84ef248e183c2c482e314962f3c08e88570352068c426809900820b1403d80231b8e00b404b87750292109c2118ad3098613a428181208293005c5ff84ef00020b8c5e78041008e068c04c8023012e292c1628dc70eea06a403d802d248e183c2c4811d10ae21340e784c509d2140c2108ad30243004c1da84590ae61c4c38f86d5043621740be93131096120c3de823a823b06a40d1807f1f863dfc016844f1a9a48641668d3e808f005c5ff804700ee1b2c6848e1e80ef2f3c92282d6808f005c5ff804700ee03be5e7804105ad01de0238017046e387c73a8ce90f3d011e03b80470856107430a4047802e01dc6f1804680ef005c5ff82e30982131428188711e49011e00b8bff05c6008c02388811ec218fc41585450989011e00b802317fe0b8c365859d1746151407740178002005c16482cb01d62f3c02382e3248a01042778099149601640778077023e252c29d81cd160101de00b82cb008e0b8c1648bcf008213bc525800101d601640778099248a01dc2a283f51ee61852077c1cf098a140c79240778002005c16582c9179e011c171924500820264075805900ee21842778a4b057e21344c4886301de185430d8f730046075c1368ef90c461b1a03bcba50c2a01dc077c4051bb210742624077839a113c4ca4047802e0b2c5fe848f05922f3c2d2883b003e2084075800100b226944dd81cd14b6047c08e4017802e011c03b8bfd0b4a06ac49f80ef05ea055c82081c9131226e4046869481df01dc49f89610c360b645fe848d035616940068047002e0c3c31980ef13121a2c4dd8a5b023b01cc32f40ef90c22b4c52e886281ab06ac65b867a80ef011c00082e301aa2f3c2d182c700ee13fc19d80590c320d941b58aa90f46130a03bc0d5179e0b1c15d85a3008e005c42b830f000203bc0468721023e303442e81cd269601dc37590411c8901de08f886300021c0c41f87d910821e345e7821f0b460ab43e78ce1003a033c0298dc510b2212c12782510382047430c866300ee13a422585e480ef01dc42a411d87ca052c28740ef81aa2f3c16385a3002e000443080ef0c32185c33180590c360cc44318a5f041503be06a8bcf058e168c1718047002e215c18783f906ca0ffc4c48b9710c6218415684e915a60de4370861b0c26212c331885505e601da06ac2e3008e005c18780011c3e127444080d50c1e0b540778149023a26e4202844f14b604820a4c2d905c60004426808d0e42047c7cb86ef10c6106c82184c51b8a2104029884b0f1a398a077ce1f05c6220406a860f05aa03bc3908f970dde106c70840ef89fe387c171888101aa183c16a8047002e04744dc832f180e3cbc26f40d585c6127470f8047061e0004077811f01aa1c7c090c861109a048402989791095048643082e3109a428c036885d163a3bca06ac0ef06620cbc01680d505c6220470f80010f4a1c44224812105aa068c3028149064e12e436b414985c60214851805f004610b425d86d6824303bc08f833101aa387c171804700020af430a863300be0c9a08fc71b0e4103be06a82e31102387c00081cd023a46545b3811f005a03bc631805f12961f3c15e8614823f07dc4db89610c29047600081cd05c6387c0238017061e218408e84ff067607ea08ecad306f210e206ac2e31102387c18780010cc6182c02c82d506622f5c16c8863011a39cc43040b385c6021404bc4ff0ec5011e00b885700ce0c3c00080470d9211e4171848d127e0b6417c88290cc6016419888630e0220fc4f687d9012e38a41f28ad30a1d025e5178860808f08dc5e7800117fa45a4588866d214603bc0238059012e068c15e8dc6812f268c30a8f731c49016612c8d88808f183c4d18e25083a106c26240178002014403f833f002e07dc4d18e2507f63d3200bc07f00a20c3c00081cd067e36240238a87091e2ff4149807f00a200041bd852309fe005a023c05110c6123c5fe829310c200047bf9205023e0b6465b86e5181220b428c89c30e062b4c27f84df19be005e0f983b8800308f40a48001091e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c02680010016073403b809905a101fe36583d680171bac4a5864112c2011c00b800b035200b404a807f1c3e22041688045094501fe38d8067011a01340008077126a1b3c10f807b90ae218c2a7884d096a210442e8b7b10ae11f43c092a1051e1714568407786a2213402c82211dba385a02ccc0d066a218c42684b5203a371442087970faa21546ad84d114a22602005c017009a215c38d886300022134375894b12c2019c4d289ff0c320f941b8836b0d9e002c169808721060cd460685170fb220fc52a400b85920164072800a80b303f4005c00b019d011e00b804d000200342d281ab008e25844a58b8d127e030c04a88b30e3601645834047802e01340d588570cf61bcc38d88630a9e005c0268857035619ec379871b10c638a41f28bfd0392055c23c85a5011a396441f87d90a2e021c8d89144802f000400b80470cc601dc03d8479091e215c1718b8d228a0304043807f023e252c4318c511c52082c1f28cf1107d01fe00b807b05c6123c03f801700f60b8c5c68e25091e451406a80c10d9200040418ba51a9210a404284c704ca090c4e480dc810b0b8c28184af014217ba041c01700f60b8c03b8ad3091e215c8a2808708f238a41f285170fba1f5404184e90a0608ec42a4083802e01ec1719145091e38a45c680c1041200a46ec80d5098e098436e407fa28a2e34060816280f7011c5fe808300fe01ec7c3849d265901fe0418017179e168c166807f0c2e0d940428de319c902160418bcf059a168c03f861706ca0fe41f28bfd018a08dc043845f10ae01dc02386630a8a047c4318c0d0a26385437f407f81062f3c1668077008e198c00b861b00fe378c215894b10c22b4c2a28aeb0e0d01fe5e78237010601fc26280bf1ce901fe30d8bcf046e2ff41c6838907222e2c042894b174a008c0e9807f1cea130203fc08317fa01dc0238663002e2b4c06380e700fe277419140e790c202a407686e10e2a20b44f88862818f004c36a8304810b011c04180951f0e3b5a041cbfd008e005c0008195179e08dc04186030c020b4c0ec8cb712c202141c68391004619840a680c90d0a1a9c35584c102ce23fc36c4085898a032473a4083802e011c0ca8bcf17fa020c06380ef0986131407380850e4103be1c680f30045039e28180c500ee2f3c02384b70a8a0fe45278190818f005c02381950106060a062c11d12ad02163778b6703460b4a041c017008e06542d18bfd00ee000404180c9019603141698339070218340638389072212ec0428ad30cc603ba063c017008e06545e7807703222aa422a81488107005c023819501060d943068de30989020e00e8017008e06545e782370b4601dc30b91030582020c2818013018e0964340868b076e311c1ba8775096e033c07381210e29031e03b8001002e011c0ca85a301060e042748bfd0c2e04745e782c12206198c4318573181a031c06780f7148a1bfa063c4b7018e064407a84550059020e5fe8017008e06542d18617023a01dc3318aa9098204ac1c480c715a6020c04280ef90c615cc07a8f870dfe4cf44e0906c810b096413c86d6810701dc000808280ef011c00b8001091a2ff403b808501320652042c48d09fe2aa400f817c80ef02142468bfd008e005c03b8023012e03bc0c381959c3e2b6c4404187891a01dc011809703072f3c11b8e7481df01045e785a307f2454203bc085091a2ff427f8017034601dc25f8b4f01de03ce3658e1f06ca432203bc017091a13fc04280f305fa068c01080771a66387c4ab854480ef005c24684ff010a03cc17e81a300422ff416180770a8903ce0d182cf05a61b2c70f90c912ae0dac4d94085891a13fc02380170bfe05943018d4322d2220416980850046252c682876b09fe12341b184df0a361c5a042c01d1bc6067a023c01700022ffc1718047034602143658e1f01e613fc0a5816500462aa40bec389072205ce1b187a082cb10ac119414b8c2224dc1fc8aa9004503ce0238085059a387c11b86cb002e2ffc08e81a903460b8c00080f30c2224dc2db83f907fe260c011802d1552140c1c0814b0ae603d406380c50989052e00987130e3e048636a821b030e4732079c047010a0b341608e1f0d96005c5ff811d03520b8c0008121005a03cc1b1814b0a3a0f344a58573098a03141c080f48297021470f80f306c6011c09086cb002e2ffc08e82e30166052628183b681e7011c0d48121005a181c30d8085059a0b0470f86cb002e2ffc08e81a305c60004623837507120e3401180f310c21d5c0a484b7018e0e0436b80f50e3e15ca0a4c38102921b5c260871f018a15cc07a414989d212ec56980cf01ee3542079c0851c3e011c3038c4703460dd41c68023071206a4090802d059a0b0411b86cb002e2ffc08e82e300021b7c046851d0e420f342b98381002603d406284c10daa03cc0f341218242186c0428e1f008e068c00b8bff05c60004426814906c6114c262871916ce218c4308ad31e1d05260238607010a387c365801717fe0474623837507120e340a486df0eae052c38f87128297218c42b861b0ae61164370845b0d6220dc36b87e909d23a6a0a4c861011a14742b990808243011c30380850582387c11b86cb002e2ffc08e81a903460b8c00081210dbe023428e8721079a1904323821b0ae6260c0a4837508b20e2423b41498756) (ReplayFast.packedGroup 6 0x10c03c85230e2e012403a92f9019612f42a284dd083a2f4433685a30359012627f804904c500de01b8001109e014442b822910aa019c3f9807310d62324465807910c2187c18882df1c9a20d441688010f362f7c6778089056901ce189806789fe2cba02fc0010e360c7a021c001091a13fc02f859d00e6012474e8aa9098616f408a827f0f86010a02fc48d13d201d4152825b0cd9016e0008a5b0e3e1a040c98ec1068a1c4c24684ff180e07dc0f88f2504a62aa45d240378fda13fc59792be8037044c1d340018002000c430808d00b5000602f80370002002e0468b7e8003017c01b85a916fa002c01b85a910c2188402f88d900ce013400d858b0002218c96788ad15d10006430801b009a0cd4000884d087e3444442406780be00dc2d490450006079a02fc0370036019c718806700b6006c02f88c300f63eb44314067806e174c02d8067003602344308ad3001600dc2d4862100f6218c02888571f5a120c3708b9914d501ee02d801b011a2184569800b006e16a43108001109a0c6c4288a5d05ca104a033c01b00b602344308ad3001600dc2d48621000221340338f0f10c5019e7d68a7480bf174c01b405ba66200de02d803710c6014442b801b0016019c0468fad10c2017c4728621118e1cec3e98dbc80bf019c0468861003600dc4318ad300b63eb40288857165e13a4009807b090608ec3e989ed00be194c21c405f8e3e1b648a9801b125e3eb400580010d7a0a944ee870f046e017c0488ba7225a168409e82f917f101ee00d885480cf00dc431805100b6019c42c92d717d6006c2818a1b14160e5c7d386b7172d01de2818a2480cf1c6c349885880b700dc43180510036002c000884d00b2214c001886100ce12b4187805b188a23944458c331c2e0a3c761405b8006218403380010036014400584ad061e2174503842f0e360cd442683bf14ee176c001886100ce000400d800b109a04dc437886510ea13ac11085930d52267202cc08d079d00de000801b00161bec03b8861011a01940338c0d006e016401b807710c2019c000884d0442016c4424037803621541568001109a002c03b886100ca215c00d86fb181a120c01b8067011a006c6f68d0b1116263c50d407780ee20fc4f68439000201ec180800b0c42020c172829681070004005807b0c42004c5c991cc80f7297c03bc0010036002c569916480bf018c31a89be8037017c27f800b003601ec04688610c421b8c4318077000221345b08e6d10ae2db42a48f0e80f701dc00d8ea680ef01ec00d80771df2287402f407b80ee006c02f800b00f2218431084ff000221344e486e31e02218c20f91ac80ef017c03c886109fe01dc371813480ef006c00583ed10ae017c03c88610002213411082490c4213fc246828f05da01dc49c8053098601d402f807909fe12343e083891312387c0c7405f80be006c46b804d10ae2dfc00d800b0002213404686e310c2218c3108e6c80bf000c4308067009a006c000884d00be1bec286884b0442095a02fc05b10c5006e041807b00be000453c808d0dc6218400d92ca810b218400190748107017c03f407b80be01ec03fc02f079d01ee56b828d00be013442b800b00022134152806710c2000c46c886d0bb6236c3718863259e25b41e885d502a218a4576883f0d8a08ac11682f10fb22a24287405f80be0e442cf848d09fe2aa426191691ce9017e2468ae500bd01de000886309fe1234005884d0ef23c044b6405f80ee387c27f848d0016017c87684c100f60074066869c80f7123402f90ed012e008c8ce848d00be43b404b802300f600044ed84ff00f21d9a03dc05f091a43b44c9801309fe1304261809700ee387c00580010dba233430484ef05c24bf40f885b31029017e03b8e1f09fe123400580011352138c8518453001e017c1d98a0b100e01ec028861d10120a5c327820080f7331438b85450d6e05940a3407789fe123403b80412232264c2e14077891a2b9203ac4ff091a025c2618173073901ae2c0846710a1016e026800310c2019c000884d10ae11f4156854f0105011e442828f02660cdc01a805b1e8201d200bc0d70632285a005c00b10c2000c00b88528017005c03b807f10c60004005808d00f6011c37c8199096a2104026808d00ce1e5c4318001109a0ab46858857006e3a1423e9180808f01ec00b807700fe218c0008047126a002c033808d05fe021404a84b5107e1f64026885700d6021c68f885280d7387c49a806b214601b4000884d0aea179a04acf970b460fe457c86ce810b0b6403d801700ee01fc431800100ce023425a804d0002213415688470e82217442b831b14ee0d1c1078865057200da03fc71b0f4a29240f4871480f7152403f807b10c501fe00b897c80ef01fc00b806700ee0664459871b10c6013419a8857000221341568083909600de110828f14aa15d44cc8ad1108220fc085878d0fb21444287803701b60d84399877105060bac047407780fe005c0268067011a000403b8d0a80ff005c0268549181a01ee598871b14921c5203bc08d109a088402c871b00ed016642b886300b224ac41f84b480ef1b7c53f81e68017005c00588b303321b7c32081e68017002c10f8017009a1c6c000864100ce023403d400b8e362584000800b0c0619da005c04712c2252c03f86cf126a1c6c3208067011a)) (q (ReplayFast.packedGroup 6 0x218c606885317c621043c0858b1862215202cc05d00ce01640428e2e80b30004427804d066a01cc02c884880e701cc00188610e360004427804d066a010c42e8a7f095a0c3c111834d10b6203c3d3407380861a8a033c00b10950176021885d00ba3edc5f4405d801601740218d0a80bb2154565806700ba2122033c0430002213c4318be318ae06c202ec85500160044000884f00a2215c03d848300ee016660e885880870234430800b00b2010c431805d00ce13fc09a884a80cf002c569884b00020244427405d8086012e00580012651010e02c800b1f5a1c7c59784e909fe010c717884d10a200dc1d180831095010e005807a807f153c686400b80860a8c01f89e90016012c0398b450086012c039800b054600fc02d80031532218202dc9e900b5012e01f80430002213c046843f143a2184431804d00060f44686403f8086002c009803f0002213c02e886315a6012c04689c910c2141432986211df5012e01f805d0002218c0218ad321a221043ea804b0016019c42b807320da027c7308de680e7010c151800b0026388c54540678546013432183ec80bb010c005843f17d5012e005804b01f22182025c0430016004c5c9884d007e0004427800315a6188402588d3006e3bec431404b8002213c426803f0086002c0098b930c4221445698c4509e20e8c36f822906220b7c564892109062b02021c00b00862184025806700e60004427884d00ba01441808ad3006e05d45358cd70fa501ce02582af00bb002c025806715a600fc4318095013608d442d89e709d21e6426a83a310a1012e0058a78808719fc005c00b00860a7c5058a83079d002e00582a305ca2adc4af81431cce0f3a021c00b25ae023414b83ce8017010c42b800b000612444304043807e00044278051009a0194247886305ca140c4308a0b0c420a3414f884d0cea025c11485eb13da3932005c0430016038446b886d079e0234648400b85ca235c00583ce8087010c17288528087142c021886d10e63b6c7d680a08087000442780430cea057c8848fad1db5010e5e18001109e213411489710f2a27b42599230807f010c429805d00860134025803f079e01cc4268001109e215c23e808b09d2272442c93471092162c617408b8086013442b805d009600fc1e7807301162adc25983ce811711f4000884f109a08a438d88630cea153c5348b130e06240442088450f9a1e5c3f484a7094a124c06b8461006a0d644a0405d80860134025803f079e01cc42688570002213c1468853178611f456b8ab70e36218c606913f14d1012e02580130086013401f83cf02f22e4c123871b181a0172025c043009a0004427803f109a08a412b403f8086016401f829f0086012c02d806b010b1c6c1e7406b8db629c4282404b807e08d414f80430b3a4bac3378435129202140bc8a4b1e4e012a02dc04d10ae218c2a78c210002213c02d8571108221143e687e900d6163202dc8db230e1d3201fc235053e0004021804d10ae0f3c046805b066a4074039803f1c5e1c6c4318c0d0ae221043e6808b00da273c4fc815d12a6288419e80eb015a1b3c6318053094e2df2056c6c911f204fc4f0835b0c8e3a5c30c408ba03a13e201fc04d011600fc96c40738002222202dc29f15ad010e021850313ce010c172801100b601dc04b804305ca2f0c02d8001011a0f6438d88630cea01cc82140978002218404a8fad012e20cc7714097909a0004427879726550256569805c80b7010c28182e50002213c246896b012e21345e1805b0452023404a886110c619d466b85ea8143000433a8863109e21341148bc310ae153c5ed873f1091025e070804280b7010c281805b1aee2e141d684d91369016e0218503091a2f441ca8bcf0cda016c050871700a2025a050c0011ece371a02dc001109e2134114804305ca2f0c1ec85330e36215c431815113a9010e07c80ad00860284157805a8143014442b90b315a621443f1885c808702b40218ab7014102b656f804380861c9404d89e90002213c430804310c62b4c66c800117c6213a050cad310c60004427805d15c2215c557886100023364427405d90c6000433a8bc300b901ce56780728137218c000828d05460a7c033867515a6017652980728087000402888570e3e0174151829f0086214442e836d15a6357c24184f101361f9a02ec0a10dba13fc38f84e9015a01742ce813d028a16dc4e380e2815b218456980011dc620dc3f4806b10b90286430805110ae1c7c00080a109d213fc56989551dc620cc41b87d50fd201ac42a88cb0906376a050c71f00a200040508b0f00c602f4552826700861b2c3668d77070202b405f882b016502fe13c8258817b018c028800120aa09741858bcf1c42072c17a800e814302f4135826f0d9a4154125409990c22134000884f10ba34c4424409790c2000c3928adf10a502567d6806681232bbc5f140898e3629fa041c05110ae120c046886115a6133a03dc79900a2215c2a585f910a213c41d1885d10960234361886080f30004266407594f2019e046886100ea000442784ff165e27a465f829f00cd01d600192ca80cf019c42640738002213c426822912e22122033c2711786218c000884f0452123427f83250bd627b40468861000201264fb884e806f09c401b805b04e200dc859804380a2000424684ff00b6) (q (ReplayFast.packedGroup 6 0xa743964091863a3a42046c48d1325022e29d8c9280d74abc03540898a5e215a042c455107a1a5c0ff828a8107139c22383cb076502062cf85a100d1000600082aa80ff00041c1407b8002247203cc0011f1d01de0008bca80eb0004154407380021c9a035c001120d019e00082a680cb0004453405f80021c8a02ec0010a0d016e000850880b3000446e405180022242027c295111900de01b8028809700040ce403d80023ecc42f403780021a0431c804f02ae167431f804b006e28b417185070296127201bc6810b3a18e4308804f04ee00dc0ab80df0352014429f803d0e320cc415e82c7005a03f452583ff07ea0114067816a807b01442ce86810c721844227803c809f167434086390c2200dc02885b9114a1b02025c6390d0216744d3871d0c2200dc028804b0e3238f4027832d0662055c16582bd058e00b407e89351d3a0ffc22683f509ce14fc0b58f53019d013e340804b0e3238f431c859d0bee00da025c6390d02167430880510ade00f66ec86c08077034435c40378c7223da00bc01700533c840054017865a08f401d828b00522e5469681f502c2000401d823d065a0a2c0148b951a5a07d45d081af004200740e38037003606245148285051a218414e843b0b7e16e400b834f005a1b2422b845509ce00f41cb892700b60bb46f6403d8002246c01e4037847a0cb414581610c621b242cf88f5005a1a1c7e684490d7100a611e832d00760a2c014811903ea0b143504029847a0cb401482d70182012c01d82850c660a7401b404b800200a411e832d05ae030416c803b050a0a34145886100a2012c765829d02b605bc21d830d002e16fc054802d08ae11541bb804f09ce0164100892700b7000482886d3103a27b42ee878e80b3000437d8691123624ec0008b28809700a401d8037847a0cb416b828b00a210ec01b911f000208f419687291ee900a611e832d05ae030401d828b10c2014432d804b00b2016c0b08c07001a044401b85bf005225d427384e1078e0eca02dc8610076012c060865b047a0cb4142828b005634ec0fe81ef126a017435c85bf0842016c23983c509c5017612f8a8c80b710845fd847280b308f4196828b00b205840fe818d1f99016611e832d051616844b9404b8002030432d808705b208f4196828505160144765829d02b605bc2df830d06ee012c5e3805905c60804283818e80b3014442b86fb0d221b94419882d0f9a1eb42528c150a21012e603893509c23f3427383c70d0e28fa01dc32d047a014401d81df059d00ee01d832d047a014402581f91f9a063403484db0b3e2c92026c59f06ce16f2025c6a1035e007434f403b865a08f4028804b034a00ea025d00d006d011e5148197047100f6369881d13da460a01dc001007a3f34093803b00fa08bc016403b90c200f47e68043047a014419680af1d2a0a34080806d00761b4c40e881b13da2934025804711cd012e03680511b56215a023c06d00a21b9458182d9061228a434380e9005900ee000805110ae241c475862f090630443e987d50fb21cec288850f0c5217d43548b6b00762a22021c001178d00f60788c07010100de167810905ad00be000907c802f000439487128017000442f400382761bda000c04b005e2134033828f0002213c00b87970086002c001886300a2217442b8311006e05a477b8acb0906302c13a806f02a639942748ac510c20b9c66881310f01005e00188630002019c42782db0086217441986e510c2005c98e4003805e2134000884f0622000c0218a3b00062154033803d005e21341478001109e0b6c3c68b3302520c443cb800b1dee093c01a80031596299c41f88470e820cdc02384a1187e12142c78c2a807b216401e804b8006215201ec02f109a019c1478001109e0b6c18880370006002c77b8acb14ce210441f8ad10f3a36341598861020e011c01e8857090639942748a61131e259a023ca6710820c44429901d08f6399201bc037009500f60218001007a019201bc043005e026436f81e7002f0144001802f0112017a001c003006e005c03f40038006010c53c4037801600040178ef7002e01340018256802f000c264802f109a010c01b86570002213c017884d0006132401b800b197d000e0018adf002e00bc02c80430e360262001c01700b214040018ac510c1000e017884d0002213c18880430016000c46d888504f621b200bc001109e016437d84c9001600bc77b884d0a1a218400191230dca20cc41c878d0f2e1d0402d9109110a0a3c1278017008d016e00080590df61434005886122461b9441c874110661e5c3c68501005e3bdc426884f091a282c146884b135e093c09283111bee2a846008053029e01b410184c3102e26d202cc00b0002213c65f80590086195a02cc02f0002002c02c837f150a216202cc0430002002c42e802f10c619d477b804d10ae153c429866b0b1611f4782402f801600044278059005e140451a8cbf005e0174001886100b21c6c4f2402f80b201d402e800310c2016401782a109420134021800b0002016c38d806a80bb0164021807300ba236c27f8a3480bb176402e406b80f201ac0ac407380ba0eec03b405d80ba01cc021932c80ef01d402c40738086016427f800b146a00441ed807480bb016402188db1182140451a933480b30174000884f009a0cd4033822300b2) (ReplayFast.packedGroup 6 0x399c4f9899080e711f460d403b819e04da001c00b005200ec001813f0f262c143258b6703aa331a001c5d7007600a400180731d9e123438e8793160a12645b3853b03aa074423983dd0d760ecc3448c07005a238c6d640738052192c7674003800600ec91b802910621b4c40d8a4d0116232c03988e881171e4c582864b12d100c618882db0da600c440e88250462054c24584890f3a1fa422e8103064101ce6de8ac0807700a4001813f0c9601cc01d8397145a331c364811b131e4ca201dc0730076422400192370116206c091408b93862abc427403b800648dc0919089000601cc07080c5005204fc32586f901162d8c379881b138602842a480dd01d6035c8688f8708e6167401d40a1818a03dc07c80c119be3b84273408ba46e20c4369881d10361e744e180a117c64a5a039c0d9005204fc3258003246e03ec0398397145a331c36486cb0b42022c41886d3103a206c3c589c302e2263c42a8a8d061e36bc431408b811a022c4fd87eb06bd01ce8448003005248dc09f80fb0246206c4e1864b0a9e1bfc039810c824701dc369410d81f6153c37f85dd25a101ce0398663056d03f611283c081f70364014813f0c96000c91b80e1018a1be416c8f970732131425f805309d2095409280a481b3000c42540bf806e4cb2018c2db0da6207440d88250462054c3c5879d07e631f44a887e908ba093c3d98031064102be07d81e081431524408911701ee0c5490a40738e061bfc187866307a5017639888408087034407e801f829a028c7c340038006007c7d78d450a7602bc996401f80ba000c6a2801f0116010c17d800b02b2028202ec0031a8a007c04583930a7602bc17d800b02b20314262807d01a2010c369881b00ba270c6a58069862a445c868405d9036270c010c85b1b6e218a00fc003021a008400f805d02b201dc00586d31036270c17d813b11a2002c0018d450a7602bc48c405d891a08d418182fb19ea2f3c33686cf00d202fc851401f80060bec6a28159001614ec05780770da6103416c805d00e6007a02ec81d1036209c3ce89c30e820d1c1a4886301b203ec0db884e804301dc0018d4505f6002c0ac805d00420286369881b1386048a010c53b018a008405084c0824721544278aa310c504360018d450a7602bc005810d1f5e247a086c00305f619d46a2800b02b2043404580430da6206c4e1812310c5043600580031a8a14ec0578eae8043031408684c0800700840014161861e38b433a415f81fa322407b4003800600a2086c0c500fa00ac25f40bf817e0434055413b8a9e4342039d0d70bd2447200fc9231205007633a89e28007000c00f80728013007400440af9a8a0bec17786550732102432684c48143034403e40219f5e4cb409d82ef015e1144050806313e647a437c83990c99007e325813b05de47a405784510df2007c010826517f1056601e800b23ba055e4a28f20816b0c5c05a41538532209c3a0833703d5054606d80f8829b02740a68bf301e5053606a85a30c21052e36585a301e60b520a4c0d101f1051e04e80fc827f275c005413d9152005c45e413781e603da000d09f000244e208dc6f90236131203ac26904da050c03a4135818e164c37d812100e6047c098854901d62e4410a883f0ffa04cc09a80e701be1bbc0118141033610f209ac6f901fa3e5c1f28af7083217f470f86b9031207fc16b413381ca03cc37c859f0b923e5a098c11f02560274079859f15ee16dc318842701f104ae07b808901ce037c57b84072576008c222821702d904a606b80eb218e3fa2093c0c7047a2c9457280e3136e06ec0758fdd01120ebc66f41219f2a1bd406f8f96823f168454e4119881a0464645411d828627f420885be81ff039c07f411983123e5c16741158e3a0e7c1208af4801f0f740074113934228c2083c4e9009601dc687804281c703cc071859f0d9d03fe06f802281db268c4db801a81d7037406b802c817f03b4055407d81f2437407e402b99121cac89980f6804f0e941be8804803b0ccc7e88027005608d4560868d21d6069c36785a300d228c414581f51c5a1854083801f083a02ac37c826121450036377897e8013301c11a8ac114e200242468bcf19ea19b403490a307ee139c0758b53065a1c2c22680ab003a227a004ca71046a2b04089868b04b21c2c6dc807d050a0a744898161070e00342d281190c2e041c00f80ff001202fa089cc07046a1c647e68b5302261b240e489350c2237340d083f5004642ac8f441138e322d4c11a8cf50d9e168c03484e709c20ebc02d40a78e3a0e7c0538c068177120c40e80bb0c4e1cea059c683016502be17780ae8223142c2a2410b8a161502004c50b00110426285849e820f142c20240ab8a1602aa07ec52d10ad03e6293885681ef14a442b40f5a1fa215a079d24510ad03c62bd885681df14c442b40e98a6a215a073c53910ad039628d8856813b027442b40a38146215a071c51f10ad0386299885681bf14dc42b40dd8ad2215a06dc40110ad035e2b2885681ab100c42b40d187f6215a067ce0f10ad031e24a8856818b123c42b407b80f637c2038c071220902f635b8966816716741f340b1847a27d202cc6b300b102be09d8424815b10542e04093a13e024a054c4231019028617d83fc813f0084170409b899202c204cc59d0a41025e246857e812b)))) (q (q (ReplayFast.packedGroup 6 0x206c526881d0fb21cf434888d307e6152c2b58ffd1d0602bc52185810a1e01bc21983eb15121cbc39a893d016a06fc0de818b0ee608140e282dd011d001e00580030096218c001803b246e1b4c02180070be60144429403b801600ec43140518a9e11f440e881b104a04b44e587d913861fa43fc84a50a1e3b542af8355101500ee001804b00a20a6c02180070be604fc34c800300aa11f42a7805b062a2abc3a6803b107e10541e187d90a1e0d5421883ef129e11a202dc54f08fa0104420883f108a1f343ec87e90ff2129c252850f1a3e22d42c0835505d20a0a02ac86d148e1aca028c0030096010c00186d31036270c4298aaf0081013e37e80588087001c09f80030052010c02d80992652013c028805b0b3a18ec08f903b196216dc067869b24b205041c5863101b6039c07886f900aa081c049837a80a3031c525404f80b6167431d909f01aa49646584043800e00a42ce813f0c76000c0218099009e01446e2886300ca213c16d810f023e40ec65885b7019e1a6c0928141071618c459980f10f1201544e187c4809f000c09f80070c7600a40218099109e32fc658811f019e050481d859d0b6e0e2c34d863101e201542a4867510c61a645f180b9109500362ac855b1f060032021c13f000e18ec0218007027e18ec00f8f97127e033c02e804f142206a40a59040809f3e5c16981a3009e1be202ec63b003e3e5c02a80890346035445c405b8c76007c02d804381be03440218e29019d016e030823d1f2e24fc16882d5019e0cac0d1802d0046036c073814680ab038407b804f81ce008a015c4f7113500362ac855b0e961da45b789d2800f002c001804b10c6001c006813f00521a64001885300561b4c2d4885b0a9e0482015c81b138604ea003c00710c500763ec847d0a1e00ac1f580fd0ee1001e156800d027e00a432585a90d32001c23e801d008221043e6873d094a1b4c2ef8377246e13ec43a40418a9e278c24b85610ede00ac3f2881d0b060d0c369402b88fa272c081401d8a9e11f408d854f0dfe3b5433c8561021a24f436989ad0ede2074141898c800f00340038029027e000c2a792cf0dfe177c2ee884110da230439e81050425001e001804b001a04fc0148003000e0074470890b115622fc23e86fd0452203c40e401d8cea16a434c802b003a210441f88450e7a1f643f486d300d611f42a780ad007711f456689e28057226c457854f009d001e0068b2d1036270c003890b1cd2228a003c029165a20743ec89cb001a04fc32585a9000600ac47088ab08fa0a541f984a513a6164c407837700a6367410f8221112a0bec51e84fb1b3603b4061887d010e042c28a840d07d61784003402b801a2cb440d89c30a9e4592006c0030096216c2c98863008200a4006802b246e1b4c40d89c3007643442a48055197e3d2202ac0c7027e00a432580550d96427c2db838f15ee18c407380f880ab031c09f80290c9604ac01d8a810d9e167c0408fdd010603c407a80850d72085c5a6802301be1be201dc0c7150208f4592859f010203cc02a81290075015606e86ef024d00ae09f8029018e192c0018235162e020401580550a9203ac86888410e7a1b4c14691dd02ba0a1a02ac0c7162e0204540864b09ce138402d808b078e044c2df825f028a03fc37c402b85f6049c51e400d805204fc00692370da6206c4e1805d0da6206c4e18b910a9201b42aa8c48801b0104014812300aa04fc02e88410e7a1b4c1468e23019e120414687cd01f61e0400691dd0c964ad427d802b00f901760348db680ab04fc014864b00061f6c51e80e701be008c8ee81450da60e1c40d830f138636da020c123005204fc02e88ab052a1bf4020889500e201e402a88be80f322ac37e881d0f1631e406e80c70c9604c408f80eb026601e437c89b701ce037c365863080f30b643778ae302be31ba038c8ab0dfa206c4a8829504420554526864b11de079405080dd00f232841f884ed074a01c44688f4502020c3c06780910d9e167c07986a105a20634377803a81231b2c5c38e1e80f3152463c806d8c9604c408f80ce808322ac37e881b12a220744e58295027e00a432580030122031c02080c7115604fc32580eb00f222fc4a689d9154e050c27d8215029e01b40c0801307aa0f242714079846e0bec51e80e5136d010645586fd1036254440e879d027e00a43258079117e253433a822913fa050c08f812b0b3e021c0208a73056901e609f80290c9608dc17d8a3d0262039c06f8023028a01e2048c8ab11de02440508377046e28f46cf80e701be038c6b2802300a6027a048c6910949017604892370da6206c4e180290246017409f864b023219cc2b681350bbe219a08cc1370da50246596881b138645945968559005204fc32585a90d321b7c40e87fd0ce636dc2b6830f0122058411b8a3d0232200c0c480e701be17ec01181b50c6d01760a4805d22c9052612286fd026f271453141238006214a090c47d021a046e420883f108a1f343ec87e9094a02b6287858106aa0fa41e180ac821b11f437f87030ac22f8c33c8343161a160c3b787e70fca1f34081c7d9094e0a0c68f40398e8a1aa401c8b3481f73e8c6e580fe81c3037c0a440dd9f2a048407389f281b3000c35940d788fa46a2060c8af110a4b3c18a80b923a9028684b88be81174ad40a193410192) (q (ReplayFast.packedGroup 6 0x122014c00d00961b4c40e89ed00d1009600082350286251404a92b526820a74721805b019231040118b53042e1a1c237816c803b3dc4000400990b6002442a401b8002050c9a092b500ca16fc02d80c9032e00ac0af401989f60002008c9290001003600080970c6a0232002c5d12141000609f800b246e0002001c15b02fd00060058005109600dc00088310da62564560803100aa120c2c9801a80030114425800100962562000c00510962b0401480010022000c03b8018800713f404683970136032c1f18471000500060148005006e0004033848d1096003400980770da620744f6878b269e119457288f10eb50036014848d000a212c01b8ac109fa023404d897b05da33a432d800305220804035800c800312345608017269e207436984e900ee041c0468f330f82032c365859f0b4202045a98003050a02f400040158cb62eac011400d843e2d44572869c8013152c05d40078bbe177443540058016218c00e8005192e00d427b8070800b002c4318699003a0054156816900961b4c40e88231036272c3fe87f7138629340288071146e010472a8745127a009439c87bb0eee1edc00684c9000e015402e859302322e440028a190bba0d4c1ae84a4800f1b4c40e881b1386293472a800d055a01040278029001202cc003400d946e00c402f806d00b2296433386ff0b9600e2003c6d31036270c72a82ad0082011c4a884c9000e01bc0268703044209cc00687b2800f08f40308007005a015c19582d080e31b4c41287e91036270c40e89ed139600a42d486991d1604b43728a93038605ec72e8e5509961d446fe875d082e129491784aa80a301e4442401582d2014403886d3103a206c4f689c3010a04ec00a407189ee213c021803f018101460b485f300961b4c40e89ed010a01c40288015a24a0052038cd8d00850076005801d190900d62ef801e803b00a4027807f003a225444386d10cc60d1477f401d80fe20c4369881d13da007452b8034803b01fc41886d3103629344e1816900521a64043801d00e200c402f80831b7601cc03e8014803b01fc00e407d847a01f2043c07f10621b4c40d89c3103a00a41cb86c11b1a020e02f8b9100a901fe0278029010601fc66d4085a24a011a03fc029009e020c03f8029009e020c03b895881070e5c27e809b12f6196c1008cc7004606140bb931680ff1774019407d8c72292c08f82e28007000c08840178006005a03cc00300fd01ce001862a80e3000c8dd406f8006135a036c003216100be001802e80d7000c4dc4069800648ca032c0031f69017e001902a80bb000c82f405b8006415202cc0031d59015e0018bba80ab000c484404f8006017a026c0031151011e0018892808b000c43040438006237a01dc003121d00d600189168067000c4674031800623b2015c0030a8d009e001830a803f000c43d401d9062256200dc003103a206c3549225044204f200cc17b0da5005600188bd21a6088c16d80b916162f8c507803324261c241a481e308861e0c10880150032365c62781b6801302745d2801e800f031c075815101ee028c01640038036002c4eb802b004e001c5828793019a192c01b8009109648dc56086fb0006042c3698b63103a209415680350f161fa401888b501a608844518245003900c646c803b113500ae0138007160a1e4c066803700122b0400180a7021604545b140278016000c02580071582002491b86d3103a036423e88250fd2206c015884b004e22d49968037073e23ec6228549244a0074407402781b2002491b86d31036293440e802b265a001c004884b13962b0406b847d006e029c1cf858b022a15243548223044e48440138c368057001c05f80071582000c015847d00b100ae004884b000600c40158221188a1aa440e804e8063001c56080030df600244258045006211f426492370da6207462286a9008600d477b40458d2248dc369881d188a1aa42e88e16808748dc32e86d3104a1fa440d8951103a11f402188fb114223f44d688b518fa0fcc2308ca90e661cbc3aa876516de06ca021c6d3103a11f4354878b139616442c78073025e015c4d64031801248dc003884b1582000c46c889b11ae088401888af0bc600d638e824c8013002c004801b8006012a004c0071582000c7908035046a006c320859d1496002408480431b16026417d80b080874ad40a1804d0089006e02d80071e4200d402380a7003608d4560881d1396010c23e84a7094a014c1bb8055126a2c5c2cf8081214610ec0558303018609b42d886f8808f011c02dc035000e3c84369828d23ba08d495a934101163dc4064870d0d92287c38e886909f5011e0018007158200d413886fb0d22010c790881d1396129c02992b5104a1fa412488b5189220943f4881b149a152c74180af19963d0a021c0351e42000c2ef85dd10da022c460401b846a001c00182fb065a34b45148047070e006c7a881f5031a0f7c14540359e4200d402d8098806b2cb402d80071582048c23e8f21103a206c41289cb12a21fa42528377006a1c7458287930c9613ec0548d44806b11f44e584a7094a010c48288a300d622dc0dc88b508c22764114803506ae2502021c47d00863d5a02dc0071582048c23e8f2105f608dc49289d300a601d202ac2391456367a021c80f04523ec201dc2950da6209c3a088250fd2) (ReplayFast.packedGroup 4 0x1e09f80311e42000c00091dd000e00341cb802d00220024062801a802300ac026865b002100c67908003004e1674023801d0056015c024813919fe001a00cc059003a196c02a8051003229f40af402391c2045c8574001801e0004052865b005600c200dc4c501de03a4018801b0045000608e800080b34d04000405780ea000202aca47000101460828000809f16ec000404d8c6a0002024c9450001011e2cc800080830254000403f94ca000201cd2b5000100d6925800080634244000402f941a0002015c063000100a61368000804f08dc000402585ee000200ec2f90001006e0a28000801f050c0004005853a0002001c00100520a3400291dd007a3c840a192b526820194064802703a2000c00789d700024ad49a080c91c56016c0a1806509f600941cd400f801e0002002c02923ba0004014803d003600741468143046a390c4318005012a167462090cd061e1c0441f802b005d00760008029007a251400dd32d000b00a401e800523ba00a2002c045000a218c01f884e800b000411a8029051a00c401a8005003a1b2400d4005800a20cc41687d51386352c85c85d10b8e01ea01ac0311e42031c00dc001148e006a018c157000100b6369800d106100a60228029252e01dc8084029805a00a4790402d90621b4c40e802b93da))) (q (ReplayFast.packedGroup 3 0xa2004c003000a00dc00b8f210002012c0078027175a226c008892d005220740cb89ed005e2624343846f0dc2186c08f86b9042e1a72002c045000a275a003c7cd0e7a366459680530071001664280071e42000c013800d001230845d6847d000a00f459689d3103a014c4f68013958e015a002c00d000e00245d6847d1e4200fc610801300aa000c0138041007200141448589032e00d4350883f061e0082004cf2100060144004400d9e42001c00680088023000c012801d00290036001804100721b242cf819700310026003804b1e4201540078003004e2cb440e881b139627b44e180230dca0b6401480b7009d) (q (ReplayFast.packedGroup 1 0x14560800908fa3c840018037002e00f4000804b004e001c4e9883300a6004a006c005158211f47908003006e005c01e80010096003c01380112546) (ReplayFast.packedGroup 0 0x2c0018f21000a175c2ef85dd0076007c0198001001a010a002cc8513ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441057 : (runProg 6 (evenMask 217) (s2441057,get4 s2441057 0) p2441057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h12 h32 h46 h48 h52 h58 h59 h61 h64 h76 h115 h122 h123 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u51 := (R (R (R Z4026 u12 12) u76 76) u115 115)
  have good : Claims4 f s2441057 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1158,Z1892,Z2729⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z4049,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,Z1365,(R u57 Z2074 57),Z2834⟩,⟨⟨Z792,Z4151,Z792,Z792⟩,Z1525,Z2257,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z1000 u116 116),Z1707,(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3530⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3861,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1220 57),(R u70 Z1944 70),Z2758⟩,⟨⟨Z619,Z4070,Z619,Z619⟩,Z1410,Z2117,(R u52 Z2871 52)⟩,⟨(R u65 Z837 65),Z1545,Z2311,Z3301⟩,⟨Z1037,Z1746,(R u121 Z2523 121),Z3596⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3883,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1258 121),(R u7 Z1977 7),Z2784⟩,⟨⟨(R u70 Z667 70),Z4102,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1459,(R Z2166 u122 122),(R u57 Z2926 57)⟩,⟨Z884,(R u32 Z1590 32),(R Z2377 u112 112),Z3339⟩,⟨(R u6 Z1074 6),Z1810,(R u52 (R u51 Z2595 51) 52),Z3670⟩⟩,⟨⟨⟨Z457,(R (R Z4030 u12 12) u76 76),Z457,Z457⟩,Z1307,(R u48 Z2019 48),Z2805⟩,⟨⟨(R u7 Z703 7),Z4122,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,(R Z2219 u123 123),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R (R Z947 u67 67) u115 115),(R u1 Z1659 1),Z2398,Z3415⟩,⟨(R u7 Z1118 7),(R Z1850 u116 116),(R u52 (R u51 Z2657 51) 52),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1172 32),(R Z1902 u69 69),Z2738⟩,⟨⟨Z590,Z4054,Z590,Z590⟩,(R Z1373 u123 123),(R u57 Z2081 57),Z2841⟩,⟨⟨(R u1 Z806 1),Z4160,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1530 u96 96),(R (R Z2275 u76 76) u112 112),Z3245⟩,⟨Z1004,Z1721,Z2488,Z3563⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3866,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1229 57),(R u70 Z1950 70),Z2762⟩,⟨⟨(R Z628 u69 69),Z4075,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1426 u76 76) u96 96),(R (R Z2142 u46 46) u58 58),Z2888⟩,⟨Z854,Z1571,(R Z2325 u125 125),(R (R Z3316 u96 96) u112 112)⟩,⟨Z1045,(R Z1768 u3 3),Z2541,Z3616⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z4015 u12 12) u76 76),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1269,(R u71 Z1993 71),Z2788⟩,⟨⟨(R u70 Z676 70),Z4108,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,Z2170,(R u121 Z2942 121)⟩,⟨(R Z894 u66 66),(R (R u32 Z1610 32) u64 64),Z2382,Z3375⟩,⟨(R u70 Z1089 70),Z1829,(R u52 (R u51 Z2604 51) 52),Z3707⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z4034,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,(R Z1318 u122 122),(R Z2034 u8 8),Z2810⟩,⟨⟨(R u71 Z723 71),Z4128,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1492 32),Z2223,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z951,(R u65 Z1676 65),Z2421,Z3427⟩,⟨(R u7 Z1127 7),Z1866,(R u52 Z2661 52),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3837,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R Z1186 u8 8),(R u6 Z1912 6),(R Z2747 u125 125)⟩,⟨⟨(R Z602 u5 5),Z4060,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,(R u121 Z2098 121),(R Z2854 u115 115)⟩,⟨⟨(R u65 Z821 65),Z4164,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1535 32),(R (R Z2299 u46 46) u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨Z1019,Z1727,(R u57 Z2497 57),Z3570⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3875,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1235 57),(R u7 Z1962 7),Z2770⟩,⟨⟨Z633,Z4080,Z633,Z633⟩,Z1449,Z2148,Z2899⟩,⟨(R Z868 u2 2),Z1576,Z2360,Z3320⟩,⟨(R Z1054 u69 69),Z1783,Z2574,Z3633⟩⟩,⟨⟨⟨Z417,(R (R Z4020 u12 12) u76 76),Z417,Z417⟩,(R Z1293 u58 58),(R u71 Z2000 71),Z2793⟩,⟨⟨Z686,Z4112,Z686,Z686⟩,(R Z1477 u125 125),(R Z2193 u59 59),Z3052⟩,⟨(R u51 Z907 51),Z1640,(R u48 Z2386 48),Z3382⟩,⟨(R u70 Z1097 70),Z1836,(R u52 (R u51 Z2649 51) 52),Z3716⟩⟩,⟨⟨⟨Z493,Z4039,Z493,Z493⟩,Z1322,Z2049,Z2815⟩,⟨⟨(R u71 Z730 71),Z4133,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1497 32),(R u48 Z2228 48),Z3204⟩,⟨Z980,(R u65 Z1684 65),Z2427,Z3445⟩,⟨(R u71 Z1144 71),Z1879,(R u52 Z2673 52),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3854,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1210 u72 72) u96 96),(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨Z612,Z4065,Z612,Z612⟩,(R u32 Z1388 32),(R u121 Z2106 121),Z2859⟩,⟨(R u65 Z830 65),(R u32 Z1540 32),Z2304,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1031,Z1736,(R u57 Z2505 57),Z3579⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3879,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1251 121),(R u7 Z1971 7),Z2780⟩,⟨⟨(R u6 Z644 6),Z4086,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1453 u61 61),Z2156,(R Z2908 u116 116)⟩,⟨Z876,(R Z1582 u96 96),Z2365,Z3328⟩,⟨(R u6 Z1063 6),(R (R Z1798 u67 67) u115 115),(R (R Z2589 u116 116) u122 122),Z3661⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),(R (R Z4025 u12 12) u76 76),(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,Z1297,Z2005,Z2800⟩,⟨⟨(R u7 Z695 7),Z4118,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,Z2203,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨Z925,(R u1 Z1650 1),(R u48 Z2390 48),Z3388⟩,⟨(R u70 Z1103 70),(R Z1846 u116 116),(R u52 (R u51 Z2653 51) 52),Z3733⟩⟩,⟨⟨⟨Z513,Z4045,Z513,Z513⟩,(R Z1347 u59 59),Z2064,Z2820⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4139,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1513,Z2237,(R (R Z3209 u122 122) u125 125)⟩,⟨Z991,Z1695,(R Z2432 u112 112),Z3517⟩,⟨(R u71 Z1152 71),Z1884,(R Z2721 u61 61),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1163,Z1895,Z2730⟩,⟨⟨(R (R Z524 u67 67) u76 76),Z4051,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,(R Z1370 u123 123),(R u57 Z2076 57),Z2835⟩,⟨⟨(R u1 Z795 1),Z4152,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,Z2263,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z1001 u116 116),Z1710,(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3545⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3862,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1223 57),(R u70 Z1946 70),Z2759⟩,⟨⟨Z622,Z4072,Z622,Z622⟩,Z1416,Z2121,(R u52 Z2872 52)⟩,⟨Z840,Z1546,Z2315,(R (R Z3313 u96 96) u112 112)⟩,⟨Z1039,(R u51 Z1754 51),(R u121 Z2531 121),Z3613⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3884,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1260 121),(R u7 Z1978 7),Z2785⟩,⟨⟨(R u70 Z668 70),Z4103,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1460,(R Z2167 u122 122),(R u57 Z2927 57)⟩,⟨Z886,(R u32 Z1593 32),(R Z2378 u112 112),Z3341⟩,⟨(R u6 Z1077 6),(R u52 Z1811 52),(R u52 (R u51 Z2597 51) 52),Z3689⟩⟩,⟨⟨⟨Z466,(R (R Z4031 u12 12) u76 76),Z466,Z466⟩,Z1309,(R u48 Z2022 48),Z2806⟩,⟨⟨(R u7 Z704 7),Z4123,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,(R Z2220 u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R (R Z948 u67 67) u115 115),(R u65 Z1670 65),Z2399,Z3417⟩,⟨(R u7 Z1120 7),(R Z1851 u116 116),(R u52 Z2658 52),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1174 32),(R Z1903 u69 69),Z2739⟩,⟨⟨Z596,Z4056,Z596,Z596⟩,(R Z1374 u123 123),(R u57 Z2083 57),Z2846⟩,⟨⟨(R u1 Z808 1),Z4161,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1531 u96 96),Z2276,Z3246⟩,⟨Z1008,Z1722,(R u57 (R u51 Z2490 51) 57),Z3564⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3868,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1231 57),(R u70 Z1951 70),Z2764⟩,⟨⟨(R Z630 u69 69),Z4076,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1427 u76 76) u96 96),(R (R Z2143 u46 46) u58 58),Z2889⟩,⟨Z856,Z1572,(R Z2326 u125 125),Z3317⟩,⟨Z1048,Z1773,Z2547,Z3619⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4016 u12 12) u76 76),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1275,(R u71 Z1994 71),Z2790⟩,⟨⟨(R u70 Z677 70),Z4109,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,Z2181,(R u121 Z2943 121)⟩,⟨(R Z895 u66 66),(R (R u32 Z1611 32) u64 64),(R u48 Z2383 48),Z3376⟩,⟨(R u70 Z1091 70),Z1830,(R u51 Z2606 51),Z3708⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z4036,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R Z1319 u122 122),Z2038,(R u51 Z2811 51)⟩,⟨⟨(R u71 Z726 71),Z4129,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1493 32),(R u48 Z2224 48),Z3198⟩,⟨(R u52 Z964 52),(R u65 Z1679 65),Z2422,Z3430⟩,⟨(R u7 Z1130 7),Z1869,(R u52 Z2662 52),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3839,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,Z1193,(R u6 Z1915 6),(R Z2748 u125 125)⟩,⟨⟨Z607,Z4061,Z607,Z607⟩,(R u32 Z1380 32),(R u121 Z2100 121),(R Z2855 u115 115)⟩,⟨⟨(R u65 Z824 65),Z4165,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1537 32),(R (R Z2300 u46 46) u61 61),(R (R Z3259 u123 123) u125 125)⟩,⟨Z1022,Z1730,(R u57 (R u51 Z2499 51) 57),Z3572⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3876,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1237,(R u7 Z1965 7),Z2771⟩,⟨⟨(R u6 Z635 6),Z4081,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1450 u61 61),Z2150,Z2900⟩,⟨Z872,Z1578,Z2361,Z3321⟩,⟨(R Z1055 u69 69),(R (R Z1795 u67 67) u115 115),Z2577,Z3635⟩⟩,⟨⟨⟨Z421,(R (R Z4021 u12 12) u76 76),Z421,Z421⟩,(R Z1294 u58 58),(R u71 Z2002 71),Z2794⟩,⟨⟨(R u7 Z688 7),Z4113,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1478 u125 125),(R Z2194 u59 59),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨(R u51 Z913 51),(R u1 Z1644 1),(R u48 Z2387 48),Z3384⟩,⟨(R u70 Z1099 70),Z1838,(R u52 (R u51 Z2650 51) 52),Z3718⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z4041,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,(R Z1344 u59 59),(R (R Z2059 u72 72) u112 112),(R u51 Z2817 51)⟩,⟨⟨(R u71 Z732 71),Z4136,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R u48 Z2229 48),(R (R Z3205 u122 122) u125 125)⟩,⟨Z985,(R u65 Z1685 65),(R Z2429 u112 112),Z3446⟩,⟨(R u71 Z1146 71),Z1880,Z2700,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3858,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R Z1213 u72 72) u96 96),(R u70 Z1938 70),Z2753⟩,⟨⟨Z613,Z4066,Z613,Z613⟩,(R u32 Z1393 32),(R u121 Z2107 121),(R u52 Z2860 52)⟩,⟨(R u65 Z832 65),(R u32 Z1541 32),Z2306,Z3291⟩,⟨Z1032,(R Z1741 u66 66),(R u57 Z2506 57),Z3589⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3880,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1252 121),(R u7 Z1973 7),Z2781⟩,⟨⟨(R u6 Z647 6),Z4087,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1455,Z2158,Z2909⟩,⟨Z878,(R Z1583 u96 96),Z2372,Z3331⟩,⟨(R u6 Z1067 6),Z1799,(R (R Z2591 u116 116) u122 122),Z3663⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),(R (R Z4027 u12 12) u76 76),(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,Z1298,Z2011,Z2801⟩,⟨⟨(R u7 Z697 7),Z4119,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1482 32),Z2209,(R (R Z3101 u122 122) u123 123)⟩,⟨Z926,(R u1 Z1653 1),(R u48 Z2392 48),Z3390⟩,⟨Z1105,Z1847,(R u52 (R u51 Z2654 51) 52),Z3735⟩⟩,⟨⟨⟨Z516,Z4046,Z516,Z516⟩,Z1351,(R u57 Z2067 57),Z2821⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4148,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1514,(R u48 Z2240 48),Z3211⟩,⟨Z994,Z1698,(R Z2433 u112 112),Z3519⟩,⟨(R u71 Z1153 71),Z1886,(R Z2722 u61 61),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3817,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u32 Z1165 32),(R Z1900 u69 69),Z2733⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z4052,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,(R Z1371 u123 123),(R u57 Z2078 57),Z2836⟩,⟨⟨(R u1 Z798 1),Z4158,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1528 u96 96),(R (R Z2271 u76 76) u112 112),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z1002 u116 116),(R Z1715 u2 2),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3557⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3863,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1225 57),(R u70 Z1947 70),Z2760⟩,⟨⟨Z625,Z4073,Z625,Z625⟩,(R (R Z1422 u76 76) u96 96),(R (R Z2138 u46 46) u58 58),(R Z2883 u64 64)⟩,⟨Z845,Z1547,Z2317,(R (R Z3314 u96 96) u112 112)⟩,⟨Z1041,(R u51 Z1760 51),(R u121 Z2532 121),Z3614⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3885,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1261 121),(R u71 Z1988 71),Z2786⟩,⟨⟨(R u70 Z670 70),Z4104,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,(R Z2168 u122 122),(R u57 Z2928 57)⟩,⟨Z889,(R u32 Z1601 32),(R Z2379 u112 112),Z3372⟩,⟨Z1079,Z1826,(R u52 (R u51 Z2598 51) 52),Z3690⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z4032,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1312,(R u48 Z2025 48),(R u51 Z2807 51)⟩,⟨⟨(R u71 Z720 71),Z4125,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,(R Z2221 u123 123),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R (R Z949 u67 67) u115 115),(R u65 Z1673 65),Z2419,Z3424⟩,⟨(R u7 Z1122 7),Z1852,(R u52 Z2659 52),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u32 Z1178 32),Z1905,Z2742⟩,⟨⟨Z599,Z4058,Z599,Z599⟩,Z1375,(R u121 Z2093 121),Z2847⟩,⟨⟨(R u1 Z809 1),Z4162,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1533 u96 96),Z2291,Z3247⟩,⟨Z1013,Z1724,(R u57 Z2493 57),Z3566⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3873,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1232 57),Z1952,Z2767⟩,⟨⟨(R Z631 u69 69),Z4078,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,Z2145,Z2893⟩,⟨Z860,Z1573,(R Z2327 u125 125),Z3318⟩,⟨(R Z1051 u69 69),Z1774,(R Z2566 u58 58),Z3620⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4017 u12 12) u76 76),(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1291 u58 58),(R u71 Z1997 71),Z2791⟩,⟨⟨(R u70 Z679 70),Z4110,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,Z2188,(R u121 Z2944 121)⟩,⟨(R Z896 u66 66),(R (R u32 Z1612 32) u64 64),(R u48 Z2384 48),Z3378⟩,⟨(R u70 Z1093 70),Z1832,(R (R u51 Z2620 51) u59 59),Z3710⟩⟩,⟨⟨⟨Z474,Z4037,Z474,Z474⟩,(R Z1320 u122 122),Z2040,(R u51 Z2812 51)⟩,⟨⟨(R u71 Z727 71),Z4130,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1494 32),Z2225,Z3199⟩,⟨Z978,(R u65 Z1681 65),Z2424,Z3441⟩,⟨(R u71 Z1139 71),(R Z1874 u5 5),(R u52 Z2663 52),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3840,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1196,(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨⟨Z609,Z4062,Z609,Z609⟩,(R u32 Z1382 32),(R u121 Z2102 121),(R Z2857 u115 115)⟩,⟨⟨(R u65 Z826 65),Z4166,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1538 32),(R (R Z2301 u46 46) u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z1025 u5 5),Z1731,(R u57 (R u51 Z2502 51) 57),Z3574⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3877,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1246 121),(R u7 Z1967 7),Z2776⟩,⟨⟨(R u6 Z638 6),Z4083,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1451 u61 61),Z2152,(R Z2906 u116 116)⟩,⟨Z873,Z1579,Z2362,Z3323⟩,⟨Z1057,(R (R Z1796 u67 67) u115 115),Z2586,Z3641⟩⟩,⟨⟨⟨Z431,(R (R Z4022 u12 12) u76 76),Z431,Z431⟩,(R Z1295 u58 58),(R u71 Z2003 71),Z2796⟩,⟨⟨(R u7 Z691 7),Z4114,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1479 u125 125),(R Z2195 u59 59),Z3097⟩,⟨(R u51 Z916 51),(R u1 Z1647 1),(R u48 Z2388 48),Z3385⟩,⟨(R u70 Z1100 70),Z1840,(R u52 (R u51 Z2651 51) 52),Z3719⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z4043,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,(R Z1345 u59 59),(R (R Z2061 u72 72) u112 112),(R u51 Z2818 51)⟩,⟨⟨Z735,Z4137,Z735,Z735⟩,Z1500,(R u48 Z2234 48),(R (R Z3206 u122 122) u125 125)⟩,⟨Z988,Z1687,(R Z2430 u112 112),Z3488⟩,⟨(R u71 Z1148 71),Z1881,Z2706,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3859,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1214 u72 72) u96 96),(R u70 Z1940 70),Z2754⟩,⟨⟨Z616,Z4067,Z616,Z616⟩,Z1403,(R u121 Z2109 121),Z2863⟩,⟨(R u65 Z834 65),(R u32 Z1543 32),Z2307,Z3292⟩,⟨Z1034,(R Z1742 u66 66),(R u121 Z2519 121),Z3591⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3881,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1255 121),(R u7 Z1974 7),Z2782⟩,⟨⟨(R u6 Z650 6),Z4088,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1456,Z2161,(R Z2910 u116 116)⟩,⟨Z880,(R Z1584 u96 96),Z2374,Z3333⟩,⟨(R u6 Z1069 6),Z1800,(R Z2592 u122 122),Z3665⟩⟩,⟨⟨⟨Z453,(R (R Z4028 u12 12) u76 76),Z453,Z453⟩,Z1301,(R u48 Z2013 48),Z2802⟩,⟨⟨(R u7 Z700 7),Z4120,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1483 32),Z2214,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z929,(R u1 Z1655 1),Z2394,Z3412⟩,⟨Z1110,(R Z1848 u116 116),(R u52 (R u51 Z2655 51) 52),Z3737⟩⟩,⟨⟨⟨Z519,Z4047,Z519,Z519⟩,Z1354,(R u57 Z2070 57),(R u51 Z2823 51)⟩,⟨⟨(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112),Z4149,(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112)⟩,Z1516,Z2251,Z3231⟩,⟨Z998,Z1701,(R u48 Z2442 48),Z3522⟩,⟨(R u71 Z1155 71),Z1889,(R Z2726 u61 61),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3823,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u32 Z1168 32),(R Z1901 u69 69),Z2736⟩,⟨⟨Z580,Z4053,Z580,Z580⟩,(R Z1372 u123 123),(R u57 Z2080 57),Z2840⟩,⟨⟨(R u1 Z804 1),Z4159,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1529 u96 96),(R (R Z2274 u76 76) u112 112),(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z1003 u116 116),(R Z1716 u2 2),(R (R u48 (R Z2461 u46 46) 48) u64 64),Z3559⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3864,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1226 57),(R u70 Z1949 70),Z2761⟩,⟨⟨(R Z627 u69 69),Z4074,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1424 u76 76) u96 96),(R (R Z2140 u46 46) u58 58),Z2887⟩,⟨Z847,Z1550,(R Z2323 u125 125),(R (R Z3315 u96 96) u112 112)⟩,⟨Z1043,(R u51 Z1763 51),(R Z2537 u115 115),Z3615⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3886,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1263,(R u71 Z1991 71),Z2787⟩,⟨⟨(R u70 Z674 70),Z4106,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1465,(R Z2169 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z892 u66 66),(R (R u32 Z1609 32) u64 64),(R Z2381 u112 112),Z3373⟩,⟨(R u70 Z1086 70),Z1827,(R u52 (R u51 Z2600 51) 52),Z3696⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z4033,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R Z1317 u122 122),(R u48 Z2028 48),Z2808⟩,⟨⟨(R u71 Z721 71),Z4127,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R Z2222 u123 123),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨(R (R Z950 u67 67) u115 115),(R u65 Z1675 65),Z2420,Z3425⟩,⟨(R u7 Z1126 7),Z1860,(R u52 Z2660 52),Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3835,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u32 Z1181 32),(R u6 Z1909 6),Z2745⟩,⟨⟨(R Z601 u5 5),Z4059,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1376 32),(R u121 Z2096 121),(R Z2853 u115 115)⟩,⟨⟨(R u1 Z811 1),Z4163,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,(R (R Z2297 u46 46) u61 61),Z3257⟩,⟨Z1015,Z1725,(R u57 Z2496 57),Z3569⟩⟩,⟨⟨⟨Z368,Z3874,Z368,Z368⟩,(R u57 Z1234 57),Z1958,Z2768⟩,⟨⟨(R Z632 u69 69),Z4079,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1434,Z2147,Z2894⟩,⟨Z863,Z1575,(R Z2328 u125 125),Z3319⟩,⟨(R Z1053 u69 69),Z1777,Z2573,Z3632⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z4018 u12 12) u76 76),(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1292 u58 58),(R u71 Z1999 71),Z2792⟩,⟨⟨Z682,Z4111,Z682,Z682⟩,(R Z1476 u125 125),(R Z2191 u59 59),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z898,(R (R u32 Z1613 32) u64 64),(R u48 Z2385 48),Z3380⟩,⟨(R u70 Z1095 70),Z1834,(R u52 (R u51 Z2648 51) 52),Z3713⟩⟩,⟨⟨⟨Z490,Z4038,Z490,Z490⟩,(R Z1321 u122 122),Z2043,(R u51 Z2813 51)⟩,⟨⟨(R u71 Z729 71),Z4131,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1496 32),Z2226,Z3200⟩,⟨Z979,(R u65 Z1682 65),Z2425,Z3443⟩,⟨(R u71 Z1142 71),(R Z1875 u5 5),(R u52 Z2666 52),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3841,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1202,(R u6 Z1924 6),(R Z2751 u125 125)⟩,⟨⟨Z610,Z4063,Z610,Z610⟩,(R u32 Z1386 32),(R u121 Z2104 121),(R Z2858 u115 115)⟩,⟨⟨(R u65 Z828 65),Z4167,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1539 32),(R Z2302 u61 61),(R Z3261 u125 125)⟩,⟨(R Z1027 u5 5),Z1733,(R u57 (R u51 Z2503 51) 57),Z3575⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3878,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1249 121),(R u7 Z1968 7),Z2779⟩,⟨⟨(R u6 Z641 6),Z4085,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1452 u61 61),Z2154,(R Z2907 u116 116)⟩,⟨Z875,(R Z1581 u96 96),Z2363,Z3327⟩,⟨(R u6 Z1060 6),(R (R Z1797 u67 67) u115 115),(R (R Z2588 u116 116) u122 122),Z3651⟩⟩,⟨⟨⟨Z440,(R (R Z4023 u12 12) u76 76),Z440,Z440⟩,Z1296,(R u71 Z2004 71),Z2797⟩,⟨⟨(R u7 Z694 7),Z4116,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1480 u125 125),Z2200,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨(R Z919 u3 3),(R u1 Z1649 1),(R u48 Z2389 48),Z3386⟩,⟨(R u70 Z1102 70),Z1843,(R u52 (R u51 Z2652 51) 52),Z3722⟩⟩,⟨⟨⟨Z512,Z4044,Z512,Z512⟩,(R Z1346 u59 59),(R (R Z2063 u72 72) u112 112),(R u51 Z2819 51)⟩,⟨⟨Z739,Z4138,Z739,Z739⟩,Z1512,(R u48 Z2235 48),(R (R Z3207 u122 122) u125 125)⟩,⟨Z989,Z1693,(R Z2431 u112 112),Z3505⟩,⟨(R u71 Z1150 71),Z1883,Z2713,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3860,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1216,(R u70 Z1941 70),Z2755⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,Z1405,Z2112,(R u52 Z2865 52)⟩,⟨(R u65 Z835 65),(R u32 Z1544 32),Z2309,Z3295⟩,⟨Z1035,(R Z1744 u66 66),(R u121 Z2522 121),Z3593⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3882,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1257 121),(R u7 Z1976 7),Z2783⟩,⟨⟨(R u70 Z664 70),Z4089,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R Z2164 u122 122),(R Z2911 u116 116)⟩,⟨Z882,(R Z1585 u96 96),(R Z2376 u112 112),Z3337⟩,⟨(R u6 Z1073 6),Z1801,(R (R Z2593 u116 116) u122 122),Z3666⟩⟩,⟨⟨⟨Z454,(R (R Z4029 u12 12) u76 76),Z454,Z454⟩,Z1306,(R u48 Z2016 48),Z2803⟩,⟨⟨(R u7 Z701 7),Z4121,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1485 32),(R Z2217 u123 123),Z3158⟩,⟨Z935,(R u1 Z1656 1),Z2396,Z3413⟩,⟨(R u7 Z1113 7),(R Z1849 u116 116),(R u52 (R u51 Z2656 51) 52),Z3739⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z4048,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,Z1360,(R u57 Z2072 57),(R u51 Z2824 51)⟩,⟨⟨(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),Z4150,(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112)⟩,Z1517,Z2252,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z999 u116 116),Z1704,(R u48 Z2453 48),Z3524⟩,⟨(R u71 Z1156 71),Z1890,Z2727,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441057 ok2441057)
