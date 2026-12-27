import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249067257) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 16912539772) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810925) (lf 68725718556749)) (node (node (lf 647215) (lf 3408169) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 123157382692916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1153025970829394080) (lf 141302345474257)) (node (node (lf 30238650343447) (lf 3440987) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672361) (lf 1917040) (lf 62125695672361) (lf 62125695672361)) (lf 120410416439491) (lf 131407546245291)) (node (node (lf 12684861595) (lf 1106053) (lf 12684861595) (lf 12684861595)) (lf 855785096552530086) (lf 5704933395) (lf 1007715))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 14630920282) (lf 30239724216359) (lf 30239724216359)) (lf 16980091053) (lf 139103322218701)) (node (node (lf 663569) (lf 3473717) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 136351656640566) (lf 129204361715875) (lf 129204361715875)) (lf 15235342531) (lf 15504007331)) (node (node (lf 1677910037) (lf 3424613) (lf 1677910037) (lf 1677910037)) (lf 3691405331) (lf 7315497029) (lf 62129722662957)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 11511308765289750364184) (lf 14765695124) (lf 16712007864))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 17046839422) (lf 127005338427555) (lf 127005338427555)) (lf 12819325103) (lf 69825364451407)) (node (node (lf 10403094675) (lf 3309885) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 126458065109076) (lf 11611234469) (lf 11611234469)) (lf 1630403) (lf 13208337187768711561254)) (node (node (lf 828750302635278472) (lf 3457393) (lf 828750302635278472) (lf 828750302635278472)) (lf 33538930286629) (lf 6376005711) (lf 62129856897103)) (node (node (lf 10805829789) (lf 17046683653) (lf 10805829789) (lf 10805829789)) (lf 136901614280857) (lf 189124053729304) (lf 14020088513050138345532))) (node (node (node (lf 1417361) (lf 3162395) (lf 1417361) (lf 1417361)) (node (lf 89464347790445215167578120) (lf 100066832859176) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12819341497) (lf 140202699612319)) (node (node (lf 86321931657363) (lf 3244363) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 15705309280) (lf 4228243495) (lf 4228243495)) (lf 15638077577) (lf 66527500755045)) (node (node (lf 120409073901723) (lf 3391869) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 16040714439) (lf 1144045712696983726)) (node (node (lf 6644097059) (lf 14228185172) (lf 6644097059) (lf 6644097059)) (lf 103916399583387) (lf 999920078253801626) (lf 1720444884832075838)))) (node (node (node (node (lf 548871) (lf 17249050849) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 10201735192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12685107381) (lf 123709890978005)) (node (node (lf 1695889) (lf 3162411) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 12080513076) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 9445746397716005126304)) (node (node (lf 100615582834835) (lf 3342685) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318524526761) (lf 16643981424) (lf 97318524526761) (lf 97318524526761)) (lf 981897982156300482) (lf 131407411962059)) (node (node (lf 14832378013) (lf 10200743941) (lf 14832378013) (lf 14832378013)) (lf 855784546461073558) (lf 1744981) (lf 811059))) (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 1187940) (lf 56628540137507) (lf 56628540137507)) (lf 9298010295745849426076) (lf 9298167940976811344076)) (node (node (lf 1712273) (lf 3408183) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505150531) (lf 59930430972003)) (node (node (lf 3825410069) (lf 3408231) (lf 3825410069) (lf 3825410069)) (lf 12550840499) (lf 14832738507) (lf 68726792429613)) (node (node (lf 10805829783) (lf 819205) (lf 10805829783) (lf 10805829783)) (lf 136901614297269) (lf 14966907031) (lf 8389615707))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 102264782405656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819292319) (lf 123710025195727)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 138552693194836) (lf 12685025453) (lf 12685025453)) (lf 1892551) (lf 128108608643239)) (node (node (lf 50031738724379) (lf 3424627) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782356) (lf 6375989319) (lf 69826438291535)) (node (node (lf 10805813401) (lf 1187975) (lf 10805813401) (lf 10805813401)) (lf 136901614182553) (lf 52232909905947) (lf 141304224522429))) (node (node (node (lf 1679493) (lf 3178785) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 123156577386536) (lf 97318121824421) (lf 97318121824421)) (lf 17248542905) (lf 1843297)) (node (node (lf 117108525670547) (lf 3211601) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (lf 127556637982856) (lf 66527500754985)) (node (node (lf 981886983952629915) (lf 3506557) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638441930775) (lf 53331750412365) (lf 62129856946281)) (node (node (lf 11476967587) (lf 15033491552) (lf 11476967587) (lf 11476967587)) (lf 102816351084699) (lf 53332555817045) (lf 141304358887615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 12080783412) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665325) (lf 121510733455565)) (node (node (lf 1433759) (lf 3309867) (lf 1433759) (lf 1433759)) (node (lf 1342097980676988962) (lf 102266795671606) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5033746499) (lf 6913040483)) (node (node (lf 12282175639) (lf 3473761) (lf 12282175639) (lf 12282175639)) (node (lf 797232803100295312) (lf 139654620758136) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436448843) (lf 1071986469458690250)) (node (node (lf 8117414157133615939732) (lf 12080021509) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136309) (lf 51132995624981) (lf 1851570))) (node (node (node (lf 1122437) (lf 3293449) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 1917073) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705591) (lf 9298154428528259072156)) (node (node (lf 3422724115) (lf 3178809) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 15704997946) (lf 7315234859) (lf 7315234859)) (lf 11953940561512599404548) (lf 13134550210374361710628)) (node (node (lf 101715094462613) (lf 3309933) (lf 101715094462613) (lf 101715094462613)) (lf 12282388643) (lf 15906513101) (lf 138554371817676)) (node (node (lf 12819095707) (lf 1916933) (lf 12819095707) (lf 12819095707)) (lf 101717107875993) (lf 1622166) (lf 8255135803))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 10201366552) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 17114603743)) (node (node (lf 46730922074131) (lf 3227973) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 126458467762266) (lf 15906349229) (lf 15906349229)) (lf 15503843527) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 3424633) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973740181) (lf 14027448523) (lf 140203773485287)) (node (node (lf 8264866511433774596240) (lf 11275395112) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638576115739) (lf 104576584816600607743361050) (lf 140754468700348))) (node (node (node (lf 918828892453732484) (lf 3522851) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 11275206696) (lf 128104984289447) (lf 128104984289447)) (lf 17248526513) (lf 6510321745)) (node (node (lf 117110136316053) (lf 3375445) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 16643981412) (lf 12819226795) (lf 12819226795)) (lf 50032947060803) (lf 66528037642281)) (node (node (lf 6241361947) (lf 3408255) (lf 6241361947) (lf 6241361947)) (lf 11437260579666835947542) (lf 12396716465226540220432) (lf 62129856716849)) (node (node (lf 15235080355) (lf 15436144742) (lf 15235080355) (lf 15235080355)) (lf 846779546229620890) (lf 68725718605909) (lf 140754603065534)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 12483436602) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100906021021) (lf 139103053766813)) (node (node (lf 1187857) (lf 3309873) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 12214632502) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 6913024035)) (node (node (lf 12282224791) (lf 3309923) (lf 12282224791) (lf 12282224791)) (lf 3557187619) (lf 5436448837) (lf 1071985919098699946)) (node (node (lf 6375612447) (lf 12482723845) (lf 6375612447) (lf 6375612447)) (lf 31339638497305) (lf 5704818709) (lf 141303956185273))) (node (node (node (lf 73735) (lf 3260685) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 16644186232) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672799) (lf 69825498701915)) (node (node (lf 3422773267) (lf 3522875) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 139650460008506) (lf 4094009381) (lf 4094009381)) (lf 14295867589) (lf 61029942616103)) (node (node (lf 101715094446217) (lf 3342703) (lf 101715094446217) (lf 101715094446217)) (lf 6863008549520194945170) (lf 8707854109071898132676) (lf 1135037413930401964)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 12416622745) (lf 6510256153) (lf 68726792364093))) (node (node (node (lf 630813) (lf 3211543) (lf 630813) (lf 630813)) (node (lf 31339370061861) (lf 136349643374616) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866527) (lf 14967070927)) (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 138553095848026) (lf 4228259887) (lf 4228259887)) (lf 15638077639) (lf 1071984270166769830)) (node (node (lf 120407060603027) (lf 3539321) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571364) (lf 13893198023) (lf 140203773485231)) (node (node (lf 3422855203) (lf 12214919222) (lf 3422855203) (lf 3422855203)) (lf 94905178124557991190806554) (lf 121510733373595) (lf 2089087))) (node (node (node (lf 253959) (lf 3227943) (lf 253959) (lf 253959)) (node (lf 101716168319113) (lf 100067638165556) (lf 101716168319113) (lf 101716168319113)) (lf 17248428193) (lf 141302345490653)) (node (node (lf 7822230220957683957892) (lf 3277145) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 15435956326) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 16712016041)) (node (node (lf 6241361941) (lf 3539327) (lf 6241361941) (lf 6241361941)) (lf 101717107957911) (lf 15101206733) (lf 13577312605488510992432)) (node (node (lf 1351717) (lf 1106032) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 68725987057749) (lf 141304359002361))))) (node (node (node (node (node (lf 286725) (lf 17249067233) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 17046683655) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810909) (lf 68725718556701)) (node (node (lf 9961593105864873607174) (lf 3424553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 12080414772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1153025970560958624) (lf 1153045214564942032)) (node (node (lf 10256524826167014998022) (lf 3490139) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11215841098488869093392) (lf 16644915320) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129206509461699) (lf 130307900334283)) (node (node (lf 14832345243) (lf 1187845) (lf 14832345243) (lf 14832345243)) (lf 855785096552530070) (lf 6107586627) (lf 1007699))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 15033171985) (lf 56628003282983) (lf 56628003282983)) (lf 16980091037) (lf 139103322218653)) (node (node (lf 1187977) (lf 3506485) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 138550679928886) (lf 129205167055019) (lf 129205167055019)) (lf 15235375299) (lf 15772442819)) (node (node (lf 3825410071) (lf 3457381) (lf 3825410071) (lf 3825410071)) (lf 3959840803) (lf 7315628109) (lf 68727060930637)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 12416639157) (lf 14295793812) (lf 140754200363192))) (node (node (node (lf 1237127) (lf 3244303) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 92369177608216) (lf 127005875298467) (lf 127005875298467)) (lf 12819325087) (lf 69825364451359)) (node (node (lf 12013707411) (lf 3162431) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 15705210964) (lf 12684992683) (lf 12684992683)) (lf 15503777987) (lf 13208364209916567142438)) (node (node (lf 828750302635262088) (lf 3482023) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339638464533) (lf 7449747535) (lf 62129856897071)) (node (node (lf 10805829785) (lf 17046741118) (lf 10805829785) (lf 10805829785)) (lf 12416524441) (lf 1794139) (lf 1711436585126035516))) (node (node (node (lf 1679505) (lf 3195163) (lf 1679505) (lf 1679505)) (node (lf 89464347826474012186542088) (lf 102265856147496) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12819341473) (lf 17114587343)) (node (node (lf 99516071190675) (lf 3342667) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 15033303136) (lf 7449468967) (lf 7449468967)) (lf 127557309087940) (lf 57731273498665)) (node (node (lf 120409073868947) (lf 3416479) (lf 120409073868947) (lf 120409073868947)) (lf 1499191) (lf 16040845519) (lf 1076488969238724782)) (node (node (lf 6644129827) (lf 14630469639) (lf 6644129827) (lf 6644129827)) (lf 105015911276715) (lf 120960977551514) (lf 1720444884831944766)))) (node (node (node (node (lf 286739) (lf 17249018081) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 11274616849) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685107373) (lf 123709890977997)) (node (node (lf 1302663) (lf 3195179) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 136351522422836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 1153045214564843680)) (node (node (lf 10268893331) (lf 3211615) (lf 10268893331) (lf 10268893331)) (node (lf 11879702701) (lf 16912449648) (lf 11879702701) (lf 11879702701)) (lf 1053955576194228418) (lf 131407411962027)) (node (node (lf 12684861589) (lf 10201636888) (lf 12684861589) (lf 12684861589)) (lf 1515577) (lf 5704933445) (lf 679987))) (node (node (node (lf 172037) (lf 3178761) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 15435874321) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 8265136760400524181660)) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 59930162520101)) (node (node (lf 84626873552489231146975240) (lf 3424615) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12148170915) (lf 15906480331) (lf 13429734148748914294828)) (node (node (lf 12819112095) (lf 1089636) (lf 12819112095) (lf 12819112095)) (lf 12416639145) (lf 1818822) (lf 8389615675))) (node (node (node (lf 9739988966106397196292) (lf 3358995) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322021408760414342) (lf 116558433779736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 17114325175) (lf 140202833862875)) (node (node (lf 801725406134829203) (lf 3547567) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906250925) (lf 139652204838996) (lf 15906250925) (lf 15906250925)) (lf 13893165251) (lf 131407277777095)) (node (node (lf 50031738740763) (lf 3252619) (lf 50031738740763) (lf 50031738740763)) (lf 11363446580124630417428) (lf 7449731143) (lf 69826438291503)) (node (node (lf 123705863938201) (lf 10200743943) (lf 123705863938201) (lf 123705863938201)) (lf 1531963) (lf 104576584825608357357961290) (lf 139104127525053))) (node (node (node (lf 1417373) (lf 3211553) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 11275108392) (lf 92919941079177) (lf 92919941079177)) (lf 17248542897) (lf 6510338141)) (node (node (lf 117110136283283) (lf 3342673) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 15435874404) (lf 12819243183) (lf 12819243183)) (lf 127557309087880) (lf 66528037642341)) (node (node (lf 1286173) (lf 3539325) (lf 1286173) (lf 1286173)) (lf 34638307680295) (lf 62128917192783) (lf 62129856946257)) (node (node (lf 15235063971) (lf 819207) (lf 15235063971) (lf 15235063971)) (lf 855787295844221098) (lf 53332555817037) (lf 141304358756543)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 12214255633) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 139103053766869)) (node (node (lf 1695903) (lf 3178801) (lf 1695903) (lf 1695903)) (node (lf 1342104577880981547) (lf 116560447045686) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 5570617411) (lf 6778806339)) (node (node (lf 100615985488019) (lf 3490145) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (lf 5167996997) (lf 1071986469458690218)) (node (node (lf 1302559) (lf 12080685108) (lf 1302559) (lf 1302559)) (lf 31339772715033) (lf 46734814781461) (lf 2039929))) (node (node (node (lf 1220741) (lf 3178765) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 917521) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705583) (lf 9298167940976408625308)) (node (node (lf 5570207763) (lf 3359035) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 12483166266) (lf 3288703013) (lf 3288703013)) (lf 13758931139) (lf 13134568226422339960868)) (node (node (lf 88520954929289) (lf 3162479) (lf 88520954929289) (lf 88520954929289)) (lf 12282388627) (lf 14832738501) (lf 138554371817644)) (node (node (lf 14966579355) (lf 1917061) (lf 14966579355) (lf 14966579355)) (lf 136901614297257) (lf 14899789974) (lf 2072701))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 126454038577176) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 15101321375)) (node (node (lf 29139004465171) (lf 3293509) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 15705260122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027382981) (lf 1071984270166999238)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (lf 103915996995733) (lf 14027448519) (lf 131407411994831)) (node (node (lf 1335331) (lf 12080021511) (lf 1335331) (lf 1335331)) (lf 94905178124558541550665770) (lf 104576584825607806998102042) (lf 1153060608667254972))) (node (node (node (lf 253969) (lf 3227941) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 136350717116456) (lf 128105521160359) (lf 128105521160359)) (lf 17248526497) (lf 6510321697)) (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 16912449636) (lf 16040452267) (lf 16040452267)) (lf 50033081278531) (lf 16712016103)) (node (node (lf 2214830101) (lf 3441023) (lf 2214830101) (lf 2214830101)) (lf 11437233557518980268054) (lf 14027448525) (lf 62129722695761)) (node (node (lf 12013887651) (lf 1916935) (lf 12013887651) (lf 12013887651)) (lf 855786745484361882) (lf 68725718605901) (lf 140754602934462)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 14227767313) (lf 1368103) (lf 1368103)) (lf 12685058221) (lf 123709890928845)) (node (node (lf 139273) (lf 3375413) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 126456051843126) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 13060754226330580041762)) (node (node (lf 6715326495144419672198) (lf 3342691) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187603) (lf 6241787981) (lf 1941613)) (node (node (lf 2080595991) (lf 12483338298) (lf 2080595991) (lf 2080595991)) (lf 66524279119913) (lf 12544200348022960848916) (lf 17181909224))) (node (node (node (lf 188423) (lf 3293453) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 16912449553) (lf 127005338443943) (lf 127005338443943)) (lf 11732412989545260630046) (lf 53332690034719)) (node (node (lf 5570256915) (lf 3178813) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 119860995244116) (lf 7315234853) (lf 7315234853)) (lf 954875284410613892) (lf 61029808365607)) (node (node (lf 720660063086346376) (lf 3375473) (lf 720660063086346376) (lf 720660063086346376)) (lf 1482805) (lf 1695823) (lf 138554371571884)) (node (node (lf 8191210140627843104918) (lf 16644087928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16711622837) (lf 8120868889) (lf 1711436586065690716))) (node (node (node (lf 630829) (lf 3227927) (lf 630829) (lf 630829)) (node (lf 57728185999397) (lf 138548666662936) (lf 57728185999397) (lf 57728185999397)) (lf 140200551833775) (lf 17114587355)) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 139652607492186) (lf 7449485359) (lf 7449485359)) (lf 15637995657) (lf 1071983720075411622)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571348) (lf 14966972619) (lf 140203773452495)) (node (node (lf 6644080675) (lf 12482723847) (lf 6644080675) (lf 6644080675)) (lf 105016045559979) (lf 122610245001371) (lf 69827243663423))) (node (node (node (lf 647175) (lf 3309863) (lf 647175) (lf 647175)) (node (lf 128104447385737) (lf 102266661453876) (lf 128104447385737) (lf 128104447385737)) (lf 855787295642878112) (lf 141302345490641)) (node (node (lf 7822230220957885309060) (lf 3342681) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 136355080093864)) (node (node (lf 6241624093) (lf 57349) (lf 6241624093) (lf 6241624093)) (lf 105015642841239) (lf 1008921229322190992) (lf 13577312605488510795824)) (node (node (lf 29139809902627) (lf 16643981319) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860085) (lf 53332555767837) (lf 141304359002337))))) (node (node (node (node (node (lf 155655) (lf 141304224751841) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 17046757502) (lf 55528894308389) (lf 55528894308389)) (lf 11658617006051033448476) (lf 105180088500219139439820828)) (node (node (lf 1302673) (lf 3457321) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 126455917625396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1153024871049330848) (lf 1013431976714698912)) (node (node (lf 10256632912558071889926) (lf 3195229) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11216124826914795126800) (lf 16913350780) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129207314800843) (lf 130307900334251)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 828762948696850582) (lf 6107586579) (lf 1007667))) (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 15033573472) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971885) (lf 139103053717709)) (node (node (lf 1319057) (lf 3522869) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 139650191573046) (lf 129205167022243) (lf 129205167022243)) (lf 1017924579749298371) (lf 15772442787)) (node (node (lf 2214797333) (lf 3539301) (lf 2214797333) (lf 2214797333)) (lf 3959840787) (lf 14027432139) (lf 68727060930605)) (node (node (lf 6375858207) (lf 15033171973) (lf 6375858207) (lf 6375858207)) (lf 101717107974313) (lf 120960574849172) (lf 140754200363192))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (lf 17114325179) (lf 12913153249393756454942)) (node (node (lf 10403111059) (lf 3211583) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 14227996756) (lf 15906218155) (lf 15906218155)) (lf 1695943) (lf 131407277777123)) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (lf 33538661720085) (lf 5302214727) (lf 69826572574799)) (node (node (lf 123705863954585) (lf 139271) (lf 123705863954585) (lf 123705863954585)) (lf 16711622825) (lf 52233044189211) (lf 141304224653533))) (node (node (node (lf 1286277) (lf 3244315) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582280) (lf 116559507521576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 17248542909) (lf 17114587295)) (node (node (lf 117108257235091) (lf 3457359) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 136354475212896) (lf 7449600047) (lf 7449600047)) (lf 114362498449544) (lf 66528037642343)) (node (node (lf 837756402579759250) (lf 3441021) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772796967) (lf 8781650092566125297862) (lf 1144045712696787118)) (node (node (lf 87650737709102135901454371) (lf 14630838362) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911276699) (lf 122060489179290) (lf 1720444884026638398)))) (node (node (node (node (lf 548883) (lf 1157564759124410592) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 11275477032) (lf 95119098552483) (lf 95119098552483)) (lf 12685107357) (lf 139103322218715)) (node (node (lf 1433735) (lf 3244331) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (lf 5570601027) (lf 1153045214430625952)) (node (node (lf 100615985504407) (lf 3318163) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702697) (lf 17046683760) (lf 11879702697) (lf 11879702697)) (lf 1053962173398221003) (lf 131407411765419)) (node (node (lf 14832345237) (lf 11274616837) (lf 14832345237) (lf 14832345237)) (lf 31339772813353) (lf 5704933397) (lf 1666398938913718322))) (node (node (node (lf 303109) (lf 3211529) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 15436226662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148527) (lf 9298167940976811344028)) (node (node (lf 1543675923) (lf 3473719) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 12483067962) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 13134568226422340206660)) (node (node (lf 88520954929301) (lf 3457383) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 14027432133) (lf 139104127639757)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 12416639129) (lf 14899789974) (lf 8523833435))) (node (node (node (lf 11342651529) (lf 3490067) (lf 11342651529) (lf 11342651529)) (node (lf 8486322024707362447494) (lf 119856968712216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 17114325167) (lf 123710025195679)) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 123159932829786) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 131407277777063)) (node (node (lf 50031738707987) (lf 3375481) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 7449862223) (lf 13503521126143398363182)) (node (node (lf 15100813469) (lf 10201653272) (lf 15100813469) (lf 15100813469)) (lf 34638710399003) (lf 104576584825608357357961242) (lf 140754468831452))) (node (node (node (lf 1679517) (lf 3277089) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 126455112319016) (lf 128104447402149) (lf 128104447402149)) (lf 17248542881) (lf 53332690051153)) (node (node (lf 99516339658901) (lf 3227987) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 1917028) (lf 16040468655) (lf 16040468655)) (lf 127557309071496) (lf 62129454227497)) (node (node (lf 1946378261) (lf 3359103) (lf 1946378261) (lf 1946378261)) (lf 34638307581975) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 11476983971) (lf 1106020) (lf 11476983971) (lf 11476983971)) (lf 855787295844221082) (lf 68725987057755) (lf 140203773386943)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 774711505958748292) (lf 12215001142) (lf 774711505958748292) (lf 774711505958748292)) (lf 139100906021045) (lf 121510733455517)) (node (node (lf 1695919) (lf 3211569) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 119858981978166) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 6778806307)) (node (node (lf 10671546515) (lf 3514795) (lf 10671546515) (lf 10671546515)) (lf 3691421747) (lf 6241755211) (lf 1071986469458493610)) (node (node (lf 2214846487) (lf 12214255621) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 6241820741) (lf 8121032761))) (node (node (node (lf 1351813) (lf 3195149) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 1187952) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705567) (lf 1826911)) (node (node (lf 1812127763) (lf 3391803) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 136351925076026) (lf 4094042157) (lf 4094042157)) (lf 14295802051) (lf 1892455)) (node (node (lf 101715094462601) (lf 3285391) (lf 101715094462601) (lf 101715094462601)) (lf 12550824099) (lf 15906480325) (lf 130307833036972)) (node (node (lf 12819095703) (lf 917509) (lf 12819095703) (lf 12819095703)) (lf 136901614297241) (lf 14899789974) (lf 68727732019261))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (node (lf 57727112241189) (lf 15704719384) (lf 57727112241189) (lf 57727112241189)) (lf 140200551866551) (lf 140202833862863)) (node (node (lf 46732801122323) (lf 3162439) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 14630649946) (lf 1433647) (lf 1433647)) (lf 15637995717) (lf 1071984270166999206)) (node (node (lf 120407194837147) (lf 3473785) (lf 120407194837147) (lf 120407194837147)) (lf 99517816152213) (lf 14966989007) (lf 131407411994799)) (node (node (lf 2617548835) (lf 12080701492) (lf 2617548835) (lf 2617548835)) (lf 94905178124558541550665754) (lf 122610379350219) (lf 139104060407996))) (node (node (node (lf 385041) (lf 3309861) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 138549740404776) (lf 97318121808009) (lf 97318121808009)) (lf 17248493745) (lf 12986944728738600452128)) (node (node (lf 6641530511650192507012) (lf 3424597) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 17046683748) (lf 12819226791) (lf 12819226791)) (lf 1486230763086635074) (lf 136904835915945)) (node (node (lf 4093911069) (lf 3473791) (lf 4093911069) (lf 4093911069)) (lf 11437260579666835849238) (lf 123709085573325) (lf 62129722499121)) (node (node (lf 15235113123) (lf 1917063) (lf 15235113123) (lf 15235113123)) (lf 1548349) (lf 68725718605853) (lf 1153061708313116862)))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 14228267092) (lf 30239321546787) (lf 30239321546787)) (lf 12685058205) (lf 139103322218709)) (node (node (lf 270353) (lf 3391797) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 15704965174) (lf 129205167038635) (lf 129205167038635)) (lf 15235326147) (lf 15772475619)) (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 7315529805) (lf 68727060930661)) (node (node (lf 4228112411) (lf 14227767301) (lf 4228112411) (lf 4228112411)) (lf 66524279119897) (lf 121510330671253) (lf 140754200363192))) (node (node (node (lf 319495) (lf 3326221) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 16912621692) (lf 127005875314855) (lf 127005875314855)) (lf 11732696719070832476190) (lf 69825498701903)) (node (node (lf 82814444134824463330082835) (lf 3195197) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 123159530176596) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 13208364209916567371846)) (node (node (lf 828750302635278484) (lf 3408241) (lf 828750302635278484) (lf 828750302635278484)) (lf 31339638579237) (lf 5436465227) (lf 1957999)) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 8120967193) (lf 1711436586065690684))) (node (node (node (lf 9887797121271134814212) (lf 3277079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 139648178307096) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833759) (lf 14967070879)) (node (node (lf 83417800140907063963435012) (lf 3162443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 15033204832) (lf 4228243499) (lf 4228243499)) (lf 15638077637) (lf 1908841)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (lf 828761849185206420) (lf 16040714443) (lf 140203773452463)) (node (node (lf 2886000675) (lf 12483354682) (lf 2886000675) (lf 2886000675)) (lf 103916399648939) (lf 122060556427466) (lf 69826438225983))) (node (node (node (lf 385055) (lf 3326247) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 116560312827956) (lf 128105521225897) (lf 128105521225897)) (lf 1153025970829459632) (lf 123710025113761)) (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 131407546245347)) (node (node (lf 10805813403) (lf 1105925) (lf 10805813403) (lf 10805813403)) (lf 100617327796375) (lf 6107603027) (lf 13577312605488242360368)) (node (node (lf 55528088969251) (lf 16644104312) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860077) (lf 68725987057741) (lf 17249067261))))) (node (node (node (node (node (lf 286727) (lf 17249050873) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 10200743953) (lf 55528894341157) (lf 55528894341157)) (lf 11658900734477227884572) (lf 105181121517887267174711324)) (node (node (lf 1433745) (lf 3522857) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 15704948788) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 1153045214564941984)) (node (node (lf 87421443301523) (lf 3277149) (lf 87421443301523) (lf 87421443301523)) (node (lf 11216124826914660876304) (lf 17047568510) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 129207314768067) (lf 130307900137643)) (node (node (lf 12684894365) (lf 1187973) (lf 12684894365) (lf 12684894365)) (lf 855785096552431766) (lf 12470404363979179180050) (lf 811091))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 819217) (lf 56628003266595) (lf 56628003266595)) (lf 139100905971869) (lf 139103053717661)) (node (node (lf 1450129) (lf 3359031) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 1053968771877191842)) (node (node (lf 1677893641) (lf 3359079) (lf 1677893641) (lf 1677893641)) (lf 12282405043) (lf 13758980293) (lf 68726792429645)) (node (node (lf 10805829787) (lf 15033475168) (lf 10805829787) (lf 10805829787)) (lf 101717107974297) (lf 120960574849172) (lf 8523849851))) (node (node (node (lf 1630343) (lf 3293455) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 100065759117336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819292335) (lf 15101321435)) (node (node (lf 12013723795) (lf 3277119) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 136353669906516) (lf 11879686309) (lf 11879686309)) (lf 15503843527) (lf 128108608643271)) (node (node (lf 32437539397651) (lf 3391859) (lf 32437539397651) (lf 32437539397651)) (lf 11363464596172608782372) (lf 7449731147) (lf 69826572574767)) (node (node (lf 15100813471) (lf 1187847) (lf 15100813471) (lf 15100813471)) (lf 16711622809) (lf 51133398278171) (lf 141304224653501))) (node (node (node (lf 1417349) (lf 3277083) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678565896) (lf 119858042454056) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12819308705) (lf 9371954918371161129118)) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 138553498501216) (lf 11879702699) (lf 11879702699)) (lf 1044949476048404616) (lf 62129454243881)) (node (node (lf 981871590655615122) (lf 3473789) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638441930791) (lf 1712209) (lf 1144045712428351662)) (node (node (lf 11208532131) (lf 15033171975) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 1810525) (lf 141304358887647)))) (node (node (node (node (lf 548899) (lf 3162371) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 12080021521) (lf 99517145063587) (lf 99517145063587)) (lf 16980091067) (lf 123709890977949)) (node (node (lf 1695879) (lf 3260715) (lf 1695879) (lf 1695879)) (node (lf 32438613270563) (lf 139650057355316) (lf 32438613270563) (lf 32438613270563)) (lf 6644342851) (lf 1859683)) (node (node (lf 10671562903) (lf 3342687) (lf 10671562903) (lf 10671562903)) (node (lf 11879686313) (lf 138555109113976) (lf 11879686313) (lf 11879686313)) (lf 1679437) (lf 129207851638955)) (node (node (lf 14832607389) (lf 11275378728) (lf 14832607389) (lf 14832607389)) (lf 31339772813337) (lf 51132995625029) (lf 1859763))) (node (node (node (lf 565253) (lf 3227913) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 1916945) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148511) (lf 9298167940976811278492)) (node (node (lf 1812111379) (lf 3522871) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 126456320278586) (lf 4094009387) (lf 4094009387)) (lf 11953868503918561476612) (lf 13134568226422340206628)) (node (node (lf 84122774184073) (lf 3539303) (lf 84122774184073) (lf 84122774184073)) (lf 12550856883) (lf 14832771277) (lf 139104127639725)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 16711622839) (lf 1818774) (lf 8523833403))) (node (node (node (lf 6198790635083801870468) (lf 3522835) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 123155503644696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 17114325151) (lf 15101321423)) (node (node (lf 29138736029715) (lf 3195205) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 14630551642) (lf 15906218149) (lf 15906218149)) (lf 15503777987) (lf 131407143526567)) (node (node (lf 10404224882845128286226) (lf 3408249) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608667668) (lf 100949364644900102929465414) (lf 13503584176538181550126)) (node (node (lf 15100813465) (lf 11274616839) (lf 15100813465) (lf 15100813465)) (lf 67624193466427) (lf 104576584825608357357895706) (lf 140754468831420))) (node (node (node (lf 1679533) (lf 3391779) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 15704850472) (lf 97318121824393) (lf 97318121824393)) (lf 17248526521) (lf 6510338129)) (node (node (lf 117108525703317) (lf 3277139) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 917604) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 66527500738601)) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (lf 11437260579666835947558) (lf 12396644407632502292496) (lf 62129856913489)) (node (node (lf 12013854883) (lf 15435874311) (lf 12013854883) (lf 12013854883)) (lf 855787295844155546) (lf 53332555816989) (lf 140754603065566)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 810740302977712260) (lf 12482723857) (lf 810740302977712260) (lf 810740302977712260)) (lf 139100906021037) (lf 139103053766861)) (node (node (lf 927837191354318982) (lf 3244337) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 123157516910646) (lf 129204361732267) (lf 129204361732267)) (lf 6644392003) (lf 6913024067)) (node (node (lf 12282159251) (lf 3195235) (lf 12282159251) (lf 12282159251)) (lf 3959857203) (lf 7315497035) (lf 1062978719843958954)) (node (node (lf 4228128799) (lf 12214902838) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 6241820693) (lf 206716307046456))) (node (node (node (lf 1613957) (lf 3244301) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 16643981329) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672815) (lf 53332690034767)) (node (node (lf 5570224147) (lf 3440955) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 61029942616163)) (node (node (lf 88520954912905) (lf 3309935) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 15906611405) (lf 1135037413930401964)) (node (node (lf 14966579351) (lf 1089648) (lf 14966579351) (lf 14966579351)) (lf 12416622761) (lf 8120967253) (lf 68727731888189))) (node (node (node (lf 368669) (lf 3162391) (lf 368669) (lf 368669)) (node (lf 31339370061863) (lf 10201464856) (lf 31339370061863) (lf 31339370061863)) (lf 140200551866543) (lf 140202833862815)) (node (node (lf 29139004497941) (lf 3211591) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (lf 13356277897) (lf 1044962122311188646)) (node (node (lf 102814874558611) (lf 3506553) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 16040730831) (lf 140203773485263)) (node (node (lf 2885984291) (lf 12214255623) (lf 2885984291) (lf 2885984291)) (lf 94905178115550791936065562) (lf 122610379350171) (lf 1153060608667254972))) (node (node (node (lf 647185) (lf 3211559) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 139649252048936) (lf 128104984289445) (lf 128104984289445)) (lf 17248493729) (lf 123710025212113)) (node (node (lf 7822122132367603810436) (lf 3178841) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 15705358438) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 15638257833)) (node (node (lf 4093878293) (lf 3506559) (lf 4093878293) (lf 4093878293)) (lf 11437260579116744491030) (lf 15101206735) (lf 13577312605488510992464)) (node (node (lf 8338730055520019054755) (lf 917511) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504365) (lf 53332555767885) (lf 140203706269886)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 14630469649) (lf 56627600613411) (lf 56627600613411)) (lf 16980091061) (lf 123709890928797)) (node (node (lf 401425) (lf 3424565) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 12214730806) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 15504007363)) (node (node (lf 13745439023113) (lf 3391845) (lf 13745439023113) (lf 13745439023113)) (lf 3691405347) (lf 6241755205) (lf 62129722662989)) (node (node (lf 6375596059) (lf 14228168788) (lf 6375596059) (lf 6375596059)) (lf 66524279021593) (lf 14765695172) (lf 17181909176))) (node (node (node (lf 581639) (lf 3162383) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 17046683665) (lf 100617059360931) (lf 100617059360931)) (lf 12819325111) (lf 69825498701855)) (node (node (lf 10134659219) (lf 3277117) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 14227898452) (lf 11879686315) (lf 11879686315)) (lf 1468216364241534982) (lf 13208364209916567371814)) (node (node (lf 828746454143238280) (lf 3441009) (lf 828746454143238280) (lf 828746454143238280)) (lf 33538661834789) (lf 5436465223) (lf 69826572574823)) (node (node (lf 10625473221738958618640) (lf 16912523388) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136901614280873) (lf 189122443116568) (lf 1711436586065559612))) (node (node (node (lf 1286289) (lf 3490073) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582308) (lf 98967321215016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371806279240076607646) (lf 140202699612367)) (node (node (lf 83418980732527781374738436) (lf 3195211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 126458870415456) (lf 7449468971) (lf 7449468971)) (lf 15637979273) (lf 62129454243941)) (node (node (lf 120407194820755) (lf 3375485) (lf 120407194820755) (lf 120407194820755)) (lf 846776247694688404) (lf 14966972615) (lf 1144045712696983758)) (node (node (lf 3422871587) (lf 14227767303) (lf 3422871587) (lf 3422871587)) (lf 103916399648923) (lf 122060556427418) (lf 1720444884832075870))) (node (node (node (lf 647199) (lf 3375401) (lf 647199) (lf 647199)) (node (lf 128104984289417) (lf 119858847760436) (lf 128104984289417) (lf 128104984289417)) (lf 1153025970829459616) (lf 141302345490593)) (node (node (lf 30238247673875) (lf 3391835) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695688745) (lf 139653412798566) (lf 62125695688745) (lf 62125695688745)) (lf 129207314784459) (lf 131407546245323)) (node (node (lf 10537361557) (lf 1089543) (lf 10537361557) (lf 10537361557)) (lf 105015642742935) (lf 5704933443) (lf 13577312604388730732592)) (node (node (lf 55528894275619) (lf 16912449543) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 68725987057693) (lf 141304358969569))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5c1fd8346977b0c541c6822506961b045ddc89b177325bc4934bb78d221aba5dac7230e4a01725d2c52917492ebe2b08bae97671d742b0809697630a9438c4baf85f2025a5d6c6a100492eae28382a500492ea629582c500e1203e4078ae0974f14ac2f14ba58a561f325d1c3df0bbd2e8614a83ee973f116422b8096973b247c5b8c963129d2dbe4a1892c901f2dbc574880f16e21c3438782a3054a28944f489a7171a025c2ac85030ab616d401280c70f212e3622c86650fed2dbe5c68ae716e2203c15182a5053a28944f489a70f5a2dbc56685070a0a13fc012809700e2058c19b861917352e365b8880f05460a9414e8a2513d2269c3d387a915d22b34283850509fe009404b8071171a058c19b8459031e0fb25cdc3ed0372177a5c6cb71101e0a8c1528a2513d2269c3d387a915d22b342838b8d004a2e660b185de972f110c1f64b9392aa1ab45c8c82512452dde112836e96e3203c151829d144a27a44d38b7116ee2ba43d387ad15ce2b340b0816302b6025c5ac8b4700e21c4430b85630bb92dde5b8880f05460a7451289e9134e2ddc57387a9159a05840b1815b171a2da45ac80710bba2e3e29b871096ef203c5b883e916ee2e3c4078b7107d22e4438587909723203c51289a703060f9c5a382a313d21c445ac87f702ba2e1a5b8cb97101e2ddc5b885e5159a1eb457487a915ce2e445c987c50fdd2e4e5bb8b710bca2b343d68ae90f522e4c5734b97901e2ddc5b885e5159a1eb457487a915ce1c045c9c7fd0f9d2e465c887d50e021fda5c8c3e3171f1f54382879096e32ddc40782a3053a2dc456687ad0f522ba45738b9117262e3c5cb87eb0fa12e5e407829d05462dc456687a915ce2ddc3d68ae917262e563fe87f097271c043f387ce97231e3c38287cf0fd60fb25c7c7110f8a1fc41f1879096e328944f489a70bc62e3457487a715ce2dc430c807096ef203c1518a2513d20f845bb8ae9081e2b9c3d48acd0bca2e36330865f012d2e2e34e87909713204c0084b878cc6025a5c2c6f90f352de636e879a96ab00441038b5496ef203c1f0829d144a269c3d387ad15ce2b3420c8b8496e3185c2f1480f944a269c4078b710f1e0fc45bb8b7915d21e9c3d68ae7159a106420b8b858bc62dfe30b807096f32ddc4078b710f1e0fc41f98a2513d2269c22c845716d2025c38a8b8315ce1ea4566865f0bc92dde4078b710f1e0fc41f98a2513d2269c5b78ae908b2115c04b84f90a0a2dda5b8c80f144a27a44d38b7115d22e145b4871916fe0fc41f78335066e2de40124b7f93d228945b88ae9170a2da438c8713101e269c5c18b7f15ce1ea45668505012e115c5ba83f2970b2dc4574880f144a27a44d3845907de0fcc19a8337004a2dfc38b8b8315ce1ea456686610bc92e0e20c8b4696ff28944d3850709fa2dde56687a915ce106420b807096e3203c51289e9134e1e9c3d68ae7159a2dc42838b6f07e22dd619a833700492dbe3d38ae708322dba5b8c717168e2db630c85e2901f28944f489a7101e06045b8816102c62d645b98b6915d21e9c5b78ae7168e2db25b9c7130e320b44295807096e32dcc407ca2513d2269c4078163018a0cdc0ab815d159a0fac3d687a915d22b9c22b8b47012e2db42ac855b0b692dae25385a2901f28944f489a716b2203c0b0815b16d6009419a83eb16ea1c4c38c8b470a0a2b9c04b87a716ed203e4d389e9159a1eb4574880f004a0cd4425c44507d5203e5bf8167030605fc0b58acd0f522b9c5b88ae5134e27a45ac8145101e0fac5ba8b790e31203e24387850f061e0451189e7134a0cbc19487d5152e2a0438d839115c62b743758b23129a253c41488211096247c35786ad03fe081c25385a5157a12b402e88331022203c00880d5017a03f45c0c4c10b612dfe56687a915ce1eb457489a713d228940a98459036606bc5a383eb16da0cd4012849f0b692dee06685a296e3269c4f48b5916fe0cd41f2802516d62b345bd87ad0f5206cc5748b7115cd2dae51289e9134e05840ad8b5d0a0e2d1c38c8ae70f4e2daa5bfc9a713d22d6451283eb03622dd438987190a562de40128b7b02b614140388097059e2df617a81f696f72b340b387ad0f52060c5748ae70ff21f425bcca2513d2141c2818acd012e1eb45bbc45715d12dd60d88a2513d2269c17c80970eae15745748b6d0f4e1eb45738acd02b62d1a5b9cacd0f52103c5734b718ff21fca5b7ca25134e1e9c3d68ae7159a105c27f807096db28944f489a70e2e1c5435186a5004a058c0ae8acd0f5a2dae5748b698eb21d5c04b4b6790822d9602e8b63902a20d25b0c81101aa2d7e407801096bb1a8c283871696b71c645acc6a30d4a00925abc01116ab0174407895b10652d4e4ad880e96a30dbc5a7c94d169b25bc4534b4b8dd61aba5a4c83f12b6239a5a3c72f0e5a01c25a2c5051687197c2ee4b41865210241f64b258f1e2c9259fc4310fc12cf626485aa967714042524b39845208ac59bc0110106204c4ae8840966b2054599c84101052cc63dd8b2f90462592596c49d09361c42595c3b102812ca608885b0964f1b943cb4b25847a1b5a591c6eb0f2d2c8607585a2963f03c42d14b1d950a1b945444b1b95821b945624b19962e2bc457d86df16112c5e58b8aeb0dca2bba58bc6e10dd62be258ac033018205fc0b2808500e1) (q (ReplayFast.packedGroup 6 0x33ae18a837099b3029c052839119b133a606b834899cf1bdc3694ce58c6a177a671c83300b9336e31a863919b52cc6598895099c311142404cdf851208f450a4cdd8dee0e7c5064b35966a20d266dc5dd14412d7e21583ea902320445af4cd999aa285266bc6eb14693356225848299a703641a44cd181061d34423890d126d333e5fd86ae999b256c46e4ccb8936149c25d4cc98f4e1efc4af882912da2cfa663c34b069a0e2c662c3f50909330e063811a99830eac11e82889807108c6014cbf87560e0265ec1cd0c461a1a65dc7ef0fe6113c5d747398a6e01c43118738997314cc25d4cb788461f4265ac7cd0f9e10845bfc61916fd32ce22587f299630f0c657c1cf028132b620f835a9957131c36948a581e204f2413c8a5104e1e5a654c2f70511329e1198286994b079c1ac4ca3846a0e12650c64f193f13142d94c9b809a050262ec21b0db5306626a85a29313086c36a40019372048c4c4800118792f8e3e887cf06b606345a348b187821e7a000c9b917c6000242bc69d0da500064dc8c1900020db61c5879e800330644dc8001071603f4016802b06d2201c40089bd138226d41b68995187e266418b83fb069a2284412892318b90db61c6836d13190e8608287ba86d30e2c3d0410597ea257a000c9b918320e2c3d08123000225ec1b481050742215c4ad88b086d326d440089c106d21bcc62e8c9b1359317636e86f318dd312e4c48c3d878e1e7a60cc9b9183231744c880fd0f421b74016802b0de630f44d489ad0436312c648899512460e14412831311420d2a64ec96f1239306609183c713110db636e86f5193a26a44d6836d0d221cfc60c8c9098ff2ee448e4c5d824626241e087a101fa31fc4ca8bc9043630f636e86f318ba30f2637cc6f135931fe091898907821e8436e80fd005a00a45fe8c4b0de631fc4c64c9d8dba1bd44d489ad1922326e39f89230fc220944ba4c7f84c631764d68c5d135131be64889a898d7020c21d88c7908a24d44634c638c4a1f5245ec95d1179317e2a08c6e904f209c4ac4849865210241ac481f8106207c4244c5387f60f52624c78f0e2530c60b185e497a30c541a5487f87521e82091c11d01fa260c013887f024626e42dd85bd189226744d289c118621ebc3d387ad133226f44d089b10c26058c0ad85a101ea2d1c44ec4150fa9048e43f8785024603f45f18bd517a2265444e8c53104222046354c5d98fe32424bec16307e521fe43f897d1371313620f87d092fb03f462489c1024626d42d88c4d09921cfc4d64887904e221a43fc12301fa21fc634899117aa265418a897d06da31ac4408821113a2f424bec0fd024621fc6318c5e90ff20044e089b5178616c426285af135a12f431a873f0fbe25b44b98829104621fc495897d132a31743618c3d0dce1e841e2898c92fb0ebc4be87a1043630f264cc7490fbd220e4a98882992f0ecc64ac6f90f41324e64687be992300bc0168be6991f112c6084c8d965e227a645c73f19131a4435e4c878d221b02642c6910e7e1b7c35f4c3f887e30fa641c23d0da93206197845507d931fe630888098fb198c63dc75b0fdd31e626486d298ef14f427a4c7585ea025a639c4bd0d7931c61d4879e98df150c3ef4c6d9176101a635c79b187b00b401486dd0df230f2634c3bb0f3d319e4b1889c989b16c42d784c90c6a26b462687de98cb191c2d74bd1805a00ac5e8879e98c7318c4e08c4918a626e2631cc53137216c42d784c90c6a26b43f1896d105225343cb86e1135131864b1891e98bf00b4014879f0f360eec1e286dd1322263418a826306de2d3443f4c5d8b6213244d68225131a312c62dc3c50f41217e48a885e97f32c9c39f8bf898b313242d94c578c36315625c859e98a71e6c625cbc3189531465938c4f90462542626cbf7164d1ae635c879690c3256c4304c4b935a1be4112898c97fb1be45fe4c498b7a303c4d24c478fc615343f0484181060544420886392ba218a622c32f081e0fb2621c71d0dbe2eda620c89b105225b43f14c3f865e0e0a61ec263131930ee4aa8b6f0d7d30e619383a9070522164128884986f1e3444d896f128930d632c8c338a0a1792618c7a70f5a26f44d0860d185f191c2ef4c2d896e167a615c6f5078a1e7242cc86312ba2162614c6350fbd309e3df8c25929e308e4b189609843202c3cd4c1f87761e7260ecb4d1135306e2228b409833247c35f8c17904224a260ac6390fc5304e31a85ae98230c9c1d18382981f19442d74be597ca2212606c65d0b69302e39e86d49813141c2f24c078c12177a602c8271149300e21080709803253c4b1889d06952ffe403879e97c720044038be291e7258c4794bfd877e1e825fdcb9111412fe63f08bf7929a2fd64b7896c97e72ee44a64bf18efa2fbe4a88953127d2fb632d85b497d7206c0a84be98bda1efa5f3c6910d612f964a1895497c727043d389bc97c30ccc198802490f3252c43c4bdf875e1e725eec3d3116720a4459497d930625f41d783870892111c04b4bdb8ffa1f325ecc31717af00b4015834a97ab0ebc3cf4bd3897a16c25e8c3bb069626425e7c4c90dad23664a588d8979b020c420881511160a425e5c8030ca21a2a5b8cb711139223e20f84849037219c40d888f05212f2619383a907092f1e3fe8bc5883e1f3a5e1c4c90b612f0649a888e977f) (ReplayFast.packedGroup 6 0x35e43cb85bd14120f0c6bb8a0c9af31e9c0438061129a253c414882112da25843ef87e30f761cf4218871b14320fb41f7878f066a1c441544d778dde28a26bac42b07ea11ea6b9c0a501460e2c1c88397142228246b8c0f1028535be08287be9ad71eec6b2c1050fbd31466288a349abf2cc43cb4c518946355c51e8d6f147229043d388230c6a179c4e489871aca19e46af838b1ad60c9c197833106660de45088a19004a16c41fd84cf0f7e28b462889649ad70e2c3d383ab141a1bc43cb894d105225b46b587de9abf1e9c6b8895f105225b43ef873f1abe28b26b8c0a7014a33143df4d658946355c51e8d6f147229043d388230c6a28946af8a2d0e7e1b943ef896d105225343cb85bd071635945044d6f894629046ab88230c6a179c04480851392261c1d7879f0cf2199c2ea8a351ade0c9c3c88d7108ca30e408b8d189ae327244c3835b01d634626b7ca3d0f4e029c0528a111ada25b4414895f0f7e0fd41fd847b087e28626b6ca3d0f4e029c052806100be1f7c3f1873d0e7e10ac5188a2d08f61a7438c842907ba1e426b5c73f14622e2c5164d69814a028c08883b50281355e4118089010a184c30e86668947017c03186510cb618bc51284a31472355c6b3cd5b1acb208c05480a5014605040a185a91ac716742724cd5814e02943fe8cd49abf02a405189c9130e13245e184e5022e12d46aec025175a0cc43c84d578ca2289402f80630cb618bc2518a391aba355c6af8d610b62045c1bc8791175a1bea6b0c4c90df5357e1d88d5a9abb1944512882300be018c32d862f094628e405480a5014613b4275859d0b5204ec6ad4d578ca2289402f80630cb618bc2518a391aae356e2de8a089aaf1944411805f00c6196c31784a314720e2c36e8797129a20a44538a150152029c05280a3011227244c38d570b62139407e810b096a00942848a310d4a1e4418981f306e21c5c21587c50f9612026abc4c907861bea6a8c6a51761128e3fc879b1a1e35045148a2d0ff21e6c36e879f0946355c50882051ab61fc464ec69107161fe41d78461142a1f3c11283150e36354464e8d4a9ab728441c587f9014e02943f683af090228541fa8315068d356619783ea9aaf1fe463449238e361f3a251c6dd0ff2128c6348a10904b10ac3f844a391422094491889b1052249c34887f90152028c1028d4b0d621c6c2538a3109ca128c685c4bd1a1535560668b6a9aa71f3c38d86b29aa3229c493836f0d7e10ac39e87f09a9f03ac1af4d4d9a361e426a5c205176d351664e88a69a73129c272482380c6017c41186510cb618aa411c8231469347610286b091e31c2c1f948239a3a23c4512806300be18ac2ea8d39142a28746a28a410c6a02a40518089010e272403189871a8228b43b3873f146228a436f86911a9612ec27284bd0b521af4495882312e61f7c3f287af08562864197879107060e2435283b30491352e043806100461a8c38c8791065e0a9a69ec2530ef134e65208a1d0c6a34f42db8a39148228c43c08a1d014a028c04480871a8228b43b3873f0b72282469c85a9078e050269cc0a90146018c4c384e509d6129c36e8d39124e28a425d8829165a24746a4c71b0d59351e2648a2c9a7b34f46a2c5b7147134f669e8d43945a350605480a31a7f132437984ea9a7b1cfc3ef8973104624ac69e85b7147234e43d04d3d87161cfc3ef8973104624ac4b68829129a2c9c51c8d39100e1e6a69dc0d9069534e636e86f9145228343488d25844a1afa478ca41143a18d42f386790c8e28842be87ad1a4a28e43cf879b1a4e31a450888f11a1f1be450648f1946a28b451486910dba1cfc4788a15062a305e112878d0d7e305c4a348f18e7e02a405183b5141203643ef896d12e620a441188f11256166c68786bc9a6f0dbc69ac9731a67254c4554d3192e634be4a9892a9a4f1bcc3cd4d25948228746938a111a5e28541c883151a622534414896d0c8e28843d686791a3a287431a85e7014e029469287cb1a2e1202698ca1d1a4e28446978a15072216ec50487970152028c36e84eb099216a45168cb10dd22832697cd1f1a5b02940518d2b82220eb40a04d258afa18d4695896f1a49348e05280a307160e746914d2b8f5a23f44a2896d0b961e343ef84ef0d1e1cf43888a309a531cfc5168a310d3a1c42693c6471442287433c8d1d0bce29043d6857d1a4e18d405380a51a4a20a44b687e30856107c2404d259a4a347a693c0a7014a0e2c4474d25929a23c405480a501461e5c36e84eb09da16a4253813b019a166a691ca091a4304440a04d1f8b76282268ec06300be18cc32386309a37007c01086a69a332d645184bad9392261c34f8bac9a2f10ac3f14d1587ea1efa689c205069d34461028be69a1f129c686c4bd09c9128e04380610fe21fbc3e787cd09460f6c15381f303eb07d43c844a38112018c38a87130baa128c2844d0b8e7a1af260ecc1d06e134261d78a1499bf029c051838b072e337a683cb9d0d5d341612186da9a07090c36b4d018c1a1f4267fc50b0bc933f605380a30dba1bbc1458a0c99f71a9c3c84b2f965e248267cc3a9064e0d6267bc42b086212042078a1899eb129c2d24cf38e361f52678c2250d8133be2bf858116ad33b6195832d00492e261fa83589027257440944e78992139a40ac81509562e225b3cb670105))) (q (q (ReplayFast.packedGroup 6 0x16bc6bb80851392022403185e71aae046c66180c519da29046eac7911b9a17943848dd390021fba676c5af018a2854044806319da361621584311b0a2862676cced0b5536165d683f30f221c3c2f24ced947a1e9c67687e10f4e36145144d9d894620a451c80a9014a017c0318d9d0c6533b651a873f1b8a28b42678cec9aef28f44148a390946179c6bb85aa9a3b1a443718d1c9aef35dc5d88a411a8228d425e8a2d145236063d3871d191636043dd4dd181d60d6a6e7c8cb115d23763c887110e26141c0f988dc905320a451a4dcd8042031467f4dcb8d3a31e26e4c5e50e1e0fc26e3c70f07e5371639f8dc3945a370634e8a309b7f021402f8dbd819205926ddc3ab09092f864c389c917c136d6042805f065e0ccc0b24d5d8042133c08d85b49a470c9c3c848298946261c4e485e71b7620a42d781171aba28b46918a11064e3462691c5af022e28f44c389c91a462c9c4a7896312c221a45188a1916b2359e19787909abb20a425185af022e16ac4c389c9099e3572414c4a31052359a676c987139233b43c84829942a36f407e8dbb147a351c25185e70b5636d45208dc10f2e25346df896f0e7a229c3fb87ef08560dc418e88291431370625180a9014a017c0318d730c66200c3454dbf897a25544a1892d0d7a1a445144db5897a285405380a50f4e1cfc6df894f12aa25444b1894312a6258449689730f7e1b0c3f08b3f07ea08942158a19141a36d41e1847a9b7f1cfc3d384bd014e028c4c389c90f2e0e2c1ca8397072228345048a1102161304012820f0502086c3618a29104324a438e88209b7b128c2d74dbb993a18343098a251b7316dc50e4db786e21e143f04db5810a27246c7c11b1986362e06283ec9a3334643c84c9d894602a4052805f00c632743158631198320243454c9d8946359c2518a211452330430e8a25193a28e451a8d8f148216ac25e8d8b0dd61a445938955128624b435e873d0ffa1fba6d9cb590f21363e37587ad0c722cf451686910e7e363a6d8c205069536be5fb87de9b37366c3f14da986721e426c7c7df12e6254c49586bd1a1312f42d54c9d9982128c6d48d0914821fbc3f98d8f145a1e6c36e879f14521be450683bb193a2842684ccc10c3a28946d484a31b5d33de05380a5085633dc68484829b5f288431c87ad111e28443cf838b075e285418a8cf70fc625cc4a988ab1b5b0dc46d5c0fd0b5d33de05380a519ed35a66b48a089b53201c6604da38dbe322c69887e29983128c05480a500be018c317868b1982202c51c4cc1947a128c05480a500be018c317868b1452179c51087a91b4628d438e87bb12ca254c49580a701461bac6b98a15100634b452085ab141212f41cf8c8b141a28b437b8cc09b4736a46bb8da3147134a639e8d289b53128c05480a500be018c317868b144228f43d48a290bce368c51c87ff146a29042d5871d097a1eec4b289531256322c6a14da7846e1b526d2c73f0d79368e5148a3d0bce28843d48b31146936866b98d231429367e23283589b3b202c3454d9b97ee1e5a6a3c0a901461b743728d4709d5366626785aa9b2f25d43be8d95928625026c9c3290f2123765ba82a6911f029c05283bb111d210e421808290670174419895b11ba13d26c8c7e31a6a0dc26c7c7511461362e6b98d711429337e1cf8cdf141935c63fe8cb2922724544894829888a20a26b3cb3d14592eb6010816319fd20a64008d710946021c042806100be1fdc41483eb07da2eb40b3801f1ace1e425d6c163175a1e42414c80314720ca4508832f142a0e4419b83351392261c5ba878f09461fdc39e8a351ae2021c042806300c2017c6c587c51b1e18ac0b383ef05521c343a88a2d164e25344148927147228d451686e514521a4435e84bd096a12926c7c9c9130e2dd42518a311b1b141c5ae83e90bc9362e4e4898716ea128c031806100be18bc51885070bca0fa439d8b5c9ae3128c4e4806300be261c3e48d7116ea0f7c401862f0bca141c5184d718f92128c044806300be200c6b8862e9b131c743564d718fee1e445d6802102c617941f9870d0a152eb604480871392261c5d68b590ec5359e38582a89aaf029405183c11ae131460fc86ae9763200405380a508960ebc2414b53941203c41dc814290d31eac1fd87be904320844b087ba904700445a9886889472ec46b384a30f3e28e2251cc51142a128c6ab8a3d1482208c2f38d731b11359e5d88c510946355c51e8a410c6a179c1c58d67147236263d38a3514522cc6591871d1661359e50a8a290f4e36146b38d87877628426c2c96d1052257c3dd8d838e3a28d2678c69119e136065dc895e9aff02144e48131017e046a6b3c31507161e9c05380a50fc610ac24083c507ea28343df820512d630141a34bb198a2128c6ab86350bce022404286790cce17542eb8d67176228e26bec77712da35b64b7893a976328545208a3d0f4e28d46b68799078a2ec44b6882912be35f43dd4bb1942a021c4e487df0fc61cf439f8431146228b450c869d0daa2ec41234d6d946a290451e87a71afe1eec4af882912da1f8c6b6842b08622d0450c4d7f946a35f638e8a289af71d9c3884d778dba35dc3d04d7986520fb26bbc3c5146a28343738d429acf128c04480850cf2199c2eb85d5144a314450a8d57147a290441186350bce35cc6b3846908de) (ReplayFast.packedGroup 6 0x203471a8b23072229f41948b4101c60fac0b3884903d20b045bf802500e21f5426084b31c7314c42724e358e7e1a44128894f12aa38d44b189430e3e1c8448f8941125a3844645821b045612f414081f90d62129c24484af09ca23442b3894b0efa225c1814e158282070c09f8e2715261ff45648b6917560e4453e8b4101c638e42d74bab8e3a2c8c5988e350bda1cf471b8aba96b3389c54989e1157e32545638e1515962eac5ac8a4b072e1e5c4a7895512c6250c4b089411c962b24562873f1c91392e207847f1b1606a408d4e498f4e1c743bc87bd05fa0fd423e47d3809a278450e899f081e11f423f830d061e072404b8071098a15cc27284b3197214d43e948d58e7e389c549899d13be1e9c38e8e3511aa2c8c55e8391039e29f4204847e97572afc64a8e1516b22eac5624e478b7a2af26c7c1a908e6363a5d5cac71596389c5498a4b072e1e5c4a8895312e625544a1892d0e7e322c25e8bab1c8a2b225d5c809157a103c71389e1143a267c6c5811b175606bc0db81a90fbe11ec31c830f15762dfc2ef4d8b866e362a5d5c7ad1576278408d865d035e2eac1f74e458f4e38f63ef8d6d8c6a16aa5accb591589235639f88d51c6a1f843ef8b2306ce19bc6b64bab93c228744cf87ad15862aec14e8b7f175617725accabf1c2a2b2c64a8ac7021601340878abf1c4e2a4c4f0899f16b238f471f8b751c8713042d54e418392050a71fc10b1b6538f639f810b0c6a1f7c4b98db312a60ca44a88a7d1c670e445914b598e7e278450e899f0f5a2b0c55d8b590f220ca45ba8a7d09820e442d587970cb238d404b871b05462d7270ac9e1143a3854710c7f10fe619947104e159c4e2a4c64a8ac70d221ff45628ac90e3a38cc52583970f2e253c4aa89631286247c4a0892d0d5e07e471d873d0ef21afc17e82d7043638541414e3b8ffa2b2471389e1171a1fdc08d8b6919861ccc062847307d938ce56287fd1592200c55e8e271526043c026810b1c6238ca71cc7fd15922da432d87330392059a71ac691129e25544b18943123e250449686af0ef21afc0fc8e3496d3278450e87a915862aec5b48e378cb61fda719cac50ffa2b2438e86911c661abc0fc884914fa0e443cb89551286250449687790d7e38d617e821b050138ce48f8963129e2c8c1c88a7d065236ca399c7fd15922b144018abd1c4e2a4c4f08a1d0cc6196c04b8abb061a17b43998b309c63278450e899f0e7a1fdc56186630cb62d6404b8abb05461ea42f68e1d16620ca41c88a7c91ab1cfc348897312ea38c44a98943119a2484495894112b61ab4645877711aa122429f84be9c631cfc348897312ea254c4a18921125625043568c8b0eee146424484ae9c5f069c0be81d0995f01346574e2d809a32c2715c84914f938a61fa87bc9c4f389c64b8ac69adb38443bb89279ada249a3d1c6f90f45389e1d5832f070208d411c8c3f13c228744cf81110232045c5258097004a16f42658abd0c9e16aa712c4cb0b55388e28184a49c432da45614e1f984624f270ec3f307d606045b9473387160e4453e840908f51cc6398806f0e65386e1c8843f152538664f08a1d0f7a1f0c3d487ab0bce2aec5538ac30bbe05845b44e158ffa2b24562873d1436277c36e8e1514ca1bdc5608abf0d221c7435786ad0d7a1ddc3bc84890a7e0acc18184bf1126385e4ad88d49c2b089456087511585384e35786b30d2612ba708c6910e7e1afa707c23d070138364a9892b0d7d36ce4f0899f1b662b0a705c31d08620f52704c2430711381e036806b0e69381630987d11c07177c2ee82d103022e940384e01898e1b5a6ffc1b5037216ba6becd7d167d340e3508d029bfb2dc41a34dfb8c4e18940384df98c42188c0384df788de11941c04df58dc21e5c5f986c09be70d741ac818b01ed37c6224810d070537be4b1857d1bdb251c3c64deb836a16ba63ac04518e937a601980370b45379e230879e9bcb0c5c18a8a90973f025c5cf8de09bc711746f0c6650fe537661028dd91a95377e4fe80969bbb06d42da4ddb8d222bda41fc95b107d37665fd83469baf126c2854dc98d7a31fc3564db5806600dc2d24d9d888a1fda499c95b126535de18b83469aaf1fe43f74d198f4e1eea676c6df0d5923d64a988f497c30fa43c848dd8ea21fba457c953124120a664e84a30b5616bc4c389c91052045c68c8db519da2f82414c4a3193a20a451c88af0b5612f42d7861311ba2872676c49f0bc9237650a8085139202240318807111e1e7c3cd8a11078e0f1436e8a090236330c50680d91b9a1e44347869d145228b41028bbc915f35dc50a8a3d105228e4251806100be179c2d780fd1b3a33b450888af11ba2864214886912ca254c4558d57148237242158dd590021fca6e4c31506e20e2c6c2c8010f3d355e50c886912ca254c4558a15062a029c0528087010a1f64218845f06e20e2c23d48dd993a128c2d785ab014e02944c389c916ea127c24c85e50b460f7c1f28d7f08f522be2f38c9d105228e451e8d77094616bc6768987139222bc0858d18915f285450883150b5e03f4043808500c2261c4e4808900c6282408d838f018a355c52087a71b0a0dc445488af12c6232c4b0897910d21eec3df87e114321c6c1fa873d175a372446e4d858112018c6c24d578b5e03146ea4ced993a36744148a390946)) (q (ReplayFast.packedGroup 6 0x212413d8e35164e0e5c5258e3f028139a65608477087e2a4c2228acb0856094450d899d100e2b14564873f0f4e1f844b9897112ea254c4b18943124224ac4b0894111a72afc3d3873f0dbe3844348871d176e322c11586ad0f7a0ae44694e67809a050a732c7070bc5227e4a9889e9cbb39745624e6382fa11fa23bc477158939861e185bd1495397e36e87a088ef11dc72f84770dba316a72fcac71cbb1bac55f4e5b83660fb2728cb470f9d2ed614e83ea966b1e9c3a28747176a392c59a8e50907f20fc0414bb58f4e392c72a8bb49cb30b141544e578ca21fca72ac5ff1ca7100c3df4e518f7a1eec20184010bfa0172727c2e505c60dba725c4391c8f18fc3f14bb5966a2ed206bc0d708060d2271ec179069125b649f893b12a625bc495895112da1e5c3f083671c222afa710c5ab0b5e13440878096925b1564388483b80ba243441d49118f7a1de415a83028e6717b455d467f9282250c48844778cfe0e2c1e28ac7078611dc7108acb0f2e25444a98973125a2b0426487331c7a391c525492d925a2b12724c7a70f7939163488abe925b19fc1c583c5158e0f0c52584771c422b2c39987970b7a2af44a8895312e625544a1892d157e322c25e8e3d9c7a1eb455d8e3b8c8e16aa469c48911a51cce23b8e211596389c56086f70e65389e39f8ac49027204c00848d38ef21ddc1818519113212bc48688d29c43278450e8e2088ef11dc55f4e1981fa12f42d947338e662b125b1c30300ba2d8c44a447788ee2b124a3c955128624b44a78963128e1a4435e878d092612fa624cc4907d536ce02e84af106e23564a588d088ef38ec33f838b078a2b1c7138a930f2e25444a9897312aa250c4a083c3149611dc56587331b662b2c5638ac90e3a1e9c3bb8b310a362352399c73d0e7e2b046e58ac288ef0e2c1e28ac71c4e2a4c1db8a7d0f2e25344b788a712aa250c4a0894f12c6258423b831504a2286c4ce87fd10062b2455e871d0e661cf43f38e190ef21ddc20184010ada017441a895d112a0c0c5b4c2d905ae0dba399c7fd15922e343fb8b690e6538ee37b8ac10cfe0e2c1e28ac70f2e25444a9897312aa250c49683c31496391c562880310122b2c5648c8b0e7e12f47224e3187ea0faa467c95d119d385638d871d1592363e20787ce9b1703040bf80f8995f07a410c4ca98a861dfa5c3c7a90bda1eea5acc04d1495247e16083ea8fa703f42d8467f8fa62b0426485b10cfe1e8c5638a1d13c21f4c56086f7123e2b2c7138a93157e13244cf8b87061a2b145ac8a4b1c960e5c5648797129e25544b1894312c2250442b8e48970f132437b847d09062e1c204840d081606a408d81d1003e08642d582830c9e08ec04b467f8fa62b04264867f0b61215e39e8857158519fe33f8471061a1f4c56086f70992389c54989e101fa2e7c5638b5914960e5c3cb894d12de229c6c5811b035e0fb43c783130dae2f4e10d837296b3278450e804d021e13ac04b85550b5519fe55f87d315821bdc2648e271526278450e8b59170e292c5e987a1158e0e5c6548797129e258c4b0867f158932a66d98a4a8cff2b2c564880d0f4e1c743de85b307ea19fc23d4bd3943a27843e98ac1170e292c7138a93173e2b1c1cb8bd30f2e253c4b1896119522b125e9c40f17a532a656589e115921c743d387bd07ea2f4e6c7847a973f1bdc3d04b878dee1324026828909d608ec2d885ab021e155404b4b59957e1f4c56086f70992389c54989e1143a20043fe8ac7158a2b2438e8b5914960e5c3cb894f12c625845c38caf0f1e1b4c3f385b4970f2b143fe8ac90e3a389c4008ac713c2363c71d847b0fce0fd470c4b598dee1324026828904762e1c3f385aa969308a434c86be923f1fc43f9891f0cc601345cf830d195123565658a1b13be2b2440687a70cd21f7c3f08c5f0ade069421b8b48918f1d043a18083118e10f23e9c9e1143a2afc3e988d50f462b1c48f8acb158a292c7138a93072e1cfc3cb894f12aa258c4a1896112823924564840f08fa0bf44918778923f1fc43f985630cca19445cf830d08fa120c20681d091ab1f4c5ac8c95158e23545e98acb123e2b125d5c57116932d24041491f9c4e2a4c52583970f2e25544a1892d1282253c4b1891f157e1a4439f8e1104362eac17e87790e3a2b246d9c8091c8d2eae55f8a1d133e0a0c0fc86af0e3a2b0c564840f10122eac23d8329066a38bc10c829d07dd2f4e5638e271526292c1cb879712aa250c4968941129e258c4b0891f157e1a4435a89e1143a1ff44018ac515922af438e86af03f22f4c1418caf04360cdc19a86bf1c6202441274bd385fa0c343bc873d170f2e345c387f691ab2b1c7138a9314960e5c3cb8955128624b455f8ac511aa2b2c5e98c8a96eb0a941f548d5958a2b1c7138a9314960e5c3cb894f12c6258455f89e1133e1ff44018ac9157a1c745ba88d5195f1ff45648803143a2eac1fa84730f7a2da46d9866502ba06ea5d5c3ed1c5e11ea5bac71d0f2e25544a1894105fa09fc3bc8bab0e7a2e345b448d597022dd23e9cabf16b201346578141157a070c70a87d315921e8c5638ac51c4e2a4c4f08a1d11aa2b2c3f98b690cc62eac5cf8391061a29f4204847c9c9b0ca41f54e15933e013409f8141030a11cc64a8ac708f2070c6578abd1c4e2a4c4f08a1b133a28745628e151596) (ReplayFast.packedGroup 6 0x24664d98918922f264c48b491593162452486c9af121924164d589049207263c48148ff933623fa47ec9a311f9256e21f8c44812f261c04b48c9930e2322020c0310081254e01a8be2809f00c4027404b813600e402540979302025a00ec01d012d006e00d80968033006404b402593f200924a5c9e1004925264ec8024928b2804012494393d2009249ac9fd0049246e5028024923327d4012491793aa009248ac9cd004924364f88024920b27b4012490393a2009247fc9dd004923f64f2802491932724012408d811a0092045c08b0049011e0238024808b0114012404180820092047c08f0049010e021802480bb232402e40119192004243ec8c910f9020e4868082906324344184839926a20e240ec9351039206649a8818908f252c42348179296205a439c94b10e5216e4a5885a90a7252c429482f929620ba34dc95d0d3523be4ae890491bf257446f488b92ba222a428c95d10a1230e4ad88c29113256c444478d92a61e32476c9631bd907964b181e491cb258c47f48b592c622d2437c96f10dd232e4b788fc908b232c42240bd919602f245cc8cb117120f648a883c90e32454481454f9286153a3c6c9490f1921be4a2878c8d37245c34d484f92361a6a426c9190d35161e4778586908f23b42c3454f91ca153a0f2c86f03c9211643881e4817b213c05e483d909a02f2041c847010520e6422808280bb20f402e4837906e017240ec83900b9004640e8010903320640084817902e00426c0c6df1b01231e39f88c69abb1a446e44b39807a2ce26a6c0c91a99352e00e8d5c9977011c65d4cd98d2237d2665c3311c11330e1d68df0997b1b8c6a54cb9901232f2657c38b19b12ece0238bb2820700ec0814305813e0c12183c09f060d06fe04e81be81bf00ac06f4b3f8f5e2cfa181c09f060508260168208841700b4105422f807a08ba116c03d045908c601e8230897f00fc25f44b1805e12c2257c02f095d15be050856e809700a40254571814215c206ec02b01b931463d387e097c70b046574baf900e363a5b6c3bb1091223e403888e96b700dc65c4b598086330a2bdc0a90af503d601980f481ef00cc07b40f9806603e2188c0a70621013e020804e83a302940e8496d808e2eba08dc04302350936022824c848f011412340fb806603ea125c0450495093e022824e8493011412444bb806e12ea10cc0350431085601a8214842f00d410b4961814a38ba4a0c0331b1524ae2938dd691a700dc66548d1865e383a455c5050bb9229e282871690af15cc27248358cb2177223bc8d108ee278450e84410886025c41a83c50786119c5638a4b0b7a2af42bb892a906b2b1446988d108ee10fc54984451596278450e84410886025c215899f12822b1c41a8abd1156103c5ad8a7d062a0e4442b8b6d12d9215e215873d15861a7442b86dd0f2e25344b788a706de086c4a8c4d10db524860e7868c9157234c23b844515962b243d38ac711a210fc54989e1143a1104221809708562afc38e88ab129e25444b1895312c225cc3dd87e30bce18d46b685530d0520d64a08ac7158a234c4688477087e2a4c2228acb13c228742208443012e267c41a8ac9081e24845ad8a7d07222d645b6c97312a625445918abe96b310ac50e899f0fc21eb45618abb0d3a1d4c5ac4b5b881e2d6c3e787d11092381c29b821300e1248650e899f0e7a2b0c34e8b5915761eb4490897312a625445ad8a7d0722215c36e879696b70ca45f14b598a0a1c4438c8b4707ce2db241acac711a611dc21f8a93088a2b2c4f08a1d0882110c04b842b079620d455f492b8c9e1a2a490c42b13c2267c3f1863916b5234e5608477088a2b2c562873f11a210ac4a08ac711a62af4490838b08c22c9c4a8895312e61f843d3896d1591248658d8ac108ee11145658ac50e7e10ac4958ac9081e2afc348896d12e6254c4908951164e386c53e8e1518a221224b6c7e10f5a340455d492b88ee1114565873f087e2a4c21587a70fc225b44b9895312a22c9c70d839714fa292c55f8409039e1c7424282fd0ef1234e4a08ac71cc22b045628941158e2c6c23b844515961cfc46888d31592103c55f86911c2a1f3c3e8892b12a624844a886af164e07e470d8e2a925728744cf893f0ef20bf4561848503122d1a469c477088a2b2c39f843f152610ac1288a1b133a1e9c3f0896d12e625c44a98963124224ac4b088d2928323445c2485789a2215a455c9e1143a2c8c1cb8a4b0c9e388241ac71d0f4e1bac1288a1b133a131c37b88570fc225cc4b8897512a6258c4a18921115625844a087bb106a146c3bb48d188ee2d644f08a1d0882110c46880969223141434e87530e21234637b8ac30d3a1d4c63c48358e3a1eec3de817b0ef20ad402e8839106a20dc49a895d129622fc44a88d1080a2444709831506822da25accb59157d2d6e55d8505186a0f9c0b18b5a96b32b0423b844515962b1439f84691cd22b1c235843f1526278450e84410886025c2158db716b2254c4b98e3e96b31b8449589511c222c9c10d839716b20a2271fc7e50c6a38d626285aa9b6f2b0423b844515961cfc7348ac70dc211a4235843f152610ac50d899d1c7e29f41c8879712a2253471a895312de136c4b988a70fca36dc31a80fd0b6538fe5608e69158e1b8423b846908da11ac21f8a93088a2b2c50d899d0652)))) (q (q (ReplayFast.packedGroup 6 0xc5c1a58f4581b23d0e61e8a4e9e572b7c39f8ae28a2328842888acb1e5616dc5884f2b9e562b2a7a0c2fd0ef93cae2dc8edd987a2972288ca211d9a3b742888f2b0c7217ee2db8aba8bef17ec2fb8b649e7f0e6c784c3171e113cae2db8f2a9e7b0d2c2c9c7870b261ac2795cedd07362aec5648e87129e25346308c6711ca2fd43f18abf133e28741cd82050dde35dc1fa83cd15863b2c3e785e70e3617343c386ae9d0f1e5c3788ac492470ccc3c845119d9a248c5648ad9161e18e42888e7f1e39144631c85e90afa26f44ff831712e625c44bb878d11ca244c2dc85cb0b9a05240a6814b0a223ca2491cecd12463a1c31c8abb1e562b5a79dc5b914993ce639f8b3e891f123c2584f3797f60d2a743cecd0fc610ac1e58e87158e26ec74a85b914b204441d68383070e0cc419980451e6b16c42d784cf0996199c04882489d0f3b341e58f350f3e16e45ea83c71d0d3cd673f8f3397aa2a4a491c977122625c44728973062e248c56389b913f62b5c2be85e90c721e342dc8f318b9a172c0a48f2f829a052c5788511892e1a54409801110d6238c0df86750a2231da796c57f0b022042795c5b9187a2932491c923157e16e4794c79f078e2942411c823037d248e1b6820512e6227c6bb83f51e522de44914f298d2225cc44f831706961e7c78d80d9078e349c5294f1b9a4e2b02491c973115e248c3574edd94ca3b74779c5b714e53b9e088813c9dbb29943cf83c71daf16e45214a2194422b9c51289a71dad2886510899314222a3476a8a869aa7161440b4a219dba3b3478d8ee71de62884102839b062e1bbc3cb894f18ce0d1c4a68bf50fc60f346a98f2315b13c9e2a38b669e4b1ac4599852116c93c8e633834b019a23942d08d550bce1e1c2e64d53840a0e6c633834707ea1bbc633834b019a31842d184a71aa53c8610286911aa93b9e7738ef39dde2bca773ca211de61b74376879b1611288631c89a314423b9c56c4ef39d9a3bdc7798b0f1e3f349c57e4ef39dd2349c7794ef79a6a3bdc5878f1d97aa2a8a77bcee90d221ad410283170f3e0e2c6aa89711ded3c6e53a8a0d131e3b8278cc5bd14863c5e0888bc297ef3adc530879717ee39fa78aca2b13de2d9a789c2051aa93b7676e8b129aab318463386b11aaa0d2a788c1110b5d3c3e2c188ec9b5f36bc3cb4f0d967a2f0c63c8563036e199a785c11107053c261fb8201068d3c1e133826503aa08c2782c5850b06052c59b4833807a0c5c5eb821f04a6205c6bb83f9106d14f63c685cb0b9a1a5c288853d029220ca77bcef70fbd3c0e0c7862a9a6b39fc218838d044a34d47594f0188622dda77fc3c70f493bf621883709df723b477cc9710fbd3bde779873f1deb2c0451a89b71da93bce4d78a2d1daa2bda778c2ff0ef93bbe4d58eed94523b545764eeb886a10cc5b34ee9937628e476a8b029dcf3b54569481981be206442a4ee5876a1e7a771c14d16ad3b8676a8a6e9dbf214c41b4edd9386290476a8b069db33b6454e4edb816a174a76cc997142a3b5276bcae11dab3b2c31386251da72d1c60187ce9da3288400e8019003623f2767c31711d93b363d787b115b53b2e3e687d108462d1a42dc85b10853b2619882489d8f39fc47689709d8b2e9425285350a661f32761c1bf103a21b2760c4f5102e238275fc69111d93af643581be9d771a4c34a8b369d73237c27a4eb79d6e0e541cd8a789d6f297c1c88a609d6b1ebc3d68aa89d670c741b74eb1852e1c52757c6630cca0072756c5550abe13aa755ce8b094216c2754c2a51c393a9e2b6856b16cd3a96079841d06b53a1e7438a5c9d473a8c530839f148d3a8e1cb839514853a860d981669d3f2ba42f68ada9d3b2bd43778a769d3706b40e84e9985e60bdc0fb4e9784821b6a74acaa1156a39fc5884e93812a156c748c71913920a9a747c7ab15613a362af855b09493a2e02380430b613a2637d8bc30d3e1a840214e87949239fc5234e858f522b4a741ce7f15393a060d981649c5f38bc5804e7f88621f8a678caf514ee2bfc6788aa49cfb00d4019835c9cf71a9473cc32b0f2139de3d587a7157139d635187909ce712e42724e71896a1392737c69f0da539b637686f115e139ae195879103d60d62734c35b06c20cac10a4e618b461684299862f031238fe26f81429c5f1c745764e2b82ca178a710ca73156a2a2c5f18af09c372b7470ac5bd14a137666458dd90e3a384656e85ed159d375e35186a5004926066e489811bae1eea704cdf50c5e167a6fac5a3031a167a6f8c32d0f212776251861113b937b608b83829bb3322c6ebc7bd07f62a042f68a7e9b931ea43d58aa89b6f0c4416582bf0e25363e47e85ed1285362e24d84b713e1276600f832d13b1322e3d588690f76311638e8a8297c70fec3d5871d13d232343de4a058672010c02283869403178c4f889fd80da05924fcc03500660d824fac047008a1b6a4f8c71113921cea4f6c6f10f2d27a61028bbe93cb14d429b85a693c3168c2d0853313bb175430a89c900e1276607589d586ba0d6c16682149303260455487a90f75274637987a0939b141c25249c98e220b1438c4981955617b4554496f84062eda33fc6750cfe1dfa4b1c6e31bb1257636f8c8a804b26dc012494b933e252a4a4c997129125164df89449287269c4a14935937624d248dc9c31235) (q (ReplayFast.packedGroup 6 0x2a842dc8a591ec30eb4792c111070616c41988333098228126dfcaf11ec20c5c2e185b914b23dbc3f187e10c6a18fc31e85af0b56044425e84c915422bec6df86e30d220fe41fb8bbd146e27ec4dc85ab1eca13244548afb18c21b8c7924f6f92e625c444f8d3306961634476869115f613242d880fd02223da61b88aa09ecb28dc4fd80d501b2296442d8ed285c70b6c171825e9ec308142db8af09b7f0c5c4fd8a371b7e226c5a688b306e2216c05a83d49b7f0c5c4a3834901aa27ec51b885b1b7e22a242dc3711c9e216c0814ed39e222a826dfc8b507aa3d4c1e94d6987ea1f4212ac25519ca0e346b48bd5142935a66728399071a3dcc65b8f67168e217267bcd6914292f7e05180a50286282242ecc3d14a9095667283cb04aa3dc45ef86350c7e18f43ee885d19ee20a451a8dc50bbe36fc3c84cf7862e0f2c67b87d107ea35dc44d88b31ef933de67b8c3d0b72262a67bccb70b721cf430b8b7f168e3d8452a485d862e1f3c3e68f7907ea1084414889b16fe2d34459897f130a0f541e982df107221747b98371016a16e40814bdf9f023d945ef882919ee1f443f183f512e6227c6bb4bdf99ca3e0438d83171ed239fc76987d107ea35dc4b188a117222f7c7c18eca97bf3a0c5ef86dd0d5e1bcc6ed4ed399ca3e047b48e7f1ede1f2c3f1842b196e2dfc5a382cb1da63a0a7b4c71b062e25cc457889f1ed13e063e787cd07ea10844148d7716fe226c5fa8e7f1edd3df61ea81450bbd3dde34e87129ee308147b287cf0f9a108441489ab16fd3d964d58a29196e3dda12acce504aa18d431f8f7d1eca1f8459f842b19ee3dec7b9871b1ee222845c88cbd1f023e0e4cb89af0de62f7a7c0cf731c061f2c5bf82cb08fa16e47bf4f71862e35dc1a583f501b21f447bf847d05963dc27bfc3c7075e291a7b2c31712e625d444f8d9517ae251c7848d7707ea1f3c7b28973113e35dc1fa87cf0e3622bc18b8f699ed20d2a7becce5040a3df459f8f7a9efb33941008205005a095431f831712e625d444f8d95128e3d947bc4cb78c3232da7b2cb791ec93de63e787cd07ea1084414834916fe3dae06c8f67987a262a12acce5062e1f7c4b988af113e3c2412a8f671aee0d2c1fa80d90f9e1c6c7948f699ed63da27b3c4350fbe25cc18b8971116a34cc1028f671ef21f441fa83d503360dc47bdcbd515313de610288290c3226ac7bbcb4715d93d9e21a8971116a25cc69983170f9e1f341fa882907aa3d9c7b94f758ada19d27b3c19b06e1095667287df12e6227c4a3831717ae09542188cf71eea35dc1a583f50f9e3d9c36e8f6b17be2a627bac7df12e6227c5eb89751b2a08147b98a9917be1b747b24f738f9e1f342108f7196fe3dbe5ea899684ab33943ef8973113e0c5c12a83f51aee0d241028f6d81b23ca212acce50fbe25cc44f8947062e2f5c3e78255069603647b38f6b0dba3bfc5284f6b8dda1b8c6938af89ecf1c6c4b988af1ece3da62cc86b284ab25cc44f8947062e2f5c69982051ece1b7412a8bdf1d662a627b3c9751b2a3d9638d89eb144e2bbc7b1c7790eee0bfc7534f618b5e16ac087810b02ca17942ac849f0a163a2c5a38f558d4a0a6c3894ce5931e283458a8a6e928f0c5c1fc80db0691242628883cb12121ebc5208f5516252426288890919ca251c5894b6b803a00640224947928e2daa7afc34902da0f524a3c63d0c7e18d453a8b0f07363d6c4a78c671e7e31844de8a3b13fe0c5c57986ef104e0fe44a38f251dc1251e377894d17ea28ec4ff87e10866207c46d89471dc12dae5648a7516d62bca7aec86311160a441eb80af02a12dae587839b1eb625345fa8e7f15461f7c39e894f18ce318418b82050dde0d2c0668b051e422bf434e879106620ccc4a285070e221c6c5b586b29eb71e5c3778af29dc32cf457e4ce59dc233927acc71f0ada1dda792c2050d2232f43a58f249ddb06fc33a4ee19dc23bb41cd8ee89ddb3b8430987d107ea3ba441386131b6a3bb2413c2050dde209c6bb4f57840a1aca78ecf1d12e53b863098db5141a3b8278ec89f1def0d24510c0cd0b4124262888a21159229d45898ef7121218d431f863d0f3616bc3cf80fd1e3a2bcc36e879f1dee26f451d89ff062e081461e83af14b62a8c2188b3f06e222a46338d5506961a4c34a80cf10262ccc3a38b0a9e3b0c5c4b98d33075e3bf4551490992122bca77bc38d1e39242653a8ef71591181e02e89090c0d3bde3c9879b0dba3bdc78f4a21879628845208f559c0a2b2a510ca2119c93d4e16f88409da70ebc23e4e038fa2380c3e64ce5933e28745618b159d96185c30c8ed294430c5c1e586130fa21f341688e0500c616845108b1519c93d462ad892a9e933d241ea4e058c261f443e682d11b6a3814620818b00e22e942f180c11d01310630985a094430b441fa8db50b42167c3cf80cd031614d41c58071069233dc62045119442144453e8a811ea216dc5454f51950229f47a5c5b91e8f1e7c1e38a448a2328842888f4715ca3b3455e8a69159a3d2c56e4f4d9e9a29a27a7c7971e9b1bc45714f4b873615f451189a513ce0c5c10286ef0f2e253c6308c6711da3cfc1a586930d2a036c06a881119c612b4359871f15c53d1e5108511157a2b342be8ecd1e8e2b727a4c8b912f13d1e53483171e8e226c43786911a4e2b7a7a3c20506da) (ReplayFast.packedGroup 6 0x2ce40d83cb04aa39dc059838b0f3e1aa242fc0cd06991aa612a83cb1cee206c059839907360e2c218842b158e2a8452c81230d52257c5fa87df10be2a844dd812a84bb20e412e88550016037a42fc73d13763c4408883830f1e277458146a9958e10c45508a59137610ac339c8690bce04aa15bc201069904ae08883830b620e1c19883330b3e126402241238c6a3c42059c4310166048c5ea8a12824702cc21984350b860c5c1fd8123113e35dc784834913d207ec0668f9101ae049455f85a10bce21a44af896911662fd448989eb108e19d462f825c8247170c45b896512e61aa443488a11136228c2f3866b0ce6221442f8c4b02460adc01d803913be28840954123805600a4091812a856f1f7c21882b69897312c21886b70fbe0ade2e182b70e8a2eae5ea8a9e8d7707ec14842b7886610d441c8b3310ce0ada35bcc3d13950ade43485fd07f61ef472a8435062e2d9410082b10e520adc1eb81510176002c006886f0d361adc35d825e90fb2a4c418cf1114951aa64b2831717ae20c2059c4310166259462786a9146e284c3cb85bd0dd2281c78b8a2a8d530fec18b80b312ca227c1a48d7703f627a478489691226257c5fa88b3189e10cc21884350b862bc43cb85bd0ad21ba437880590bfe05cc0b683d70d522196432867518be2eaa432c63d17992136088813e8ad3259462784310f2e16f437485690d53272c4eb8f1713dd15a61fd8965113e35dc0fd831706923c245eb89691226257c5fa88b3086610d42b485fd0d5115a62de8433086a15a45b2886b166606fc31e8c5f0ce915a62de8433086a0c5c1fd884704ba15a433a8f5d1d79211e2198435062e0fec31e825d9eba2cca059c31707f621a472a85e70bfa211c12e889f189e2f5c6bb8f09069227a40fd883b103a033442a884f0b7a037c00680b3109a1e32427c5a1158d21363cb86e91099211e1fd8a37104e289a354cf450d51097612e83cb0b7a38845844831916e21a42fe8e55086610d418b83fb1aee3c247a281fb0d5320ec7ce83d684bb0fec354825d13f6209c4f546a99372209c4d4425d92e622dc43485fd07f61ef472a8433086a170c18b88470cd61f7c12e83d705622d9441d8b33112224c43a282910e56078c61b89e884bb1f7c2198431086a0c5c1fd8f451142226c442886f0d52080439482b710ca0544005800d1f1a3264426884f106221f4118825c9f1b020c421884d105e1aec12e486590ca219c41788791072326412e8f7183c208c2354cb651076207443b8895166624c44338c990e8a0544182872b00160814354823104bd3d1618b8f0906922074057886702a1211e4b988b710d217f41fd87bd1caa10cc18b866b108e0f5c158883b103a224414885878016003c2c34847886610c421a80bb02a22194433882f10f2211c41c881d001e32641008f09056e08c4450888504bb012c12e481b84aa206c5748a771e8a3b761cd83991dba2c427a2c5f910d2259444f831707f616dc1a48b1101b23b7240dc255079639dc7b8881b14d23e347c78f9f062e0fec7a287e312e625c444f8c230692165c4344f45862e0fec0cf83d5116e227c7a283489f1f3e3453485c31f423e7c51189a5062e0fec7d18f8f0fc13e8e3a38ae29f433e345348a23134a279c2e18f971f3f0e647a14f9d91220a427cdc31712ca257c44f878d11660f541e981e30522015c10081511f3303541a64f97862e0fec7ca8c471f1f25cc4b8889f184622d44a38f0910d20f543008f8f10c2338a7cac31707f620e441f88671f2a21a43de86010c06338c5eecf0905622f7444d4f95862e25944af889f11663e3c1ea4f8d94d20fec572839b1de7209c56e481b862e0fec2fc886912be22cc5fa83d507a61f843f182df0c6a18fc77985b9103616ac2648a6d0e7e29c240dc9650b860fec40d838d1f19206e16f889f10353e4e06d834c903735dc7848f8f03f6206a779c63d0c7e18d477985f910d2259444f85c307f616dc2dc89fb146e296459988631f1e0e347694f8f862e251c1a480d502a13dc61e582551cee10c47b88f8f17aa2a5a7c7c4311f1e2f545304f8f9f1e0e647c8c4311f193e3e2fc886912ca227c218831707f60d2406c8f8d987a3e2e5ea8a469ee33dc47798a689ee310cc21884350b863dc44d28a23152e2b941cd8f8b0f2e16ec3748a4f1e2e2b7a7c5c39b062e0fec4a78c2318ce22d443487bd1e7e35dc4a383490a4607ec06a8ce310c222240a88f8985220f5a7b8c43108560f2c7c4838b07360e645508f7114b13e262fc886912ca227c218842b062e0fec1e5834901b216dc550851194b20eb47b842558796144412a8a11151a3d2c7028a7c9e972a047c08f4b15153e062db8a80902b242443786b106462052484c6950d26204a12ac51104aa2424573490f903e243c3224909944a269c58a8ae084ab242412a8f810b72296a7c3c57f0b02204a7c2c2fd09053e0e0f682a69f0316dc61e8b0e9b7f22a44b883710fc6304e07e8c1284ab242428882550f5e36fa12ac2551b7d3dce437891d0d5d36fe52089c3196e32d45a38b0699cb0cc4199891a84ab33946df825507363dca7becf79048616d432c8b6a9ef3090c2688b6a9ee728e44dd8cb7196a2d1c5814f7193763c926dfc25519ca16dc6df4f6f807200f41314f658136027c1334dbf879626ec6df842b0862))) (q (q (ReplayFast.packedGroup 6 0x25ba7dfc6350b5e1e7c07e838b075e29e47d9c31d1df93e7e6458a889d772f5453c4569816615a44b98c4f1d753d862de8a449d772a2c5408a5f07963af43cb85bd07163adc5228edd1e22111c2248659175515a60598a8b04aa0f2c73b8a8f150216f454583cb148a15a46118ebb1e9739fc3f18a7908563c961d68edd93263c9275dc6351e2229e475b831d086236fa2b4ca451e9629f44c98a810ad2179c3358e7f0fc629e42158fbc8ad329145458a1113261efc1fa8ebb1cfe1f8c53c842b075a04442b4833107053af63778a829d77291452f86351e2229e475b831d08622cf45428beb8dd208945a8cb510f2d0f464b2895f119617342e5814d07a2151c75d878c9757284400c801d0036245a451ceb314f115a608883ad08fe11f41c381c305d23df412440b384aa02cc2b488a289e313c42e548a394ee3b7453b8e9f1f6621a22b4c0b30796095473b85690716228c5348a671f7610ac2188a611f3e263c1c5839d0e66290a451c569016609541c6839b0732228c5f583cb1cee3eec5d58ad697d72a5c5728ee5149d228e2b4838b0f3e228a5d5ca951dca2932451c56907160e341cd8399016610ac1e589bb15422964399c111070e0e0c19883331e6a2812354c5f90e6515a60598255079639dc2b48a6914ce3eec215843114c23af43548a688ad302cc18b825507f60f2c73b8569159a228c5d5889b180a22cc5fa896b07aa1f8c2e28868975727a456e481b916a2faa2b4c0b30796095473b85691ebe3eec4d089e3143e206c56b8bab113630145fa896b1ec21f8a5d5cfbb143e278c4d08f5f062e0fec1e58d771e1207ec61e8a4d1f1a1f8c4b88c23116a260443483d507a6148c60e481b87f6209c5674569886215a45d58c0512d621a42f6881a975715a42198431086a0c5c1fd8bd71e120d244f48fbf0bda18e4434896912263f047c7812513d619d40508ea717553f064f48f289f7f10c440dcbd5152915a6218881b0ad217b44348965113e313c4f48af10f2e16f4374886594a22a6478b8aea8ad310cc21a831707f6278c50f8ad71f7e25944af8969113e313c4598bf5122635dc78483490f2e07ec2b486f100b217fc0b9816d10ca0f5a7dfc431152a268c21588690bce16f45268fbd875a04aa40dc31707f6206c7dd89a113c6287c55d85f910d2257c4598bf507a61f843f18c4705be18fc7ca4fbb8bda18e44348f6d820a1f8a40dc81b1eda2aec2f6886912ca227c4f48abe9c4f389c5604f6d862e0fec2fc886912ca227c1a489e91ed9271627a88e300ba2714008481b87f6206c5638827157d206e2198435062e0fec2fc88690b6e25944af8ad7137227ec51b889f11962fd431c857d1aee0d243ef85cb0f1a07ec06a8547092e2cda059c0b314ee3b7440d4fb9833602d40a84fb7869203347dac8691de7179c2d0481b903602cc53b82551de63ece4b2889f13d22bd2779cacb14ee3eac58883fb10d23bcc4508b911596179c2cf84a71a4e2bd468e8afe9f631a4437186b09de7179c7794faf833a3d127d5c3fb1f47209c57a4ef3862e3bda5f5c0af07ae210616e82908167206c2e183cb04aa39dc0598a691de62fac51189a513ce0c5c1fd8fa712ca257c44f88b317ea0d241ea87e10fc6311c0b680af1f46067c4204fa7862e0fec43487bd0a462f74483817102f20f547a1c349113e22da779c8a317d70e6c1cc8f4315c9228e2188a9711462f5457249078c0a207448348a387f63bca059c81b0b8609541e58e770166228c5f5838b1f4e1f8c4b88c2310d2179c7cf838b14ca263c5068eb7073a290c788812b0cba1964223801d0032006c4814fa787163d4c7cfc79f14e53d4e75b839d0246290a5f5c98d14160c5c1fd8f5f17d61f8c4b98971113e308c45a8d77069221a41ea83d3055a075c05785fd1076207444888671f3e05425f5cf5f139e282c18b83fb0c7e18f4799896512be227c4598bf506920f541e987e1015e3d4a451c3cb1cee228c5f5838b071a0e6c1cc8fa70fc625c461188690bce1e7c7d54fad83ee02441264fab9542296451c89bb1e2204ac6efc65d0cb2111c6ef4fa9803624d27d3c79f1f432a840918a5897d7228c2e1831707f63d7c5f58f1d862e0fec43485e71e663c743f14c1d90763e82000c00117ae30744ca4fa58c7e0fec3de8bdd10d217f47af83171ec22074002803b13ae219c1b88151115222d41ea4f5f862e0fec7af4fa19e8a22447cf4beb92ca257c44f88b317ea35dc784834907aa0f4c3f087e303f602bc16f863f17d53e7e03e82909e6719ac43448a391463e7c1c68f329f3f0c5c1fd8bd515263e747afce5512ca257c44f88b31ebd3e7650d899d0b860c5c1fd8f9d0fc625cc4b8889f1a66308c45a837110d20f540cd85fd1e893e764ef8a1b133a170c18b8f611f23308c6df4f8f9caa323406b4f8d8c7a18fc18b83fb1ec225944af889f11662fd41a483d507a61f840678f529ec318f431f831707f621a43de85fd17ba2d9441d8b3312623d843f0897312e2227c45a8f4507a93d8618b83fb05be1d1c1e9872b116e227c4f44bdd862e2f7276fcedf01bd228e50d899d0b862b1c1cd8e87062e0fec4a7894d1846319c45a8bf510d239541ea87e30bfa18fc7a240b3886202cc53088a31d7b2f545394c4b83ae0ab414848a38862298421586a98b7a263c1e58f611485) (ReplayFast.packedGroup 6 0x26e45398977122625c44728973113e220c45787af062e0e647848b091d122bec3738d110bce3d6c1a580cf024e049413182670cea14f42b6858310653d6e1028af09d1329cc4b98399147204740278d33062e2f0c7448efd81fa3bf45504e8993762f0c2648b3d036e045c33385550ac63ab473889351d12341278ccf5b14e92fde0068973189e2d3c2de8feb0f5e0f2c1be898f14e23c6453686e5164e2fdc1c58f1102221ccc2d884490abe199a78ccfef0f5e3c645fb4fef8dd629aa1bec37d00193fb63778aee9fd7290c1cd87970dde386a5a7c00d12e6313c5a78a751fc32c3c7adc39b1eb52d3e0068973113e0c5c3098b4f14e63f84550838d1fd53f860068b4f1fc229641e586b89a23167c2538d1115e13fae2d080cd1b6336c457846078a46181a7f0c00d169e29cc4b98d3312e21ebc18b83991fc22a842188d3506e22bec7f1c0fd17853f865848a730732184c18b8fe11fc61a3c7898af09fc339b45394b4f92e634cc3d78317079616f41be8a430d72298475b8bf708620dc407e8bc316311ae630985a101ca03bc2cf8db51e22196408885b109323f84023437d92e6313c1cd87970dde1bc4577400d801a0df45738a690d7218d4572839b1fd62a5c2188b3d169e2b7a7f5c635134e2b842d585af0982045c7458fe786623cd6352879099e73efc2d04bd98736209c3778f5707ea33ca35cca25134e1ebc1e58e7f0fc61f7c54b842b0e7a2b8c39f8ae115be1ae479a49e18292173228ac5cd0a2a174a35ccadf144a269c1e5811d13c22cf21bec00d0f5e0f2c35c87e30fbe10ac5ec8b0f137628e474a8b090e7e2bec1be8a59075a30343994fe38f22167c1998331096a24d27e5c4f50ba50df61e587af1d2a1f7c584873f15f62c0c34e8a3913761cf408e89e10f220ccc198837d13e9278634e89e10f220ccc1988fcb13e9278634e86130f220ccc19889f50a0e178c7df89e097b302cc40687af0d721f7c3f1842b1cfe0f2c5ec8a6114e21cfc53685bd14860eb44c78733131e28346064fd98366178a1bec4cf0b6a0df436d4fcb9d26133c3338fbd836e16c25ecc00d0f5e1ae43f1842b0fbe39fc1e5839b0b7a3f2c37887450e7e1e5c4a7895718ce244c5ec8f3f1fc63fa46f48feb07f23ef45038fe714253ef6219843508563f0441c886d1fb23bb454a8a4d0bce3ef27f5c39b0f5e39fc41388649ddb3a9c7764fe992fe272c7f389d69fc70e6c3788797129e319c3d787df0e7e39fc18b86130b4203341a5820510c93f2e00686b91f9616f43d787e3085639fc1e58a57153e3f8c6f48fe7875a1cca7f2c1bf107221b27f1c7af1cfe2a7c1e586131b6a167c2d084b501de039432c8e8b1fc33a0419885e30f221a944954fdd848a1b6a7e5c7af0d721f8c2de8fdd1f953f7e5038f1114253f763d787df0e7e39fc59e8a9b1fb73c445294fd99d4e2d940df85eb0ce93f5e4e58fd59e22275a7e9c23f07013efe0bf80c101e91ae600687af0c6a1ae45878f011f7e1f827d0c63915ae18d47d0838d1f9a3f466338dbe9f93089457d4f018c6a18e456b86130bbe10c47d08aa1023a16bc78085a08d7316f435c4f01822e05fc07a46b98c6a003435c8a7514b60e6c7888b3d15462bf42188b4f8dd208943cb8b4f1d651ae631c8635062e0f2c7808a671ea6290c7e68f11167a226c6028a6114da2d344ac8431167e1ae41b74f018c6a0e6c78087970dd21bc47e58fc91f9f2cf45684fc9862e0f2c7e6889b169a3f22780c635062e0f2c4a7894d18ce2d347e68a4d1e222cf454a8f0115a13f363098db50b3e16842ef85dd019a05fc06081650936149c1a48093010a0fd42858b470fa93f2e2188f9e84ab0c5c12a4fc99f3e3acc59e822515f11aee35d83d69f3f295c7888a9e801b1ebc0068ae5157a3e7c73f87e30fbe10ac571873f0b762a5c56f8a25134e0f2c79aca4f075a04446068383070e332c1998f3512853e7e55e85bb1f3d3f1e2188fc59e222a5a7cfca4f0c6a3c4454b8b3f15c61cfc59e8ade9e8f18e455d85b715ad09561fc8e3c801b1ebc1e58255001a39fc74a869b8b6e2a4a006cf471f3e18f431f87af062e3f1450d89df158e2a4c1cd8431167e3a1c4a7894d18ce2d3442d83711d66393c005800d015a02dc1128b33069623b4102869a9f8b18d42db8aa1167e3efe584873f167a2bea12ac2551f3f16e42de8ac699d30c5c1fc8ce89e8f29cc792c5b714c920c64aa8b6f0d8509563d788310fbe09545258ac50e7e3c5c56042558f5e1f8c21583cb04a930360888383070e332c1998245140a3df42678c0c906318d44188ebd8c6a3aee2db85699e222962288c007052109562db851081670f2c12a8e7701662a3c540856914fe17b475e8ebb1f3e25c275dca8114fe18e475d4ebd9502297c1e58a8b1e4a25cc6278ebd0f2e16f41c58eb71dbb291476e8f11022216c422384490abe2eaa792ca8114fe18e43f1842b1cfe29e454583cb0b7a3c945224569816609541e58e77151e283c4c88a8114be170c2b48fbf12e625c46998c23116a3e7c2fe85ff17aa29e418e84311f86338c43088891e8e0e4c1b88eb31f720874110829107b13f0e1fe87bd05620f4a778c7471de13f0621a843316653e7e6118f9e9f7f02cc12a83cb1cee2a3c2b48a811f7e19ac75d4fbf9f3e25946998fbf1d7739fc75d496f8e52)) (q (ReplayFast.packedGroup 6 0x3341a681fb005a3c0478cc6710ef93c06146873d0e8e0a44448883b145e3ddc5154ee18f5e10ac2188ee09d4f02847534eed8f5e0e2c7bf84311e3933de18b89b51466168406681bd069a20ec10289310e5527763d783cb0fc639fc3ef842b1efe27744bf89c7139627dc4eb873f181a27ba4eec7af1cfe3dfc3f1842b0fbe1e4c1e589dd0e8a1cfc67b8de91dda281c5098c0d14553bb62198435107e23dc2c485c09dc337a41fd88690f7a179c38e8a5102562a624eec7af0fbe1cf43f1842b1cfe26dc54f8a571e2204ac08883830f1e2774580486d824a0fec18b839910da368e4b98971113e308c7db486d801a04943d78e7f0732368c5f18a990f5e1f7c1cc87e3062e3e3c4364da38f5e1f7c73f87e3062e0e647c78a9f10db0ebc411c9d110da27dc411486d97c61cfc575482387f61ebc18b89b514662be45778c9912c63f04393872916c9049600680b3024a201c53a4125801a02cc092880715922c2c43689731a5e208c31a8b0b0b5612f42648afd1a232574579482392e616e452d83c70f5e344470b8afd1a6a2a8c57988231b45385e1e389d09a2334bc21584311546274457e811115e60e1c5a7c21b190921b6585886d0c6a16e452d8123154616ac59f873f09922bf24dfc6f318f121b67708b0a82272dac1998113070517de1da89d08a7b235c25f42b7966620e42fb886d1dd9049629e89751b2a25cc69788af12e2003409282b701662b645a78a5b078e2c2c31c87af062e26fc4e88afd0dce2bcc10286910e7e385c6aa49bf937e0f2c21584310e662a8a29ec00d024a0adc0598ad9169e296c1e38639137e1ebc1e58e7f0fc614f45514b4f8c723c644b989711a660e643d78317169e10c41b88d3501fa3c025a7cb4f1a213c6658586391dc31ebc73f87df169e3cc25f3c39919d23c245b246078aa615ea092c00d062e049415b860712e625c44ba88af1a6634bc6ca8ee114b60f1c5f38aa3071a0dbc1128f1897cf2c2c3d78e5f02462f9c7908f531c2f16244e88afd15e61a446d18f59190a1ac42448257095e1df4466856b1c2e12fa790cf3116152f9e72f831717cd3b8618b83991dc22a8c1b8836f01fa0894780cbc315f93b861d78d119cbe0e645f3c9d115fa3c8457946078f5e1f8c31a87e116160fde39f8ee0856f003440380b2824b00340598435086210cc688897312ea25dc457889f1b2a244c092838b0732201c5518a5b1616397c7a381231ea60e2c18b82b707f20d3406685a3094e274457e8be715e50ade30389bd147627fc15b83f68c0f0c043bc872115e50fde1cc89bd147627fc776886b16ca3d6457942b78b8616242f386070b4203340dec31707ee0ada092c0b3001a34444bb891312ea36544b888b512e6227c218880715462d3c5858e5f024a18d47808f2e824b28ec4ff8433086a10ac2e185890f5e04947a38f4f037a0fe46bb8f53840a2bca0decf09062e2f5c7538eed0efa19d443582fd037a11ec1fa83491aee07ec7ae4f4f9e120c5c5eb82550c0f181c7b14f4794b610c45518a3d137e10ac1e5873f181a2bf2092ca3b13fe3c2418b8bd7086610d4215858919d23a9c798877d1ec60bf43038675037a049423d83f506913cc639f8f1993a22bf2688c4310f5e0f2c78c8d110c6a201c5518f2f9e22296a78cc4310f5e0f2c68886351e0304744038b4f15463bf62d785ab1d7b1e8408b8e890c2a03d460c4e898b423efc2ef4e878ab2142a688c7df0e7a344430888290c2a184c4df8aa300e22c2c39f8b0515fa1a743c889c906660cc428389449a231f7c39e880716162a8c39f8b0515fa1a743c8833306622514500c50714022fde7ec85dc969f0ebc419c80715450036059800d0f66203229ec42b0e650df66128868801b00344b98c4f06fa29a4572839b1e9d0df6006837d106629cc5638bf707160e341cc8aa11d7a2c2452c8ac7146e27ec4dc8a7312ea36544b888e512e634bc3d783171a222bec373873f169e2b5c2be85e911da172c2e6853d0d321a5c0a6805b060200443be88e31bbf15ac27a4d11958e27ec4dc8977122625c447287af062e344456b857d0bd23cc44764d1194b20f2c51c89bb1d0e377c6064bf786fa00344198ac713f626e44bb891312e223944b9889f0f5e0c5c4a38bf71e8e2b5c2be85e90b7223b42e58f2f0b992fde006897306fa20cc5638a731a660c5c5fb86350b72296475d8aa11a2210c47e4836e9d0f04441d68a3913763a1c60685b519860e142238f789d0f044419983310b6a133c49a4bf794e61ebc5638b0912e634bc5fb8afb1a6a1cfc55085b914b22d3e1d68b0914e62bec37381111eb628e435e86bf097a086c2da8385070e197432c83330662111c5a74bf7958e25cc69983170b72344452c4b4f803a24d2419c973189e3c941cd85b71d0d0df60068973113e1ebc18b83cb106618d431c837d14e62c3c56b8f011f420e647e6437d801a25cc6278f19001a25cc41986390c6a227c18b83cb06fa3d4c7e68a66906700343d78317169e2fdc53988331d122bec69a8aa114b225c44b98d2f0f5e2c24373873f1dfa23b47adc69115e13bf63c386bd104712f4594453d92ee244c4b888e512e61ebc47689e10b9a14f434c8697029a052c41186749d1320cc52c89731a660c5c6888a73071a3c5c5504d1197863c5c77e49e18bde2782419cad7146e) (ReplayFast.packedGroup 6 0xfec3d7843114c20ebc53882b71486048c08142b780ae00342188a61075e049408e82b70c6a18e477e8a66856f29c42188a61075e0fec3d78103820621a44af8bf50fbe1cfc4e88a6c820729c42188a6108561ecc3d783cb0bce17b4533810304b325c461181bf8f7a1c74535410394e2263c3ef873d0e7e29bc536869d0f220ccc1988a011409015e092800d0206015c3d78fbb07f60c5c0df82590c6a18fc31e82b70bf221a44b2895f184634cc5fa87e10a86123c7ef838d1b7d150e01d803d13960ddc7ea448f862e257c45983d305be0f544b2889f1782020c41c8b331122219c7cd85811f0e05440fd8f92856f06fc12c86350f5e3eec55d887d071a3d7c7ce425987f61ebc3f189711846208a0dfc7af1f760fec18b82590fc606fc2fc81bd04b7323443441bf873206fc3d783171f1e3eec4ce89df1f1909661cc81bf062e3e3c1fd897312e2227c61188b517822efc784886907aa0f4c0fd85fd183906f61cc8cd280af10c402b8635037a0adc43e8fdf1fae10c431a8f9f062e0fec4348965113e257c45989671b2a1f74247825904b61c94180866f0ef5096e18b886912be22cc3d783fb086a036c31e8fc110c618e406a815107ae259442381e30b1a1e3212cc34d04b60964102866f0efa2bba247c31707f618e43d78bbf06923c244a3886c856f17e443e41bd87f60c5c1cc81bf037a277c2fc80d910d20a3e6468348837f16e450d41bd8f5e0c5c1cc8f8f0c720fec0de886912ca257c44f88b3177e0d24784886c837b1ebc18b83991f1e1f7431e85fd0bf219b44ce8dd91589015e21883fb0f5e1ccc7bf885912be25a45fa89130fbe33dc02b85ed1b461ebc4af8bf50fbe0c5c4b2889f178225a448988cb086610d43c981bd0afa27841e8878d0b960adc4ee849700b63ae47e041bd8f5e1f7c2198435158a1d1447c40578f5e21644af8bf50fbe368c42c8969122633dc3d7895f17ea1f7c4598965113e220c2198431086a0fec18b81bf00ae016c10081bd091e397c06a85431f82207c4218fe510c623ac41788790cea0544025857107ae1cfc180876f051e08c413045438e8a1d2454f8a571e2e2be2247c43108560f2c2fc86a9143a267c5498ac5181a292a0dfc85912d2244c67b87af12be2fd43ef831707f6259444f8bc1130239840df805901b60d340fd8205091e27747e0448f91ea233c7c3878d091e166a0dfc7af0fbe0c5c1fd889f178210cc21a82b7040a0d3406a858d0f1a24244358fc1037e150c33a42b793ba0adc5774e618f5e1f7c72fc43108560f2c50e899f15262b145258abb181b1cfc6068ac0930317fc4c04da393ee1cfc4e889ee99ef286c2fc8da293bb1d1457749818bfa17e47758745158921661fd87af104721a43de85f9158a1c7455f473387f60c5c1cc873312ca227c4f4834901b22afa399c7af062e0e647c7843307f621a43de85fd0bf217b44ce8a1b13be2b143928eeb10761d1444887df12e625c444f88b50d772efc7d786ba8207003409283fb0f661ebc18b87330c6a18e40818ad5104633dc52687a11e22398454a80cd08620e347e88348904718e450f89e3134218f431f87af062e0e647c78f8d08621f744c08fc1152a25944b383af113e365472f8be71e121c8c7b141038c7e18e41fd87af062e208c4ee8ebd1de60e347998f5f12ca257c44f8d3311660d241b883d5015e040c42c8fb89de718f431f86390c6a0fec3d783171fbe3f5c335886912ca257c44f88b317ea0f541e987e10e8e020c41c889110ce3bcc0a8805702da0a440fd834c9de7002c05781bd05213af631c86350f5e0c5c4da8a3314ae3e7c788838d1f223e924eec63d0c7e18d42c4879308623f7c7eb89dc9d130c043928778978300ac016834c93bb10cc47c48238c7e18e41fd87af062e0e647c7882313ba3ccc4b2895f113e22cc1a48bbf1e120f541e980cf03f605444338bc117ea1f843a3829093bb0e645f187af062e3e3c1fd89dd0cd621a44b2896712be227c6ca88b317ae0d245df8f0903f627ac3ee84330c7e18e43d78ea7108e027c72f877c9bb33f047758be706021c944508d950ef5277621887af062e0e647c7811d0c7218d41fd83af1bd2275c5098a151d12179c308861510d201c44b2895f0556227c4598349177e21b60fd884690471ebc18b83991f1e047431c863513ee26d45198f8d0b5616bc2188a9f075e3af2399c1250f5e21b44ee873312e2308c6ec4733801a049443688230f5e0f2c3f18e7f08563fa44ee87af0fbe1d143f18433086a39fc006812510da208c67b85890f2626044b489130e66368c47cc83911f217026d1c0a1013a19d2399c42b079617b44d18a4d0e662a524c0c7af079621a472a89810bfa17b439289a1143e3baa67bc7af1efe0f1c2188fbb14992776006812510da208c3d783cb136e295c56a83c71f7610ac2188733153d208e1fd8317073227745f18cf71b460e643d783171f1e208c3f14eed8bda21a267bc3fb062e0ebc6d18cf69dc303347794cf78f5e39fc54c49dd8f5e0c5c1cc8f8f15aa17b47dd88690862257c54f8bf5075e208e41187de90db003409283fb0f5e21b44ee897312e225d444f8c23116a36544348e550f7a179c2fe8cf71dda1ebc1fd87bd0e4a1c6c43485fd0bce395418b8ee11e3a0f4c2d080cd069a096c12c8f210e7e3c62790c5e70b42))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c1c68c0d183a2d94671882d10ee23a4408804b01aa331c1a682fd07ea098423f8231085602042b7886c983b0aac18087211bf21dfc2b3868c981b0c5c1fc8f9296c30c5c784894706962d846714819895a1c7c7ab41478f5e0c5c1cd86f113da253c4aa894d18c2319c4428bf517ae1f8c73f87df08561cfc3a28c0d028e21941028f650696164c06a8f6f0f5e20547e041478736292c54981cf157e0eb441383f508fd044e3d7831701660e64089814710321f8a0a3c11307321ebc18b81470fbe20664b9889f1dd22b1c06c8db0828f10c42198435146e27ec4dc83990f5e0c5c39e873f0e8a3ba45818afb1f82210c563869d111621e406c8af11cda08141a588a111362e4444288b31032132436d821b04be1db47ab86af095a1a544848eeb0522051c1fc83d682270e643d786f113da253c4aa894d18c2319c4428bf50fc61f7c3a28c0d022616ec55f4113873233a418b8bd71e1208147b2834b01b2277c7e081131dd5303630e8eef1ad2209a5ecc7af16122c2c1cd8bd90fc625cc6278be79fda1e5a5ecc9b7146a10ac2188a9f17b2295c0e783ad08fe10846018df90af21a325eccef50b762b1259ac1cf1a5528060598b351401031e1ea80c707a52cd63d78809161e2c2c7f0894f12aa25345fa89390fc21cfc5108afc927318d42188aa31e5e319c79f8b6f18c21bc41cd89bd147627fc18b8ce914422bf459a8fc112723baa59ac5491a21288631a8b3c94031ebc5008a210fc528065008a2192e6313c4048fe094031ebc3ef8433086210d4215880913fe28ec5878b0b15460e6c378873f0e8a1e5c7e08843129e25544178879110a277452d804b039e0eb478382fd08f60fd44138af293bb319c63086f1073626f451d89ff062e2f9c49ccaf30227081438f834b0d5e033c48440b38166040c5478a89022618d449c486d8e8e0bfc43649bf9146262467185fd0e461eea4c4c5ff07fe1efa49cc7af0b5616bc25e84c9098a1304542873f12721f844b98d2f12ba2a0a49cc42b086229e41d78119022e2eac48b86b986623f4a089c6b902062a240598a8f1502044c52f48a387fa217e39287bc82271ebc08987e312e625d44578d331a5e36544518939137e29e44c4831d13a20e2c42f49bf9272044c3d787e312e634cc45189751b2a34bc45783af13a226265428a831303321438e8d3d176d228e39e873f150e2a1434e86f30daa086c4e8838b075e228a089c7af141e274c4c8842b086a10c453c83af1272044c3ef897112ea308c6ca8e89191617fc6228f62822728444c9873d0e7e2a1c542869d0de61b543698243048a130c2638113008924e63768a8281671ae43d9880d016523e615d87bc90fb24e43a646b9820602cc54688070d7121b66cb87e090bf3f8c1b846b982062a345408a8b0d7216dc53e421f8d32087c35f481986021c84101825f1ee21aba35cc1031516297c54186ef07961ae442f87968d73040c5448a81151e0f2c4a68bf51032291443686350c7229fc59e86b9150a3ce453c486d948a2a3c3d783cb1e9520660818819151521ae4678b650406384a42fc38b1d6e0e7c76e48599f7e169240cc5bd1501040e1e58317001a27045018a3f14ee040c73b83fb10322c4442c8399161a2bd410286ed0e3a1ef44b28967115e220c44f8d95197a3d5c357834d15fe129c34786930d2a03342d18acb095a150c06d80d5105a205c379804b106e3a24180873d1312098242cca7715ea2f8c5864847922619d240cc39b1f55040e00680b31626201c081476f8c26167a081c00d15d22c4408186bb8b6e2b2a091c56d0a421dda081c123020618d40068b1114ee0e6c58686f10f2e25345a683170ede29747888dad1549040e0068b1114ee0e6c58686f10f2e253c6338c611626162450189c1062e1dbc57a8205104e0d2c1fc80cd0d763b3456d81031aaa053434986951031208e06685a4824700345888b0d024618d453b839b0de21e5c4a68b4d062e1dbc52e8f11154a2cf457f82251b560dca3b7c00d00ae2c42399c69115fd1aee3098cf517b10f3e1028a210695048e0068a7707363e8c0068a7707361bc43cb894f16260c5c1e783cd15ea040e6338205069603346208f2315b5015e2de8ae8801b015c059800d100e2b9c5348ae30206048a092c1e30521048e0918635024a0e641c6866f9f8a293a2b8c3170bce17142d083d5019a3d0a091c3fb0f5e048c3f14543840a3e6448442b7907622441fd83170d75040e059800d00ae201c5718ae714d20adc081448f8e461dda15bc635056e3f1c52742b7873204965f18adc820700340598057100e10c454b83af15c62b9c1fd87af0206048e4b88c230f7a1c7456e41038f5e1f7c39f89d115bd031e62387e103f6067c16f8bcc80af00343d7812500ae031c53285f910d2257c5fa81230fc2040c53841238f5e10c45308a71024618d47888ed682471f7c081c73d0e7e29bc536869d137d031e02b8125020629c43d78fbb139e2634505831702461f8c62387e10c6a18fc3a3873f0b5616bc4218a6f14da133c07e88790d3a1e44063890303a60cc41178a6106ee2cd461188a88247263450583fb062e25cc4b8889f184622d44348e550f7a0f541e98fc30bce17f438e8837103a20ec43988671122048c0a8800b015e082c1a6412380fa0a442d081d710bd040e0068057024a) (q (ReplayFast.packedGroup 6 0x1dfa069c965115e1bb410286af0d261e1c7ab889f062e0d345e0895f119622cc59980d310a2237c1e88cf70a3e3f2a12ec80b0d6d034e45786ed040a1abc3498f57113e0c5c1a68bc11666233c48480d304ba016c25744f38f5e0fec3de871d09e3049c24ac39910163ca2093c433086210d41fd87af062e1db445082b7024e25944af889f1166232c5fa8bbf06923c243ef81fb0e8a2ccc445829107ae05b40578b651eba204c2f98f0509e10ade42e8a12824f1ebc1fd87bd0e4621a4451843111421db421983170ed23bac40e883710761d1442a887911221f7c4b9897112ea220c44f88b5177e0d2415b81fb103617c440b80df0b0613cc3c684950d2e153c11887730eea049c13248a190ba26523b6c85d13ad1da62198431086a1ebc18b825502e2228444d888511662fd41eb87df0e7e1d143b68769179a0a44448888d1b2e020a5e6c1fb03ba097a4bcc3fb0f5e0c5c4da8a3311721f8c4b98971184622d443487bd1f860f544bc88b7871a22da4bcc1710a4620ec498889f13d21caa45cc431116f2a7c42ec80b17a915a623f82e906fb0b2418841bd828e02cc1be885d17ca18d40de8399071a3b4c52c41bd8ad221745f28a3713f626e41fd87af062e06f432086430b8a25944af889f11662fd45df8f0907a620bc0fd8bcc8b8b190c32083fb0f5e0c5c43488a30b8a17cc2fa83d516ca22e45998979105d06f642e8be5146e27ec4dc83fb062e2b5c0de896512be227c6888349158e033466941bd90ba2f9451b89fb13720fec3d783170cd221a43de8fa70e46180c688889b069206f40668a59039e368c0cf81a307aa22dc67a8d331ed1368e1fd87af062e3e5c7a28f49105d34461fd87af062e22cc5fa83d5105e311c0cf8f948ad321745f2863508622a8468883990ad1347638e87769a2321745f283cb1c412f961fd87af062e0e6c37889ed129e25544a68c2318ce22d46ca8bf510d21ef44518bc1068e20bc12a871b0e4607ec5f283d30fc21cfc7804be584aa0c5c1fd8bc10f5e1f7449c8ce3056e22242e28f8897af0c5c1fd85970691213e0e78cf486fb051c1fd87af10ba0df43f1897312e2313c61187bd0e3a213c1cd8af0909f0f2c688437d885610c41be838b07360e644dd8aa114b204441c1838706620ccc2d884c100890df621983fb0f5e0c5c68e8bd706923c24066837d12e625c46278c23116a27b443487bd146e179c12a8723056e17c4427437d862e0fec68e8349019a10cc21884350f5e1f7c39f8da3146e2f944f6837d129e308c7da4da3879638843a2873f1e120c5c5eb843308620fec3d786f113da253c4aa8c23110a21a43de82550e461db441b8eeb1b2f21e401c8f069a7b17cc2fa8eea86fb28dc50d89ed0be20df269ac95f1196172a5f2cbbf03f63c2451b8be513da08c44a78d3510ed25ae45c896a9a6b0c5c1fd8349184622d443482551eb934761e58c0512b234464f68e2097cb026c04f8a370de227b45f2826499ef05340a480de90bb21745844cf5875a3b9a42ec39b07f6209c57741478166044c0a3885d14e930660e7868690bb20144c78a0d17ce29ba0a3c113016621740a38af3040a202c31a87af062e2f546108c3d0f3e2a8c52d838b086230647e8834a9833033406c8ac9183216aa669c6090b41051e4058bd519ea0e3418b880b17aa33d42188635028e226c5a68dac828f202c1fb8cd3040a051c1a58be71ed6128a67ac3f7132e2f9c54e49a397ce1f4430689a299a726ac5f38aec90bb044c0598cd310161ebc5ea8aa31a6a3c7a0a3c80b17aa2bb454e885d040a0e341a580cd01b2051c5614cd390161ebc69383f717aa334c5f38af71a6a2a72669c7af135e34d44cb4c458fbe1cfc57b4113822629d40598a6f1012263c5068be79d96188c5f34bd98ca6193c5b54b61807200f44f58a01840a098a49cc0a1013e1df2417c7af086620b63a387e08b273d941028a2687ef0fdc5ec44a3806600dc4cf861d0b4d0fde05280a909461a320a3c61d0b41044e50080b3022618d40a383f7137628e45878cb917ce2c0a1fbc6350f5e0e6c4f6894f12aa25345fa859312720fdc3f04593873627b44a78c671e7e0c5c5eb8955110a318437887af016620bc4a38c45040a20647b2834b16ca03642c9882d11da012c349869504c600f45b04c458c6a26ac5148cb915da2f9e7658e51084237e25ecc0a501521a2a4eeccb90026268c3068cc70bbe071c0b2482f873618d4417882707ea21b450e899f19723944561486d8c3a1f42417ceef157d205641f882b0095051e31a87af16122c2c1cd8147129e2f9a0a3c39b136a27dc18b8c6118ce3cfc0a38ac515de0814377834b0f2e03642c980d512aa253440a8885105a2254025826704c60b5c18241478c3a167c59e8aef094e347457c411394021ebc0598bd9022627fc51d8b0f1fc20e6c378894f12aa25344428bf50fc639fc3ef842b086a10cc551873f0e8a210c599882f10f2277452d804b039e0eb47c28f0682271ebc18b80b30796044c0a38a59039e31144b98975115e220c44f8d951dd22b1c6638ad70afa21b43c64cc78c1a191c3434c45947226ec3f187df1d2a10ac39e873f16060eb423f8afb0d3a120c2118b7305ce36da60ec56f00ba23aa436ca59039e28dc4fd8a39137626e43d783170cd22bc473682050d261a4434a881916c2) (ReplayFast.packedGroup 6 0x267c1898017002a004c1b486dd177a1be437989ab1206243401282050eea1c745db89c3124a30141a588011ed53bbe5ac85b08edb19443b64ee78fe23af63328663089a025a5dec38b06d2005c00a80130f3e2ef44c5884d132e0e344c786b70dea270c7698024977b2ef44d5484d806600c44264bbd802e00540098399131e200437a89c306f33af4012436986d226ac6f4899f006e00c400b8015002613a4276879b0f4212f4264890d06f203641e3898a86f31a446f4899f0626005c00a8013078a240c10286e306962ef444f894912ca0cbc1bc899b0b5e21a433d85f9134d3b764058c689daf1bd4769c9ab1d7b1dd4486460789d2181c2764eb98eb226ca74ac0970eae26ca6eac4451ba92d5e25684ab16ad3a4638e89aa9cc321bc4af4e5f8ea613c2710c55b0bc5376617684829b6f0054009841f081e0ce26d8c3c11b4703c41ad4d97884a109c0384d819c0a184c3e887cd082e106429a80709abb056c2f14d11858a0fc267bc20514ed33d61f682c307e5303618a86df0d2232f4112891d17722d3435f837306de06844634be58eee2fbc3cb4bdd834e1a125ebcd7907e20bc472c4bcd8d1e07ec3564bc18f22030c19a804696e3318449e486b8ade21ac4744b55915e227c4c0c6af12f31e241a3493188aa0faa493c7ab11f7203c55548e7944a006c00c8942917307fc5aa48b788021ca43de48518d2a0c6447647758f4e1c7434886df0e7e21443ef87750d7a35746c089291a5e00bc28f8c61184624fc5db87bd12721ddc0bd82b900ba317c33688eb0add1dd639f87a710a21f7c36f86910e3a15243ba893f127a22bc61186ad0f76122429e851f119e165425748a187520e023bac7a70e7e21443ef8549007e1f843ba81a50dbe1a4438e89390eee20fc40f88e711b622843568b9112ce1eec28d866d0add22862a48489097d214639f86df0d221e9c38e897312e225d44578d2f184636545db86ad192232144c087bb0f7a24e43bc82b90a3e0b5c0bd8b62904f2254181481b8bce167a3bac73f0dbe1c7417082d9190a1dce49387788edb32ec2d5476987722122395c6630eb61fda35bc801187919ce4018e568b8b06bc08d45bf8d3e1a8448c45718a92153e0d28b328a870dc417083728a23033c18d834889e7013427444f18f1e3a4224ac6ef0f2d0f4600d801d00850bfe0e78142856f190464c42598736209a0fdc4a70b3d051e0e783ad0285049e2be85cc81a7253c3cb40c78166051c0008a7101a6273c4c68a0b07f61ebc18b812703f61f8c4178c47018e25944af889f11660f4c1ea819f1072020c59988671122312c1a68c0d01aa05442be878d121229aa0fdc3fb04b1076e5b88348824f273c4c68a0b07f61ebc18b8669024e29cc0ed81fb12e220bc62380c712ca257c44f88b307a60f540cf80831122312c5df82ad8716078e405879e83b7263450583fb0f5e0c5c3f1897312e2227c61188b510d21ef445183d307aa05c4391871d120e207441d85c710aa21d43c681e304162efc1a6812919ed049e4e7898d14160fec3d783170cd2049c3f1882f188e18d40fd894f018e25944af889f11660f4c1ea819f108621cc15681db1d6d0ab6591834703ae0ab4105412787f60c5c4b98971113e308c45a88690f7a228c1e983d50e461c740b8881d1076241c42a88750b8e1e340f1820b068e0d341ce8cf681a710c4530885d14e6049c31a843114c229c406981db873a3c44521412794e610c45308a710f5e034c1ce8a43024e076c4af8bf50fbe1cfc78b8a6c83b7290c2188a6110d217c453381bf8c8e3c420dec1db0415049e5398a7101a60e742198435139e282c3d78669024e257c5fa87df0e8a207c47d85be824f29945398a7101a60e74521838b08622984215898f0ce5034e0638965189e2c8c53540c787f61ebc0df4001828e02cc0de80d3018e0adc000838d024d07ee1fd87af062e308c45a88690f7a228c2e283d50e4605c4483400187a20bfc00083fb0f5e0c5c24a81fb05fe0004279889b09e113ce43486030f5e228c300883b11220fec2f8831711662fd468883d3105e1442278c2ff17ae21a224ac7af00fe01ec04086411f2d0bfe00083d105fd00063c9831700020d8c45043d197c6289a17fc3fb0f5e0c5c33482ff07a207ee4b2895f113e34cc4598bf5177e3c241e983d5105e07ec0cf82911122020c01d83710ed90f461fd87af10d23e9c2e2857113bd0bfe3d78641188e04147d342b7818e0adc5f1843110163dea15bc431024f0e64093825d901630f2093c80b1f15031e06988b9146626d44fb8127116e0fec3d78317018e0fec3d7831710d21ef4300860317ba20ec5b289310e5627a444d88b317ea0f4c1ea87e1188e067c16f8b32824f22dc51989f707f61ebc18b8669024e031e4b2895f113e22cc5fa8bbf1e12031a093cac5146626d41fd87af10d215c47d340d387f61ebc18b897901a61f8c4b9897112ea308c45a8d9510d21ef445183d307aa1c8c38e8a27092a227c18b83fb177e07ec0b88bc10cd220ec5b2889111d20a44040874705fe308436e856f0ef9034e21882b712f210c43b684f301a61ebc4af8bf50fbe1d1418b83fb12ca227c5e088af086610d459984f1040a1bb438e85430d5d034e3d7895f17ea1f7c3a289671b2a049c1cc8433086a0fec24a86ed0e3a097406980a1013e))) (q (q (ReplayFast.packedGroup 6 0x11ac1b783711336086c1fd87ab10d2262414083d50bfa17b4481819b1e8936ae0688033006a0d741af84e708c21fd2034cdab00d2264c227866509ce1fca4d9c81d117e1012273c0d1006600d41ae846f06bd01a64cb8017002a004c6d58dad126a113c0498069072219cc33289a70fe61ff44a280250af6139c3cb894f184626cc6db88fd1b1e1ea459889aa9b6f034400b801500263ca443488ff02c236dc2f244e7806e00c436e86e509ce26ba6dbc70d07e526fe3d589be9b5b113c4008de08fb7034401980350fb536ae75c8e94987708941ca8c3b13d932ee20783ea93f303440198035083e0d7a4d1c4a3134d261e068838b072239f44c947db87760d7223ac40907d503460688f3e86d30bb418841478f5e10d472340d1802e005400980d1129200c40a38b35131504ee3fe8cba81a31f6c18989f91e9625345a68dad0fb604ec21580d1138611d43f940d1802e00540098437086210e447f8329122e0da477a8017002a004c4fc8f4b129e319c630894d004a26144bf89a30e8a2ccc41f89ab002e005400980d1004a0c4c4c2897f004e261c48487210e3e21bc6718f8701b607fc1a549a382760d8c6db8dab13461f3a6d5c017002a004c4fc8f4b129a2fd43ef89551b2a253c6308dab004a26144bf871b0eee150459989871355263e3a2863d0fbd261e0688dab062625fc013898e86d3005c00a801306d224d409d83631b6e1eb447e89871b6a1f444cf88091e11261e4c3813a8fb704ec3ed89a390123cfa4c7c90910de1abc0ff8f868fb70d8c09d87db1b6e1f424c3c60d1e7d1f6e7a7813b0f96005c00a80130c6a27e47a5894d17ea3c844e18919130e1f6c3f187ad13463cfa3edc017002a004c01289f91e96253479089c31e9e26ac38d894f18c203446d58313130a25fc0138437086210e447f8329122e263c3a287db1666210c484886f0d5e1ab424681ff102d263e00a8013002e3c844e1843111fe0ca448b842b027618d40128369126a27e47a5894d17ea24647a789ab0e3625546ca83631b56261c03287df0ef21e043d682fd1e0e268c23e8e91131e3d6e1e18e9a9e9f0d8c09d8db70f9d27e61b1813b002e00540098369126a0e2c1c889931b6e27e2790c6511e7d3a4609d8db7090111d63fd8f3e82773cfc00b80150026251479088ff02761e9c3d489c31e9e23f209dc013002e00544a28f2111fe0cbc4cb8329122e0da449a83911bd2267c0128f4b129a2fd44a78c231d2226144bf80270f761ef40bd86010be210045b288fd1e9e270c4d9813b0c6a1f7c3f187470e8a10e4599413b8026005c00a8f2111fe0da449a8e910652245c197899707223d2c4a78c231bd2267c3dd85f111fa179c2ef85dd02c2141404b8015002e004c1b48935004a3a4479088ff0652245c197899707223d2c4a78c231eb6073c7ae87bb0bce37a44cf85f111fa177c1f483e5129a2d346d58313006600c40a1813b0d0a11d407e856706e62f9410d873d05f53d6e0098017002a3d6a7aec013002e005479088ff065e265c194891706d224d41c88e911e96253c61187bb0bce051c34381cf13153d3e22288031e8f192c3f94f219e8e3c844b28c4f1e953c867a387ab1e42269c1e58e91002e005400980650f761ef42f383fb1b6a264c4cf83270be2265c47e8f4f1386200c32587f30bbe113c0b24f479e42269c00a801700260e2c1b48935006600c47a38949064e245c1ce8f4281a33cfc00b8015002603447adc14712293cc640487d0828f005c00a801306d224d401b80330b763cc2068c017002a004c0688949006600c40a34f538472111c1c340d1802e00540098369126a00cc01880d107160e5c4c58f210286073c4d340d181a203fc4c580fd006600c479f81cf0275034679089a701a23d2c00b801500260da449a8f21134e37a44cf8313006600c44a7894d18ce2d341b8842b0b76262c72b89c3086223fc0e783290286245c1e180d512060d2c10289aa9b57005c00a8013004a0da449a883d8dd626aa068c0d11006270a068cf21134e005c00a8013101225143d38f471e96253c4ab8c231d221eec3de85e707ea36d44cf80d10be223f43238db5133e160418985df028a36ac41e4f4f8f4e005c00a80131e96253c6118e910f76179c6da899f0c021ef40bd894d169a2fd445a8025062626144bf802708623f0c73f882f188e0dc45b281a316653a4600b801500263a440124f4b802e0054009802506d224d47a4cb2313553d1e0098015002e0da449a803300620e2c1cb8f4385fe262a068c0d501a2264c4c583b913f13cfe79089a69e6710dc72787e09e43005c00a80131e413cc62d1894a9e5f0a8c3894f29802e005400985e70bf23c8e6da894a9e430da449a8f1f8b6e3bd278ec58f11d93c660e784829e1316dc4d34f078dde0814683cd070f2d3c060dc81b307dd3bf62dd89149deb37a44a54bbd889a1fc21b4cbbd06d236144e1436986d2264c194899b0026005400b8bbd13f2107c4a287ab07ea37a44cf8edd134e17e43df895f11662fd403480650c660c9c4cb8e7f1c1618d431c81450bbe23f25dec3690776264a1b4c017002a004c1b48945100e2ef2779c6930d2a20425dec79b0026005400b8369128a1be4379879f1356240c4868205177a249465e871b0f9e0ebc6db4bbd871637a44cf8313180a3dac1a543699bd2) (ReplayFast.packedGroup 6 0x4c046408b8026022a021c013008528160098a04811f004c047404580260112023c013008d27d600989f49d57004c7554dfb802637ea6fcc0131bf138760098e1c9be7004c6f9473980261ce2601c01318052dfe0098b7e9753004c5d44071802601c25b9c01316e52d1e0098b469707004c5c14d699ad20d2276bc18f03060fba606c38d18193b4e61188ed0f76395424685fd0bf236ca75ec52b0a153ae629385089d4306040b24e958e3a2eda6b1c18d1ac618aa748c2c1054d3a2e0c284809cfb06240e84dfd8306059a6f4c391062a37f43cb454f8a82153a6dbc94b0b6e250a6dac35b06be0efc10a4dad8af613926d5c0131d152f9e34e86da91a3004c46841dd83ba08ba4d3c7fb0f9922e625684ab1171262e11182e30d7d23464048be6909b0eac21f88d08fb707fc18c834a8063112c013c3ab070d005e08c8382802b112c3394013802e0054009884d126a1f6c2dd898b004e00c42db8b35134d21363ed884d1b56269a426c0270b72262c1da884c9b57078c1d7802684b7096c5df4d8f8d3a1d547974d158ea21fc2667c7bd0f021aba609c8050f3527e632e85ae93bb190c3f149c382320e224ddc775004901a60348248936f0ba424149af90123402034c2f700d126ae406847e909b213401349a390021e724cfc8070f39266e34b8699102d265e2ee85630e21264e3ab865f0fed06660cb81990fc5261e1d68985822230fa4bfc2f5049124561d68903839e11ea47ec1c70d0922fe22587f0912f0c842c088ec907b21e444b4543882a0d7a251c5f10f521efa1bcc5f910d1044e15183f2820716a427240d190e6082a056c5490d7901a61778712806f21e411740358546115c1f940338fc6311c48740278206004c00a801700d2251401389bb100e2ebc01a8b6d122e265c01b8033187a24542d1838f0e360c540688017002a004c4cf80d90f3e1e6c3c883c50dba1a3c48189ab040a333c1a54069804e26ec03489c3002e004c00a8037006226ac05684e909920de2056c017002a004c379837880cf0a3c3de4027820603440198035004e264c204835e80cb091c36d40278206265c03489c3002e00540098065120626ac1e58067004e22ec10286ef07220c543cb894f12aa3184633888506960d1c0bb840700b60ad415e82671e0e3d5c34988cd1056012c06c84ae804f08143778391062a1e5c013894f0f02319c783834b107a0d1a013c013002a005c4a282050dde0e4418a898512fe009c3cb894f129a319c4728bf5169a0d2c1a38597107a3c1c3c386950d26204405780d5015a252c25185430226269c41f88fd0c721f7c42fc5470ba520f60bb8985004e0af420388c110761c7c4db459788720dc40d187e285ff1c9c7ab851f0f75019e03382fe88d702bc0a742ff8f4e0e4459889b680cf0e4410283150dde1e5c4a78c670b2e0d2a032c0691386019c03241218802217a080c43902020dc2033c017002a004c01280670dee3b4a033c0370062005c00a801309d2132476940658206005c00a8013128a019448a8013002a005c4a2840f00ce16f44d34113806e00cc30985a480cf004c00a8017128a20240334097880e207445f40678fa218742dd899e80cb265c1c88017002a004c0128f49078600cc018813f129a2d341e182ff134e040c207899707220c54068806700ca00c400a8013006a03f41b883730856086c1f683eb050206bc17381670552025c32c85050bba184c2db899e820701a44cd8103024211ac4c589c3002e00540098935128a27e448b87db0b6e269c0e780330062050c1e181128fb7005400980171de911ae00b8015002624d44a2846b0b7a268a235c013002a005c2dd89348243004c00a80170206251403489c3132e04844d3846b0b723bd2235c013002a005c0818945100e3d9a090c99b0f5e10c418e8121002a004c00b89f9122e11ac40387db11da22a41b8836f01fa1e7c1e289031786089448647db900e26ac3488d27135d04862518807002e0054009857d11fa191c4ee4103933601a44cb81030242264c41e87db137520f64cb8069024220f44c948ff8c021eea41ec0d10066005c00a8013006a0d746f483b91dfa267a0cdc7af08620c745fa8b4d1cfe304c1b8412193861ebc218831d130a25fc01383fb08d604841a4889b113e2fd45a688b312ca314473f8c4706e2393c1ea8fc310d21ef40d1883f0a4605c4671412187f61ebc218831d130a25fc2cb8869199225944af8d3317ea22cc1b88c4707aa02b4090819b10b5165e00b80150026179c2cb8f2285ff00cc01882fe88d700cc018838b071e3d0a081c0691386266c00b80150026269c2358917020636ac4dd83c50f423b5c012446b81a200cc00b8015002600d43ed835d126a0ee42de891480d311ac75e806889cf0d74230835e80d3004c00a80171b6a25142358069132e03440328db7126a261c73e880309ce009448b883d0f2e253c6118dad11fe3a4447e8ea11b1e1ea468a83ec9d23196c2354e7d80d21fc2723cdcf06e536de40087f09b6b01a423587fd1dcd11ae034899708d61fba6d5c017002a004c78f446b802a004c00b8dab122e200449a8025130e20f43cb894f129a308c63388b5169a11ac3fb4dad934e005c00a80130b6e21a44a585e71b6911ae00b801500261ff44a28803134e0c544c28031004e00d4215844508d2)) (q (ReplayFast.packedGroup 6 0x21c03080630de61e6c27684eb0ff212d439d8a310ea21c4c36a8f83178216826a1c5f91a1d350634a81d50d5d33f62258cbe8f3b16f451c46c5813216f451243cf8f3a28e404c8a25079e356a28ac74b18a20b846e243cf8d8a25345a6894f18ce022404380850a2a2eac3ce8a390132289405280a30b6e20a450e8d2b1b42285418a8a1107860f3c5064a11814e02940518141028603f45088d7506e11b160448087010a14545d5879d1472026451285bd14121b142db879716a7368450e46c58a2a1e7451c80610dba1bbc50683c30d8a33f228ac79d1472145450e8099144a029405185bd16a514563ce851497773184356488f804203d23cec79d143a20a46a08a2d146a1dd451e880717aa1e6c2d0859f0f3e35fc26a85b08f3b350c043808501123c9c7bb8a3d111e2eac51a86df0f3a0e2c1d783c5078e28545068a09044a0c541028bba8f3b1f640448087010a3ddc51e888f1756201c05380a5090a103c50c879d0df2031a5ddcd3b17763712793c73f146938362fc8d188d8b1b1410c4dc58d221afa6b9c3271141351e2dc8a1c9a7307e41ac4d2983ce0852689c72119c5337e37986d499bb089470646c5814e028c14581e70511145651c83f79efe02666e28a3d07ee026451c87ff148228d451487751a85026604c8a1d07ee028c7c88a41145214546b98a151ef22cd45168a0919ba337a28aca350132287428a80a501521a147c8808914821b145148dc5147a1e9c31a80a300c2018c3ba8b230e7628b44a684c917ea39c43ef85091a512846066834901e2284264ec4a11acd31fe2fa85f316c9271e15389838ece1c4a28ac099143a182464e40998a2a371451e8f91148231fc05480a50146021c042808907ee202c51c8a3510521a143628b350c6a3b446a38a150be215f404c8d3911ea25946898a2881331e9c4e38099010e02144c1808907160ee43cb8bab129e253418a8c2311ca2fd45a685970f7e04842e587df1f0a100c7934d39815202940518143028203342d48d390b3514566e28a3d1f2229043d38c7f0b1202a405280a3010e021404486011f2e1eec4b2895f189e2fd446583f7101628e451a88290d0a1b1459a86351da2351c50a87e30afa14543cb8e7f085605141c58a1916823e4a7cbcdc5147a1c8c51a4f958c061efa7c9c0a50146017c0a18141017e03e2764c3831d920e1a7c8c0a9014a20a432886849f1f1d1c21b8c509a3f0eac7074c7f9a3e28e451483f7146a31fc6a14d139b8a28f43d38829010e021404486c5146a3b4438e8d129f1715042a687769b8b20241fb48c98a0e1772362c0a9014a191c34244a19452018c4648d87105237143628a250ca229042508a349b730d7405f8df28d8b1b1451c88c91b7137163628a391192287441480a9014a37127bfc5b7144937162db8f7e919320a46e2849d0b4228c435288c9017e16c45148089010e021441485a11b8a127451886a5119203ac5d5868f0d8a28e434e8a2d0dc2129c0728a09073a1e5c4a78c610d62081450680610432029c05184bd09aa336410d82849b8b20a42cf4dc382c60fc26e0c087010a022432d86511da217b45124d0f8e3a343c3564d138be21eea66dcd2f0d791b166e08a29146a1b14516880114821dd46894c7f900a1ffc51e8775148112862508cdb16de25d463f4d87893a12ea66dc0a9014613b427286c7097a25745164c7f9b8a1f7c51887af18fe2862250c0a9014a021c042808900c618d43428a250b5616bc31c8cdb09423b4428585df0d4a03144644d13900e28f263fc6a50d4623243c78087010a02243ef87e50f5a10ac76881631b8e178a5e6c1630bc51b163cf838b0f361b744148087010a02245148d87147a1f443e683f50e360eec5d586c5143a16845e680cd124a1be46028d1314191b165148089010e02143cd879f146a20a46c38a3d0f9a1c6c3628a4100c2018c39a869d07762eac51686a30152028c2c484bb0df2139450684bd197a31fc4ae4d878d8a290451a8a290eea370a362c6c51469343e5c889670f751b163cf8d8714521b147c58a3d0f3e0e2c3cd8d0f17c6338450c4f8d8f0a0d1a670c0a7014a3382362cf8b147a1e7c3cd89c70132021c042806100be02246f387f10d8a28b4514871d07762eac2148bb1078a0f2c50a8c0d14193e2e41487d10f3e1f3403080630e6a1bf423087f09f130e344b14f87890611142144f85886e1d1c3f24f7f8d0a28927bec0f10b413dee358878906953de64048a3d1eef1dd451a4f71887e3dbc0bf8b409edf0e8c1ad4f6b88462d1a7b4c4151c9925fe1c2897f07053d9e01080f69ecb0a9438b4f5f8822104c0384b7d8d4a1bfc1678b7d1c393d7615183eb05f21c4a7a7c2d910593d2e3dd87bf0e460ffc671487190e225da7a4c69d15321dd454d4f458eaa1d6454d877515493d0e29b818f00e1354e2c18d529e7f2d1c21387d09e5f08ec36a4f29889e1fca791c7fd177b1d745de4f21900230aa78fca150036006400e89489e130cac1968daa9dfb00bc01686b298bb10c459f836f0e7a3172710ce210bbd36060c580f48027004c6c04d978026365a5ecc01317b10f4600983d09ca3004c7284ed580263b525e0c0131781380e0098e028257004c0954b1580262c5265ac01319693bd60098f7896d7004c5b54ee780263df2765c0131d953aa60098ea8811b) (ReplayFast.packedGroup 6 0x16e455a88b114910a9e38882a70e293f4620f8fd0854f1a9417882a69fa3017c3d88f3f1f9a39443118acd0c4e2aec2db8ad70f3e1ec41e08f3a9f9b017c30b86191b2e394279fc05f1e7e1f327e5c05f082a39443e8818d06b53f2602f880716293f1e2ac849f0a113f16011850305512f3e37b8bce9f87045c1c44fc1866e0cd448b4fbb8eba1fda793c1af1e4d3ede2f88d189f6b056c1f84faf8c9e38d27d5c58b0d613e9e1cb8a788413089411482089f4b073c345446b8ba2172c0cf846a9757113c2268baa9f4704540454fa1836a032a7cec971167d3e6e218831d06ed3e66083808a9ad71e9c6b54f97816629ea7c9c77515113e4611c8cbe9f0f05b44e24cd1846e0a1a5bec05f0a0e13fc0ad816300e22df4046454797ea232c3f187df0b960b942a38cd09f0b29ec18e8a789f0714a42854e619cc21eea7bfcab3155a298c5578a171522276c4b14f79955a08145314f778bca17740c181649ecb01ac3194f5395661c745564f27818a059278ac05f0fe635fc3f74f0780be00641e84ebb8d223aea676c69119d93aee35e86e30dbe29c2354c6a9157a17c45664e97821603e40a14e95853e0faa749ce910bca17740c1852f0c653a462a885250af53a0e46985e50bba060c29986329cff043c2d74e4784720e02719c1b71ad1382e22d8dc09be7198c6f6c7570fdd37063ac87f09b730be43b14da180be006c00e80191289362e27484eb0a5a12ea6c1c71b0e2238ba6bfc1b512d935d6026828a9ad30bdc5144d5b823216ba6a3c5b9148d28a602f8a289a5b017c3328eaf0036006478f804500860e22670c6a90f75317618e8c5c8003094400040c78fb2031a006c33b00191d861998dec8ebf017c0bf80708c5b1d7c04a87608c5318a4036862c90d7028443540018fb2000245cc02d117130ee3748c3a818f0cec063400d8fb2003266bc5b91d7533563d78e82999f0e6c7834caf893a362a655c9ad1e2926263d5898890331bb440c48a38f56228a4f0c7b113c132762b18e9282571eac095496f8dc625ba2a7c0a10a9d0ade3d682b68ae300fc2b84c758d423a5a639c7af1cfd30363d78e0a98171a947b24bfb8ea22f9a498c3ab1ea50ac61978930824b0ac40924bdf85de3e0a5e0c1e91d21171606285c48b7f1a742df455389d2154c2764b6b80be006c00c801d12192d4e6558a4180be006400e801b13e928f602f8c749453006c5b5405f80be28a251cc40f0fa128d63a0853c945b0c741b94a258746112c1c04a1d88623aca50cc3350f2128564008c6894230cbc22a8380941b0c9c08883a70709282608883ad1d9120a600f80f48f3b0c9c6f98db9003e25fa362c02102c90fde5b2854e879f1eac1fd8066879303641c7834886db18f464c412b87f61ef2053c3b706b102960f782468133086c60540638d860c54723892e80bf0f3c520805f1002018a044c3c91929018e02f806314120f1c3cf805e810f0e341028f5717f635da042c1e90429017e1e78a4106da1ff402f406198e6139202fc3f71472018c5048099144a021c0428089147a28d438e879d1756017c1c583c3075a283450a8205062a0184783894f0f0220a46308c6716623d5c1a585f90d89017e0448087010a1e745d58099146a28f438e8a39079e290451280a7014a017c222847b07ea01844a7894d1846319c5a687bd0f861e142f385f9143a018c504812b142a368450840618112021c042879d175628d451c8099144a2c8c2db8b5280bf022404380850f3a2eac51a8a3d0e3a28e41e78a41014e0294030805f143210a43d583fb08f61ef42258965142a313c719479d9472018c3ce8a0893d304446474981854a1c4a1fbccd714710db651c8cd71472018c504836d07ee1e7604c8a250b6e20a47be8a1c8d8b2874253882287ef0f3c5208089010e02145d58caf147a018c50486c5078628341fb80d28d8b029c052806100be3e1c24243f798ce308c6308d83079e290410289e90d8a333a1b6ca390112021c042879d17560db450682051052018c50487d107ea37a46968a1486db0f3c5208089010e02143ce8bab195e20a40318a0913020ec450a83150f2e253c6338a2d07ee0db2516c3cf148202240438085175632bc41480cd1ad126061e78a410112021c042879d175632bc4148981145a0f3c66a8a40976308d41c04a2d819a022404380851756285418a8797129e319c6b4498180c62f7a3cec3cf148220a451840a398c2319c4c040638f3a018c51e8d83079e290404c8a2501462e442de8a391052259c2dc8a1d0b3e1e6c2d0879f09aa16ac2d88dc10cb635fc3dd8c9d1b91258e38e8c0c80c7026451285bd00c628e21b6c5a11439018e1e78a410f3a20a43e687d106da0fd438d8063145a021c0428089083e103c5d88bab1bca258c5c28a0c8147028c51a47a3888a1fc2051c0a30f3b026451283cf148220043ce40a381322894051879c8d8b28641fa8ce08147018c51686c5147a1c7436f8e9503f2021c042808918d22eac65e80a314191b160318a2d0dbe0f3c52088290d8a28e43fc87cd14621c6c0318a2d010e02140448bab197a2edc50681f901471e7c3d180a701461be414247a384e61e6a1dfc3bf0f450db63fc836c94631ff46264063813228940318d468943008c25d40a9862a0dca031c0630d8a28e2031c829079e290425080a90146)))) (q (q (ReplayFast.packedGroup 6 0x2bf42f88ad0a1571b846e28bf397e61e5a854c5b715d1429e2db864715d110b6216842f166542961958335151e0fec55c506d803641b2851c52d0a661a32850c30d088e120a2a1c3290a85427e710892b0bc540de81b835ea13b01c4812902c99a3083c668509b8a52302a84cc5332049420e192886ea0d31d443fb50538d3a1d4463c504f84260d82771c10f1e0d05260a48ee2a0831324820503b85ea091a7f9c7131539332e3328cca9f872cf45e186650cc63c1a755c10b0195332e3318a288da30ccc1988daa87a31b44332866307a21fac3f387e91a5a1e3c52047e98cca198c3f4824519961e3c19890850db5332e122838920fe16a463a47e9866600641228fc287a31b44331866507a2045c199801908b63fca1e8c6d10cc619943f487f108b6414c1e88eab14811fa636886650eba1d44757905312311b4636887e921311b4600f90690da2116c22e90548da341a419987f70da23f0a3f4c7e90fee420c66590850b691fa622d845d0fd2414c82a904f011e1a7c81d837f0db5413e1e8904ea1331fcc3f7845d210625b42d9509787f604ac4b583d4a12b04442d98e570fde11744b64fdb8b7a3f6a849c111075a0e1a848c45b08ba0072847c5a31bea03d2846c1111e220ec4757908b84720e1a844c6f709862c9233cc6790b3d421e1868280a0770074265903aa00b1d6c8025085899e011a841c1192079420600e8918a0ff270c1c48fc3207a411c83e8042938711744e1506fa0d641ba831c4d10892111c831507d899e1b6a83dc3ab205541e621f83eca0ef300c3eb50759786045c82350739afe347a838cb3d0aaa39c2837c1b90ac60be4836c019003a246a835c56303720be400d5069822e16d2833c3ff16c541962248a3d064e0e8c2238f070709418e00d9054a0c3411c36d505f8eaa1d4c783505d90e620da82dc66502321b442da5059864e0e9470750578ea2246282ac4cf09a20064023505384861a8400d875b12a1414619383a52055413e8018a410d8e16d2826c18d01ed412e3ab87f6a0930c9c1d28e46a08f1a8434f8042a08b308c5c35043858e0c42820c6f70db140fe7ef85a0a07b1d6c3ae8f06a0773abc2da503988aa1fda81bc32d0656246a81ac2e9062140ce29b88072066120423e8189078e01c416283ef07d625840d383370c1a059a819c537059601c476b82e7062140c61e2847d08fe0c3c0c48070a05f0eb461f502d81da0d6a815c23d070909b63cb85b707162b741368a6b072a2a6459ac327141a04447858cc3194228f2136c38b009a32c40e7810f1cce03b4136830d061e3c1c03884c50c9e15dc27285330d0909b60268cb10216073c73380ed20562cd454c80fd0fb20a0410d826d08f610247cd8aaca057084c1078071120a15e426084b309c909b60268cb1021e2cd451e82f5098a15dc22f84eb04da1da2814c7970b6e0e441ce8add1532409e0df8a50a04b107420d8070a04703bc03850218bbe17740ad84ff00e1407e4e48bde997f105c5da4c8387661e82018c23d089600c465f810d0f1e2c945d98c82a03b1bc45f2501b900e3b5269ec20f06b131fe3d8894f129a308c5fa882f18fe34f43a286410fbd34f621a88a30f6234f441f8f4a98ff25345fa882f129e308c45187b10fc6311c321883f166631fc7a550198542006a80bc3f10362059a80ac40d081601c2809c4192023105c038500f887e0e02806c29907d5402e1c5835d1d6d2fa62e18dc917d1402607285a09ed73dac53586e915d53dae37086ef14d9017e02f8f6a9e87017c7a1413b80be04ea468c05f11a1004e02f80129b2f017c6cb4bd980be2f621e8c05f07a1394602f8e509dab017c76a476d80be1db2701c05f1c05381602f8e04962b017c58a4cb580be32d277ac05f1de93b9e02f8ee69d97017c7654ea980be3aa200dc05f0035006602f8018803b017c00e4eaf80be3aba6fdc05f1bf537e602f8df89c3b017c70e473980be1ce2601c05f18052dfe02f8b7e9767017c5d94ba980be2ea2027c05f009d25b602f896c80e3017c0384b7380be2dca5a3c05f168d2e0e02f8b82a00f0af44d94dfd87e20fac0d88dfc8aff15fc2c08b38a00b131c36c500380be28a400c801d0036011c36c50018d221b843564d21876234827ffc05f0c2a18440384ffd86ba083c0214ffb859a08627fcc3b11e153fde02f8d970f9e3fd6167835e9f53017c00e8fa89fe71fc46b483888e6f017c6fd87369ebf017c7af4ff185a20b3c1b04fed81da0ee47344feb80be2d1c3894d7f80be0e1436b8d7f0da9387e70f87769fd3060c7934fe5952e16dc5504e5b817e046a636c45707d60bcc3fb4c058372396a4c5c38d044a1b8c34882050d6224744928bb9169a221c6028dc50d820dbc1b9898b04be0d1c1a5854b03420ad40bb883f18d93f8617b82469fbf017c30d861f00e13f663f28d311b893f5e30885e29fab3f4458987a915b53f463d387ad15b13f2e58587a71619385602f8f3f1f9a3f5438d87cb168e1cbc0c1818d0c463f441948fcb1af20fc4407835f07160bc415281f9042a36d41de8fd71c2a3f7c7ec8b0d0f5a2b527efcad70f5a2c427ecc7811a0f1bac6834fd788b237cc7e94e159c2a2bc27e9c05f003200746d54fd180be3cfc7ea8b470c46189c7e88fd29fab017c7e88f3f0f9e109420a8dfb1bf23f4e5538aab0b6e) (q (ReplayFast.packedGroup 6 0x17941f28790a3772a641c88a82a36f0a7438b51a9906a46a48b991b70fd6129c36e86f71ffe102c30985e722de0a748d286a50f1e370c6d54d8995ea2c346c48b12a37317542d5516fa20645ba8d8c451236146de3f5844308821bec59e8bc30cb23c1a848c1b9212146d63c891b3866e0cd46d551b188a646be2d58659235b006c89c4bbba21e1e5c4a78bbb15d946ae32d85aa91cf0ca447351a996b620d28d3c29912314696882829d0e261c5c2828766a34706d478351a19606467e570919d8b6e2b0a8cdc5d50e22158c3b3519986b20d8419680f697d70e545f551978f2239ec196808aa32b183c03851938372196451e801d05f21b6a8c8c6590035463e39e86daa31b06340c7835ea2f3024c8bc518b874a450a8c4ca8710d22ac28c3c2f90fdd438e19390e2a30b07dc0465183954e2b2c0638a7c9f4b200c7d25181874e450a273c32d09cd45fe2b1801c914f0a6c00d86a5114d44f6193913ca2fb06d40d8808b0666032a8bdc7ab0d22343a3f5c7eb106a135486f81b90baa19648b38f070b613db6812835a8fd7437c31a9173106a1fac3098e8f0bce10ac8878f6d160945e604a845ea2eb16cc79385e4a2e7196c86f512d803a006c89650e7a21e439a848c093036224ac2f247eb906a14cc25388d309aa2d6c6c38021201245cc2f281b921221faa86ac80717a942462d8879106f62d64814c80718791fae3f581b922ee2dfc36e82f905ea1b6c37d863515860be417a86db1bb60bac17891290856300c16981f904262c1c86a87e312e622bc3588af11b5340a454147eb804600843f5865f21221f3c6cb8da8a2e720d42998d8716b613542539173037245d48bbc659003945d6747917516093db63dd8f6d160d45d617a82f90bce1b7436d8e2f22b945ce41a88d316b6008480485e4a2df2c14887915c88cf1a2c233879ea2bb376c3dd90c7a18e2592873cc230f762c12804c183036205924fec04717d9239e7af835e906b239c88a89fd22de20d487384b522c236aa41ac8e7222a27f441a90e708a2457426a90090b42396c2d85171a1962c328b7c9fd106a439c8b5c8c921fb2e644a5c043008e16ca473c9fd106a439c46990fd179a17748ae916b0fda158c00e894b011e45b47d486470b6e239a8b6c6f30ecd45ae38a83e70bc5457617c8b2d011922ae455801893fb439c41a89fd222a44c48ae90e7222a44e2898d1310bbd4576873883513fa0be4596808d09aa4572890caf116222c3c8908afaa2d32a641cb8a5093fb234c87e916713fa177464e85631b0e01bc15349fd91a627f42f1516785f23ac41535165a13e058c48c4db79b6e24d28b1cb99228a17728b0c0190ab62f328afcbcd123145762d080bf0b61456e588913f0f2d456657b873f1601353e1968d4ea2af17e45615155a2922c1a84bc317212d454e3b28a40a297452c55b5151956a2c440638a8aa29f40941af514d956e2c4c8a5c0c71519452654380c71561451e0598ab8906b20d4873909f02c60f943c8849d1b554516495849b011d450e193835ca2833de453d513f954a0e44547513d8746275289dc391153944e632c8fd2a26f16bc2d58f07022e132c0234835906a427c0d89131a24e1682032c6f500c920d6873883511a643f489885dc906b20d446990e70bc6058c1f2808d093a1e42853d103160e1f8c4b98c4f0f2e2c0a41ad0a7106944d61938cac906b234c87e9135106a27f289ac8d30bc544ce55385b7155527f600e801913fa12ea898c659225f0074896c0191231429e8538cb508ca1f52895cea10fa944a658387af1561429e46985e30bba18d421584a70dba196c85386f32221429e74782f505f2135421584a70dba429c5615127818243c2853c635160a38bc32390611bb62c0c85387e312e622bc3569118a0c316c406290609d1f3a3c5825125818a17148788142a24738bc3de51218eea2c2288fcac9223b16dc573511b957e44662db8adca1f309b455f50e7a1f2439c88a910aa22f0cd486050f9a1ce445487c801aa22b06e40d885dea1f716f452e50f9a1f21a9488250f9812243ec00f90f9213d444e14f81f6a21b115c22c801aa1f743ec87388d3221a1772888d1031bb62c1c57687e312e622bc356910f9c5e2c12886c1b92217110400d50d59bb64352884c7751601440e8629102a20f39dc3d78ab6a20b0be41788712a1f7008c25d88d321fa01b487d5103a1b22c4a880cbf5188a2c1a87fd0a7159543f60dc81b10bc143ee00f8e2aa1f343c42d050f790ba43d687780b315722ab45578775156543ce19890e301e6084403850f182fe0592877c0b3156d314e18b8c52810f0fec04350ed8db607bc3c850eb827e05040c280f8a1d302cc55850e78cb2437a872cc030fa9438e81290e187460d6286fc4d50b55437657385bd14b5436e75b8796a1b31e9c58250d78772368a86ac94f18c21ac457650d3962243468548acaa19f16dc56050c996022c1c8648c44a19b2bcc4ff8a3b15fa29d45518a8d13170c544c550cb947e280c53b8af515fe2a3c4b18aa4849b09340fb4ddb9bb62bb2864c973218f22bc85b50c58f4e2c1a861c30f05a543063508790a17f103c3ea50bd8eea2b7a85dc35906be0ef407b50b98b6e2b8a85bc6ad15d942d61948fbea167146c48349bb937624127dacf5f1f6942c60da81af07e542be30a85a0a15b) (ReplayFast.packedGroup 6 0x21c4698bcd24b236dc60591a097db010c5f6925ca4b3234c8fc51cf8a2a2d9a2f0c1610c9a17828d3d113046626ea889d113003545fe3d38dae9c531c44901876686130a748d340878612021c8bf88070f99021e18486f3010d27667148358810f021c8b983090df243d48e784b906121be48b983bb204a276492c859d1ffe0d84108925d811a023c04589baa4b71dd45565259a39e168492b91cf0b42135473d91ec810f0c243798086a3bb09141c04087861245748b984a70dba137437c91dd1016217434681cf24862bd455c8b13161a29dc5478087154947768e78cd301d6457425c917324ae477490e8e7b011a26ea921cde524b649647bf51cf89aa473a6a1caf516262bfc5868acb15d21a4473b8d4291430eec19388a11a52490a880cb051602448c880895ea4b7379455b8afd161629d45468aa3237a089439f8b3f071a34da92cc0c715122a1452f8a4514f2089439f8393086234dc59f5257a3be427c49592558126449a6bdd203132e35ea7bfcf7f14f5021e38e8086a4a7081412d4b2f965e1ab28a1c3270752450c3c881eb13a9494658585f915c5493e1af8359078203da926c5e317ee36f27a3c7ff1e8d492e7848790a4933c241ac524786560cb449a5245821a3c1a921c3271e161e72098c38102620e22920ca291e0e0e1a053d025014d48fe26e84d50c8e1a1491ec5b3039a3c9c2ef523b873a295291ccab3018e2a2291bc0c5008548d655b8aab0bf22a9a919c1af0b5d48c66c487de84fb26ac13e8480a45f03bc2d049978a0a265a916c29724570c2c1695229a0324612913d01903ed48960218045004d488e19383a506b1488603880f3207d477690e864d23ba177a90ec5050c9217728c2c7131ad246143b3521b87a606740a8484187ae21041ea521982aa01c28f7c7ab23dd484632d87f29cc70604731427184e211ea745c18b1d1531d618e8aa093eb290463a89f483b7076c3cb51f98c8e1772184c30922fe13548e784b921c9335666a8ab097bb0edc1ae4309861245748fc864d0bbe13745ee51f98612191c8fc52038e220bcc38b51f9861245742ee913111a5479e1c8839d148d1b265568b3f15310c2686f865d0d92480c37b90df22e6448440683089b13271c39f8a9f18e62aca4e3caaf18e62a6a184c6f70cb226ec26a91cf097218d426f87eb094e1b7418485a10c2a3ffc2ea85d7052e479c7588717011a1cf4347878f0196042c8fc8797243a253c6308d88861319644dd9219138e01ac90d8309052e1c4c17b9211018616c48f680f50262487e1068280a423486490849bb803226ea908c06b0c6a0a5c389873d05ee484404680e523f21e5c4a78c61243a1cce57a87331b1148768838daea43703ac10989bb011a0cac90b49bb9b422dac00d89bb20d9485e14b92170119271e90c8071031603a40c289c6a4331a948f649c7a432006c4e35219811a47a41768480a39f2d6c8e75217846607da90aca9f15120e441a4490580322412909d1e9011924166d08b6b00362414012871d2001484610681f6a41f0f0c09f51dd81221d9c8ee520d81221d9a905cab310d22a22904c15f011545ee55a8af1161e2bec8bd8b08a40f0c3c0f9820d03de0b4c2378280a40b1c7409552038d921bec26a869d122216ac5e1865d1e0e417c38986db052e2f7a900cb2f025542f63fb900b0bb91b2688784a70dba1b248b990bd0bce2c1c37b8b05218e346285ed091217947fe1098358a3fb2a643ba8a9ea3f70c3423e51f987163a6c1868482a3ef04ac54050bda2e6234c37b85dd0c8e2b0c5828b07160616dc56e90bd15c547d654991c38b6e2a5a364c7eb09aa45cc364909122ba43a436e8b03160e1bec8df85ab0b6236ac31a81170216470a8dfc32b21814246848909f23a61682805c55d12550b0e161835e8d931bec36e8b5b0976234c036806f0bba178c8ef8bf70c6a3a047938dbd003e1b2410a8b071606402c8df50a7a14e46e458351f3822a032a8f8c48108fa0ee473e51ef87f60f5a8f6c5b123d702fc6d551e98d4a406438951e78d4a0a6c38b51e5a3be16828eec15502be477403851e3844a42aa8e6d1cd0bc547862d88791022e1a9402151df8bba474c2f151dd9eaa022a7c2d12706bd37966f28f84a3b70e0c1c08043047e3c1a8ecc4311525475e1028a60a3ab427c62091d38366449a364c7910d920e228e8c6590cba16c43b08f070d7236aa8e7c4bb11a6178c03691cd9e4e16c28e5c431153947265728a59238f16e456351c5a1522c428e1cea3237f46e485351bd956e10c455151b9953a10c455851b1a1e603ac0215193840a2a328bfc61316b545be00c8164a2bb18245ad50918bba44c4618c093125520d61dd835a8fd71fac618917f2122127424d9193106a129c37986dd22ba179c5d7916ea34b19242b2515da37e46f2618d15d106a14cc8c987eb09aa12ec7ff86f3053a11148d286a523721c5417c916d0ac630c4047515d906a14cc8c987eb0bce129c36e84d5097616743098fff0df21bcc8d8844522b9431e6ed90c6a3630ca4473821119f5457688783cb2362440c8ae90cca3830bc417582d2a3532b0c2dd8a54a3271fac8d4919322ff127424d8717220a2cb41f385e5037245fa8c9c4dd2352127424c849b0fd642448c991ab0c5a110400e86590ac9464e8c985aaa37f115c32f801ca37b))) (q (q (ReplayFast.packedGroup 6 0x14a431951579ffe167a89dc68308e61a12895c3b921393ea600c8fa8a2234084880c60b232943f620087bea19333d47ff5091907e224c1824f658c12167a6c3c501011d350e0378f648fd70eec4ea424d82c244b20bec01d02c21792043d159160d009686f817d004a175c2ea86350a661fac25386dd0c8e196c32c865d010e135437c86f30b62361c7838e29049a3a043198d4300d606340c790c921ea0ea4734424da12209345bf50918c6606240c78ed705ce2e8212dca7116162bbc5598a8914ae08141cc825a9eb740541f74e81900e32d25d0c4810f3211ea450c2f305de1b6a1efcc0309023d6c23e424d882e2e820bec08702fa0932043c4b5010d05f6043849d004a175490190c6810f00943f5808702fa14cc25d85d71ffe0f7c67a833712310f7e19a829907e505f601287eb010e45fc48685d707e60a747ff8b5a804b0094010849b093a0f7c0be85dc87bf1f542f18bf70f220f7c750417d8cb63a0431a802509361274120817d0932008c01087eb094e1b7484886470df21bcc2d88d432192044487a8327075e228403580f713a943268dc9110a18f196432e801ca14f158c3b2500d8c92193400e4f858eea2bb2740c65b0c8e009424d8635093a09040be84a70dba440c7c2910f201a1bd4740500da21e127425386dd0f220ca4583900d1609404654b85f9152540365768d811722259c68c8fc1a2ae2b827c2c4b500493a066ed90c89b532bb46c0ca871eae29ba4c1c3eb05ce11f21eed015130601c20bec025093605f42ee427d9d423e120bec025093600841ee817d0bc62fdc895417d8cb6009424d85e307ba12741208bf70fd60084740817d00d63a8424e849904fa1bec91f8d8084fb1b746d4880d04f936a631a8649003a0c3423d838b0756429a6c0c80d09020da481a86da97db29f41028a6487bb009425980250936178c0ad83dd20221f521eec65b004a126c2f1815b17ee0f742598659003a1fac03882950dee2fb41948f5f07d52fb6011821722ee2f862058983852a48aa1eec0250936127412085e302b62fdc31a87eb094e1b7425984b5130601c41fa8be106520f741f54be1958644846ed910f22062f844b9926e97c322bc62786ad1b512eee2fc8d6a87c344ec54343dd852a45da184c2472225093632391a084832fdc4cb920300390096012808707960c243f584a70dba09041ee83f517762e642ee85df22c649ac5d1892b07c2430420b82cd012a234c88786f90b4209346c081f10262433486390bd2206448a5ddc025010e2ebc32d808707ba09047a885e307be0fd493390c10c6a260e8819100922f25c46119123160909366b3824c87bb090404387eb07ba458c935833520190f767a88bf722be0cd49394241804a021c3f5891707ba2e642ee85df204249945d1816107c20b3412087f70e121e42120c505010e260c35282412451260e282808d22da260c38943dd922e021c3f5917f07ba106420b80710a4e2e765e68daa87bb245c32d87eb010e45fc1ee8bcd22e6260e34e925c87bb1fac043917f004a156c6e386f307ba1e4248bc0870fd62dd43ea90fd0cb6245a4a4c3e90e2d245e3f5808716ea009448b8bcd0bc6497434e8be10e2d245e2ed83ed0de60cdc92e490d866e36aa012cbbb24be021c18487eb094e1b745ce917f09aa46144c18dc7179a178c5fb8935122e02344868025011e0f844a48b270e2a253c3b38c610fce1f344824983a2e6149c809917f13063f045f65185a4be13543f5808717762e748bf91851b8e1f545e68beca30b497c26a87eb010e2eec5ce917f132e46145e68e290e221f9c3eb8beca30b2eec92f84d50fd6021c5ce917f0bb61f541f6833717d945fe60585db0bc1371e3c785db1b8d2dd619a8b74a2cb058c6d54983a2e6176c2f089970c6a0f741f9829d054601c40c5894522ca45824a2c935122e2434012891b128a252439f917e87bb0cdc1ee808d130545ce2f183e10e2d178619a85e0a2cb06dc0654fc18cc20cdc0b1803522c12e765dd925f010e0c243f584a7173217742ef902124ca14140b0829d09aa45941f583351f8224d4046890d004a25245ce5165853a05845cc8ba3059a46ac8c286a524b92e764828b9d164d2eee04387eb24be45948b98bbb1ea22fdc85f8635066a440c582927122460fd4939c3eb053e4642938c95f17ea49be583926da2b21f7a5ddc33524d60a641f584170592448437d820d09be376c25386dd0f2207c45dd526b8bba177c293815b00e145968b28086a4cf3d448af4949808601141c58391070e252292fc0870fd6497c4888d8f24ce0cd4152801b24d305841f95267a4be1a7404392611b554996043902124c7105c3ea5261866e1e4292fc087213e058c88b8918a227157c2b186da84831a8488982410035494614c81f6a34b0cd46db4d65a2b235928c9d19314e92eee140838b177536de046808f0116454a48fd2511589178615283f28613021c3f583290bc20c24299859d1ffe3d7c48f88e6913b0ca420490d686131fac04385e10b4203ac079832909723d7c038830907d517865ad80870fd6234c5e6889d094e1b7425d84dd09aa01b46db86f30bc22fb4605925f07ea376c8878aed0d5a2e444b391a51609497e19483eb03d2493a8d2d1230f86455c40745e1979a22741948f470bc24974605862d234a26ec14f84749b6f) (ReplayFast.packedGroup 6 0x253c6118e4907ea1e9c3dd85e70dba25546ca8f8b0c6a27bc51586690b8645643a3921d121e47e42ef819309fe2dac0538ac106ce16ec5294367861a073c026814308f6110489341d3a2421bec36e81d31c761e5c323836714b616ec1ce8ac91f3e2a321b3c64707162c2c39f86910dba0d9a71dcb0b12aa2dbc4ae84bd1c753e7e87880a686cf073c02681bf0286050455180bf021e0e445468f9f12e625d44578d2f1b2a35244ae8c85097a086c1b34f9f967e16ac55b84c50982011c97f8f07046708cc843490592aa2dbc942895c86cf0edc0e7804d0286139407685670af21df403882fd25d9074e34891210df61b743ba87a703a624141b387971f3e4b8c3ef4f9f8c8e3e7a4a9c953050124163ba86dd0c6a0d9c3cb890521e312e47b24f9f8c1245642ee84ff120b029c544839d07223e7a053c6092606029c7b292ff247d0d9e34892e483a71e9c3ba869122421bec36e92fd03a6457c3cb85bb0716191c52b81cf009a06fc0a18141153e03f4087810b07222a2498190f106ce1f7c48e89731a922412878c6472606042c08780fd037e1cf48ac8dd7244e47ac878820f1a66469c4b98d88a2bf1e9c348894f129a31845fa8d490fbe49b43f1873d0856457c8b683ab19de36228afc73d0c8e45b46778d890b561d845d8804699df3aa4965925c83a74bf43d387750d22448437d86dd0c6a457c3cb85bb0716295c0e7804d037e32c40a18a9f01fa043c085839115124c0c0e98367123a35246778973120b34cc6978dc50d7a2c041b284bd1bae45b43c684e523d643c42c58577041e3a644824cef953e18d44fb8a330cd2170c628927f0856069421b840908f6243c187830d0a7644048b189ba86cf2fd45dc8c5106ce37120e9c77525fa1b742dd8a570f2e0e2c02681cf028606fc54f8391151218d49818cb10216043c07e89f7136a28cc3d386910b861cf48ac87490e96375c93b819f244e47ac87881d3041e22a48d38c23116a4a5455983fd181a0c741ff8cef11d9489e86f916ca2bf18d497e877513ee28cc3d386910cd2448437d86dd0b86253c4aa894d18c222d45b78bf5169a2c046a4851525161d243ee92271512243c0cf81a318a62acc6758a9f1ace0cbc21f915f1bad33ae1c88ceaa51725345fa928aa44f1dd439e87490fba18d44fb8a330cd2170c981916d121e064c0d1930d21e2295c1cb929f153d43c61db81cf009a2cd46588143153e042c8f58dd7041e469c55990f11f3630d410d9226a34f354428291a6a61b068c986930f8b76295a986c3b7039e013459a8cb102862a7c08591eb1f660dd46eb820f1566086c985c2a503ed4c1e98392a0a61316dc55f5307a5fa447c3ba90b8a5374a6c341530594a606fc54d4187830a061c1ad523d8d0e1a0c26c923ca607390c784530182b603da97fc213041e44048b18b9924b94bf6562877515914bee7f88024a1073cb48418810a5f312ac2c788ed064a0c8c40852f7843642aa928c33524a14bd619a83f0a57f056c2f1855b257e0fb2979c2f107d94bc614a83ea9e7b31846338f3d11d94bbe00f80f6a5db0edc1098280a5d7346c93052e987564b9e5d8876124492ec61988bb0a5c725cc45792e2a27324c489c52e5929e3184971cd491ec94b86197843f25bf405494b52a587fa4a92755c0e51d554b762fe87271a314b6e6e282e10fc14b6614e8dc325aa24d296bc41104260ca41ac43fd8e520ff472452d5841a0a6c16952d38786073c24252d18d46141c4e452cf89fe302a966c4ff031a01c28e7ce55239d3e8619b915f1f4200627dac3291f6a01c22cccc670b320d2a965c163066e457c61a83f30cba0a8c00c4ea98d4a0cd47544199833219d2964cc0b16ea4b1e27f9014a58b0cdc8af52c39cf6252a960c32707460e0295fc44108863ea295ecfff204145b6351850722d94aee012859ea5733ffc07985a0a56f16f452952b5887e0cbc94b52b3930e29ea958ce751b554abe9558aaaa55b16f450352ab8b7a2922954c53f0d794a9e6cb87d4a5470c9c78592a31e214a964c48eeaa54719648324f5f9ebe0ca494bc3ed07d6056c94b52a1a5422b0247dc7af11f54a862db8ade85c70b8c62882d905c2097a945d28b18a14a7e2d591db87460c9c26284c120ca1d848ed49cd8d46273294eca1b0b6e288a94dc4d90b55088e111874b1b894a6629186aca52f0a7403852959846318439390010a3e3462949c03f007a1b02945c691129a2fd44aa8b6f0a2a1f740d28dc50d7a00f4945529196fe4082947c4ff0a714a362dd8a509f2b100c7ca528b8a92243a6a4c6dd094e3524012408585820212944c4ad0e4e1ab2943c549092612fa942c4bd1ad94a0e2608046a50341941c1527f95662cfc54f527d94de2a746928af6a4f7180c3008ce28b5b191c2d652798212010a93bc5b7121d49d6181877ca4e729f41c88a92a483022c04683a3248145ce0799172a4e30fec18b83d2a4df0e6c1cf8a44a4d718247be526794c60e545485265a02a41e292fca8d07222a8a915d1590fc148a620582c507d541e61979078a3733ffc2ef5161a2c22e626c3cd87168546561f285010bc9461619a83f305f645fe0b0801a9b870cdc6e151778a0e129438885611c510e861d087e0a2e73ffc2d2516d898212928b1c5df0bba056c27d8070a2bf058c5cc8cf507da17947ff9101031e)) (q (ReplayFast.packedGroup 6 0xd969878ac4814f4484053836515d21ccc87d4b6b866e058c6e183ed05e20a742218fff22c121668b6891b02c64b2c61a8443088241b2399c0a70dba0d9437d88590e66456c78881110cb21974498906c8e67029c36e912115ea2c345898aff0d220d9457486fb10b22a3c2db8acb0e3a270451f894f12aa25346308c2316de2d343998c431a9204ac0fc8207157225143c29103146a2daa622c9c925792dae4ec916d123528d635282a5066a07dc10d82350d7e2a9489f873d06de10ac70e49d982c60cdc755494598461ef419f8ed290b32ba489085b71596162e87c90fa87ef3fc47ff4365814e448436e83f70f2e0d945478367a2b60e7442c4365a242029c37d836514ba16ec56586471f3d0d9689080a707ee1b743cb8b130df649ac56590ff06ce4c0c49483651cee4bfc3b4436587162cd45528b0d15ea2c4c38e8aff0d22280c4e086dd128a259445787331886162c255878d03b20d9419086bf190e204c51a4945839e1eec4ec85e704261a142bc909c90b306fc52e43f7814e2bd457f8691129e31846a48b13161a310c36e8733129a2d3461186690e3a270451f91210df6170c3238367151e04ac1038ab907ee1e14881916d128a29742dd8acb0c1221646034945951e0f0c0e7804d037e050c0a08aa5227e033407e91eb06e2076c85282a5085638c21fbcc230f7a1eec201833f0a3e3c7448343678c8e029c5898af515fe2c346308c4303f21a4436e87330e3a280c4e08a3f0df60cec7cf83b715964a241b388491ced0d9e61187bd0f760ae430189b325f2338a053c0a706ce2b7489086fb0dba251454183f70f2e386c8dd804d1f150fde57987a715de2bac39f89eb144e26a412886dd129e25544a68c231b2a2fd40908e550fbe263c62886350c7e10ac5b58f8f15320eac1fb922715d92dae0418ea7113249d24a2c0a706ce2b7489085b71c3643e455f49059efa03c458f92fb1ffd0d9e05391210df60d9c67790990df64484053880d06ce33bc36e890516d62a344a2879707222a8c78881110cb219744988da0928b1bec89080a7101a0d9c67786dd120a2dac57e873f0d2201344a78955129a31846ca8b6f17ea35244ae87df0fca12f486c9107085613948b692cb0ace3a444a287770e36302a5b5c3c30eea1c7456f8a85188a1e5c1c88a9b1fb6044432c865d12622daa622c7a7129e25346228c2317ea196432e8e490fc62dac1fa842b23f5241631a8f111b122bf45468aa3072224143cb4d898eea1e9c56f8a85153618f431f83910f2e2cc44a7894d0bfa17fc6118bf5116e3e3c6554cef95c62a248138fcb15f22c2c36e804d1b1233bc3cb8391153e3e2e78881111a5606b432c85b112620064260801b008d33be57c86911f962c2c4fb89b51466253c4a68c6118464a545fa8d49116e39543ef926d0fc63264775873d22da10ac6778ab29b1327dc4da8a330c6a18f431f8f11153e0e443cb894f12aa2534611929516de2fd445b91ce86cf3e2c6c4836721f242621b3cd8906ce4a8287ccb1f03a612d47844d899f962b8c8138af90d2236244b988af21f136263ef85b7158a22740e983271b1143e66a485b7163e2b127c5cf8b210e426684c90f1a56e2b7a84cc77521b9421e57190278b7a295a7c5c6352606074c9834e3b8eea2b8a1b3c775223d074e58f8f7d2132435a053d1210df6029c57987a715d62bbc39f86dd03a61f7c6d789731a66313c1b38a8323760e7481343678c8e1b747cf90f904db4a3455f41d38c8e2bcc3d38aeb15de1cfc4f58a27135219a412886dd0b86074c541826d14a20e743cb894f12aa25346118c671b2a2dbc5fa812118a210ac0d28e3b15320c547c780d7121e0d9c7c58abf0e361824603802510b138ee2d584c107560fde3b08bb124b90d9e39f8c51034a0e7418a8b491f1e34ec487820b1f1621d4391883a84db2a0c3d389eb144e19a42e183c3039e01340df814302822a648dd80cd021e0c543cb81db129a0fd45fa8b4d18a23e3c2cb842b121e11ec29d830d1e0d074e32386dd1f3e2afc0e989731a66313c136928c83a70edc3238aeb15de1cfc5798c510856074c1b386c90b561d8426284c1176249021b3c3b70c8e102497f8d79258a4c041b041d398a2069421583b713d6289c33485c3039e01340df814115321b240878f8f081235e448783670a763c1a053d1210df6074c57c8afd0e3a029c36e864707ee2a1462290870f2d311657e87a715f2253c4a68c2317ea1eec09587df188a1f8c2f38aaf0e7a23242158cee87ef191c57e87a715f21b741db8f9f158216ec52981cf07ee35ac3ef85e712ea1a146ca85670eed029e57e8af90e3a1b740538797071638ec5429087873a0e449824e3b8c6a2bf43d38af90dba3e7c56085bb14a6073c02681bf02822a6c08783f71c7625c44ba8c231b2a1eec3bb85e70ace1a1271dc9ef145619a42e18f8f18a22cfc21581a5155e243c204853b16820d9c5b543f7809a073c0a0810f0e7a456498181cf009a050c0a080e301da489c8f5820f0d4a469c7938c350bbe2dac90b9100814f2bf43d38af90e3a26b44f78a2b0cd21b742e1894f12aa25346118d9517ea2d343dd8e491f16179c1fa83f722b21d1c3ee80a7121e2a148fc81a3025633ac27f8aaf256a2a6a1fbc17b0f4e1de43bb8c51056a3d3c28d83f6814f0edc57e8af90e3a) (ReplayFast.packedGroup 6 0x425a6f5c5370bb936ee22c92c50115362629485e49a57006c8404cdb8f5649c2663ccdb12c931162828c4499730c741fd8f889923175c8644c299f822c1260ed16f003a33fa5b5c8b900c12d3e22d87f0917346ac32d8f150b5d1f1e32d8dea8e67115c754808c8ad703042d142418d46141c120437b80d645ca0b5c65b0fdd029e085804280c30184583806102d62ba458880a706f62d1c30c85b7159648bc87d448996de36543a18dc505ae1de21bdc0a7004a1224030816b21a509b614e8b4f16ba246a0e5c0d5117105ae0308af515fe1a4458880a70dba18346638809189a2974547839d0f2e253c6308d491eca040e2dd8aca80c3018457680610df6029c57881031c36018437d80a715e2040c56e8aeb15de1cfc36e804d02d6072c1368b4703920dec4b98c4f0f2e34848dd437b968e0724397872d06f61f7c3f287af08562ab40ad8e651eb50dee31a8d2b25221b22136c6fb014e0184578810315ba072c01285b70b3e2afa0e5c613261105ae05387330df5040e5768aeb15de1cfc36e81031506331c528839d0f2e25544a68d9517ea20240b5871b168e15ac02f8779039a1b2417e8dba82d7202430680251b1241da081c7c700d6072c95c826c80c30184581806115f62c240818a591c62029c0b58ae506f61c6c5a3872f0c32017c2dc8ac716d62ad43d7873f0b3e168426f8fbf1dde30a42ef4b6b8c3240840ad8b6b257e178c19a8eaa8ad72d1c30c853f97061f421bdc0a7004a0dec244c6130b4a42fc87284ff23bd0dee081806114b205ac8e38ae482d72344053406180c238c408190f114a616ec5608cd31f7e191c6034061814e38c408180611f6a05ac2448f610b420dec2cf4489814e040c0308fb51012191c94d437b9f7e427a0b5c6dd014e38c408180611f6a1c6c5a3816b183a32e47e684890f2e0e2c8f38f610b3e12d426a90df23a216c41bd91e089131cfc4a789550a7e31846ca8b6f19222edc80089390eee048c4ae82070ad6017424488db097d3f3665c8103210d32e60538061168e191c65c453f8e7e253c4aa8c611b2a2dbc6488bb7200224e43bb895d040e146429f4c1d91a23c7229fc53f18393ed63098b7f0c1a1cbc7e64061820600940308fdb0b3e46a27b0cf611f6a292a7edc0610206029c309860d1f9b2b0c2dd8fb58b6e293a7cfc5bb15853d862de8cd78b762af2030c0a7020601845298cd7004a167c2dd8ac099af1834878406180c2009408180a722da439427f928f1af6178c26c878f0b6247842e2427b8bbe16bc0628ea081f73a442bd85570e210186053861718061bec5bf830f25aa00948b686131c62040c30c80fb0c1a018432c85d70baa19742bd8e290f1e36ac06580190b5248b413d84e480c3029c30b8c030df62dfc18792d5004a45b430686190c26040c71886dd1296421c5a78cd700c2136c13d85b322ea48b408a85051e0d335e3cb8f1d073a479c5258cd7149d3c767b08a80969f0a746e1466f8c2e404c3e741038cde040c581494396fe1f14187847c88470bbc0f6824e82071bec0538cc707860134081866f15f61bec0538cc7078601347188025084645b4584873f07860134309861716fe300c18792d525b224d455a810b027e05044a081c3186a00642bd893109ca2a8425e8b3f1a622572337c6fb014e19bc57b8cc7078601344a181038e5a2d1c30c81029287331c56f83c3009a250c211c7d5081e300c21184ff0bc6477c793813e9287184c867466f8df6029c78e866f1f3e1a4466383c3009a2b844a185b71586167c25c8d490e6a247418782cf17722d3c1404f9f814e19bc0128cc715c2250c2cf919c9287184c8ce466f814e19bc2078c030846017c30b84ff004a14e426c91cc8cdf1bec0538cc70786013433789430e5a2d1c081c1c902860504077817f186a15ec2f185df11a6040a4a1c66f0faa029a337c6fb014e184c30b8b7f0c321cbc18792d5004a3c7437d80a7198e013471886dd22da01843cb866f24e634ac0888f9f1e2119be1e1804d023a16dc4a18a8102160e440a08fe50cde3e7e0e1913880c3253c4aa8c6116de257403084bd1d2215ec2aa85e522ea3e2e0b1808e9e3b1bec0538b0107863c742078c0300be185c27f87cd23be11cc7334ecf8f5e3b3a78eccc715c60f0c0268f1d0faa2d1c0e4814301de390278ec6131c81331e40481cf198d3bbe36e897312ea22bc6978d950eee159c030c6dd0d221cfc6a480609da72d1c3ea4e418b6e2b12718c0a70df6107c7208ed31c621f5470383b71dde21241ac8361065a493419580f7228a167a777c27b1ddd3b4e20f89af009a3b4c3ea8e07009a0edc7be8eef0ed20d649268f091d22234c24f84e49ddf084c10780710a6214d429584e50bc613046a68daa9da70edc20f861716fe084c18792ed21c60d64195824f05ea0bbc23e87c505a5390605386fb0e6638c41db8ed3083e0d641b0832b1c813b4e71883b7041e390465691351e124c0c260865d1ddd390620f87d50e5a2d1c3978e4101ce477c755c5071b5539060ad8e651f6938c61db841f0c262dfc30c821323311cce1db841f009a1ccc3ea8b471b4303b472047338e66107c30b8b7f0f8a084c18792ed245a438c96a824e8f8f18345a380250f8e1f520e5c3bd01da072c73347c78c1a3cfc6cb87c71b1315e49474cef8b7a2952399cfcd1e7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b1e3d7831d1d8d422e1d8908aa41b2e140634dc1889a3702903c10518e54756298857aa24b071434345418a9a15043bd50338e42081c5db4945805a25127a5c8a31e953e86026920e928718344a1427b803e09ea7b8c337224931f630990328fd3116c3f447cb8f962eba5ebc41d17ad104e2098f7082d71d440b5869d1a2a31f43f786651f4146963a887ff0fde192c34e86550fe206e47d0ca3d0db629041788719220a14ac7e345478f5a151a435cefd10d53d8e49c8f629e971eac7a54e1382c63e826becefd1c25250e40389428f3b01043ce43338f5e35f213dc33304f5122636f8488a123027c84851258f1e46924c1c441130543b60d79124a06747543b749bb803a26ea3f4c75d0fd13fde35090ec8f971f2c8194b7d8e0e2df27f6c06f1fed34b63318d2c97af01ac7f645158dc2145234cc32917ad000619d8000844f1a6411342238dc6088a8fdc59d24ad41c62629070982b1eb460a4b35874e2cd21e7c317079d3b9e1228ee6a3df185491751d9874e4a8a399c7590e6541de32b9076a3a30c3c97640878d6a021a8e7c31723dd314e3d58c529a0b1a8468250a18756428284ac65121291cde29b87369ee30c9c7b8513590061db277ac2451de9441e1d191349f8b02547e2506f8fb2441a3f6c7ed20dd3ae624d8eb89e870b447a14d75878635d2113c743044e1afa8b0c0af10813e5e295873480c7078c610916107160ebc1dd83c5239e44242d785ab01fa12f47cb915f228e02cc39f8a9114c608943738062a39f078c8bd51cd8b7229528e3c28b050e0c3412751a78b722aaa8aec0e306b51a06340915d09d946663ff879aa2bb13ac24c915ca2f720043cd5175957e29f45628be314c938ee5738add15be38ec574517387760f1487a5163a5fa2afa8b0c1e30f41450e060817f01ed44e60f1879a9d7b353401088b90bc92c5630b8b7f1b2e0b3c3e7427b822e25fa0f1c27b03c616bc3e385ab093e15647408807162a3af24a1cb7f0c32185c1d98e8118060c3c4a1848508920742884c0b3155d32de7408807077632dc20f8c4d16fe22c41bdc2cf1fe20dec1ac50df844a3f621bdc0c301ed078e8a181e306f62a140f18aff03c62abc13d86f9018d0dee0f18af72212437a0f1c27b227244240f1837b04f643d4405923ca2bf48e458641e3a212078a869c2f5049d4026585873f16253f6e577873f15e936b6049920c974314dc39d41e384f6078c1c58ba1078e36b265cc71d197136b61bd85e724862a3c9218b1315722bd49298a76974309ec1d781e384f6078c87a837b84f61be48a1837a8f3b011c0478dac86f709ec1dd837a8ee71b2457a437b8f3a09ec86f8731004a168c075859f0c222c7c0278f6506f6443c6ed86dd204a39ac92e90d90af6139425e849f0bca25848048ba105fa2c0404387730d791e7688490d315e61a44585914316261cfc55b827b0dba29d486f85af221e16ac07e84bd1d7624a44978c611b9e1abc0fc879d1fb62a8a3cec3a90f39434e8a190d304f61be486f8aeca28709ec89cc5af0b56200478a5131a3d62752869c27b0df2434a884c6f904f5434e86990df84f616ac26093030b5e39ec8f587eaa1a744245834e1f9c3e1eea7f4cab924b62aca7edc2251f353bbe1d48e7b064e450c3c8897f0d4647aa3cecf110f39380e4b28e489b3f008408d4cffa3b22a9a65ac6131c052e3e1c68a8a8f8f17747f485e484f709ec58180612192018413d87c70eae1d647d48fdb04f62bc45878ab50f8e1cf42f38b090e3a1eac3dd8afb12ca34bc34880610dba3bba3e3c27b0f8e2c0a0e5c0db03951f1e03090c90f8d2dae5c789f0926b11342278fa88f8f018449a8b450f8d24d613d8af116122c3c38e8ab50f561bec57d80610dba179c3dd917b12ca22bc62181f9126a0edc5b58b8f13e24094283924706b12dae3c787ef1b3e1fda49acb0f15e22bec58487ab0e3a179c3dd8965115e310c54581ff062e257c45989670d22018436e84890f1a123449a8b8f19fe1f1a49ac9fb13721a9435187f7126a10ac0558cdb102e223462548b98aba142a13dd0d304f622e42ef85dd0aba16bc793806d0b561304285427ba1a62dac03088b90bbe16bc7c48f2704f6381c3ea48b996d6018465a87c5117132d65b580610ffa32d286cc093004214040b285e4a1a72dac8648060a19f045478350c98ffa2c52852c51f253142765418691150942661099222a12f024c0488762a0ef200c7944dcd818a37342f285290bbd07de38681f6a04f13148d54fe583e61e423e3ce370f8e16ba7e6c50513913ed622587f69ddf1af425e91aa99ff14144f84b6b96d601844018cfe9a1b06ac0da814099ff3ed45828fb50e6200946ed8cff1c6a1bec36e8eef25421cf4747910f1d2634344b28c290f75343669786bd1a1a3d827dace3519fe01847da87591f993f6e91985de9f9b3d84771cee30b5d3f061db820f06c13db61db8f6c9f6b38d47774b8f89fe2e3a777c0610fee11342278e659e0e16ba67fce651c6a01847778763012244c430a86110b5e46ac79384c119fd3bbe0308eef1f13113c71b4eef9cca38d403091310c2a184460e844d1c6d399671a86fb1cca0182755c30f08f539962d790df235645b426d87c71c6e1d647838115035e252c2f291b90d4a1bfc90387908f8f11343e38f069a1b01346864e318f56) (q (ReplayFast.packedGroup 6 0x13ee27d85e29057133c8da427b90560fca032c06300ca1a7413d919100c509ee50c85be80cb384c0318bad00ca396413d8e490e6200942668e2a9c93018c5d68e370bca058c7244e598a0a1d4c7e691010bb92eb670980630de62eb4031912f143242125d6ce1300c61bcc032827b00c6021c5d686d5258a0114283801d0eaa27c25d6c17d24c2022a50cc163175a2e62032c06300ca025450c869f0d421a740478163173217942948e591b87350c31982a9031e370a72cc0651432018c350869f011e058c2f28b990a521a7404a90131b8639645d74d898a0a3622709c3352182018a6c4c7531aa1286650c8d889b1b15742ac8d049b13437c03292610f224654047406580c6019434e92532042058c5d6cd891759019686f80650886442a032d0df00c6110c220915300ca437c6c6816307ce252c464924116b9363603290df0bca177c2948507248218cc882818d1c26252a36ace93147a25b436a406580c643ac86f80631432019259dc2f90ec901969308b3b0f22359c1f285e51f9236dc24f806505f20bd436d4b3b808a1e4459d83e50c3217946c6849f225d011602280470dad2cee2ee85df02c23a4c24f8046899b133459d52538b7e018a912c8071471437e031925321be4b149208e83244a496c488925ca4b7018c86f92c5244a3a0c929924124b6497650c8d431b6e421425285290c663b5c45082a8a4b74b143378d8f003a006c4a550df80c6494c86f919189a216aa86fc61723221a7486f51918c2e3dc45d69190a4a72e648c892258d3e1a844a551918f220cd4724517395060c5454c512f8dae1b4c17b8764a1d71a74810861721bf2eb42df502180c62e642df40658eca01927b8c61720262dfc30c8b47053a494a5d1c79125222e8c39787d49b1b2d1c6c64e938dae35a43694e49a10a16aa71bc55d0ab21b4a715cf710f2136ee886912e810f01bc305902080c7021c323806304f6202c61e885d24b649d26d2cbcd14b5340695a8dc3066a023266ec08d12fb0cdc4be4cb7844a1cfc69b4105820a3922636caad155e2ae45598775156d30a60e6819087431e9c1d043c9862a0f225e6ca5314ae1dd452849bb9e860fc24a1caa5244e2a6a337c17d02c24b142f0808a82fb0244049817c84f720143068d010cde404c2988682810f021c32d8063235616bc25e84c509823c543fc8e9304f63c1c22b87331c6e4b1439e8d6912960cd46368e83221e0fd44a1811b01122bb457b8ebb1252308c5828c290f85250e9388c971422013c3cc84ec904311143f9427b81262e3422c8dbb212d021e4a180630cba196431a88211bb62f346bd89bb1c76443c3989173192a1e8436e8025010e43ac13d8447009e1ae492e84c109ca3a442bd852f00da38aa5e6c9431042201c65b8b8521d120864a180630cba196431a8fc91af638ec8b98c9519ba1e8436e90f51f2639ec73b85f9179a39d43c889d524ba1a3c8f680e3097a208491889730b7234bc5298da514ad20865868af5104233c27c9cafd162629d45518af3201246f486f4bcd8f1e0cb45e6925c9d2b2a145478a8d1f262a0a6e6c3bb0f4133764dd84470ec21ae492e8e750d462f362838bcd248249345ddc06d00d61cea4a1cdcd0cba196431a8bbb232247344a18d7b1c76376c88792eb1376110404386dd0f361e8423783c725320cd474a4087a2062c142fc8d650f762bfc53b8aa512ca021c66e4d659aca34628c2c46f256937368c88bbb128649d42d585af078e043c26284c11b9a3c1c316925d08820a7c19a83eb0f3e1e4423881f1230943364d889f3145e2d9a863c9a913d6289c5b34bbba322473492d92250c6a250c1e58f351b56431c73a86a30a0e45b4151920306521c642538d7b1c761c6c39e90cd177645c292dc5ab0b5e13142608f35129647ac96584411c25489632e86592596110400c5191a39a250c4038fc90f9630f4975844308824a648c8928aa39b0f1464a4d3b871e34ea4a1c43f12861f2c19783af1e1608043b08d6703e2496c73a8e3b239a35ea3e5c8070f9628e24a1c3af187e046421f876104020cbc785928d1c8e2ec451492250a02132c2f285dd02b6250c319852f0a6615944e6862ca4e304441da92711e154ad697983f0a54736ac94fc10b0b614a6e08c8f06a53336ac08d8b809e6b0cd479a528d8766391c8d652758b5616bc93a84c52519476627584e90a5a15ea2c6c58d069143ae08883b50f4243ac26d85b097934a645e450eba3b204441da827b21d54a6651e8c38a51f0c5469b528d8b8a3e0e2f28f830bbd4a2e2d792750b8a046c2f285df01263e0a93bc4e9093a362a8d6c6590cba46b2723c32f08a2391a93ac5ab0b5e127c2e285e4994704446514f5d859a3d72938ca3d0709496e02180450709494e92991b69a6f34dc3f0428f851e1efa92bd0310f95485e28285e2a33745643f251778e66006c8868dba9af7485c5604ba78e762e845d34bcd8a0e35ec8bb920323363a0a48dcbcd1235494e2ec83ee905733d41544201865e0e02025c82b19c6012c10082669a37346c491466f8cde1f32923c4591b751cce399833702c600d26ddc1610bc202443308dbb02fb141c0be47338eb20a8c39986a32487141c38c52419a862e8291fc4bd09c548f63f187df08561cf4754522d890a0bac23f5227a3fa2a8a90bd1631595483e3d587af1625) (ReplayFast.packedGroup 6 0x1c743488cc70f751e765798c8915f9093632d879d049a38d486785ae89e3197c9238018849b093484744e7929e25546118b6f09e21af43488aef155a322c579424d8cb6167c3ce80411482184c308824d117215ec27348b9812614147bb424d8082197c8bb924704991e7602086158eb211343fb44e783c6168c276812f0b5d1046048873302c90a66036806b13e21cec28392128187479c7d38a44811f030c6d540418082182432585dd011e24ac2bb88030d05023e7b280418f3a010432d8411053212e42738615011e402c84b8ebd1eed139e2ee85df217a402c0b18d4d0fde451475084691cd50a6614c8fb5064e402c3c885dd0c2a22e214cc4b911ce400c398802523f612d450c861514523a442ec900b12560a6428587f7200a451427584e704d6091a514c5e51452057c8108e79011528a62f28f7722de36f400f90051eda091a50cc5dd217a402c49587ef1b0e4094234832d06b5239e8fd86130bbe17746188ff491733ed4801875b0d3e1b3c7c18e59071206c48b7484b8a1616aa047c7ef0fee11a4232844d089e39ac60e90d9011e1a9c6f8479d81922c0c20884a70082196c064879d1096179c7458ddb163222e47da8d1b212e402c7bb48b99d1e439c4a78797221e2c148dd8b2f2311212e208865b24a617723cec411008215ae8fd8c408823167c020865b1d16078c2088e910bb2138c285c559093e3e0a208c65b0bca15ac020865b1d163ddc84b8f888533008c28588b90ab23fda0b1d09703621fda098c3c319350106020865b026212d425c82991ffe167467988e702c608444a54299897212d42ee850b0aba3672098c0410b3e3ffc30882990262058c79742998652104414c884a82630104194859f1ffe104422b81310cb638d4840445788ae4bc21eecc010f2d093600e879c808303240208b02826311640b08cf48083496c309910f0e6218447ff86150bce196c0648131096a00940208ddb1632286458283dd1c6a09347c14a19865e11543c887f30d4e07c414c90ea87bb025404883dd14322594046910b0f8501066dd8d9d20161d6c2f2917f008104c60988e8b25d6423a48ccb0102731bac5764131a4b6196c2d181390262196c71a865b0ec63672098c65b24b604e4072845712323ed419782f70261246692d85e70c2a184430980c9163202547ff829508ae02446ed910f0e622c141ee89650f860fd486083eb07de24642ec84c118890f764578c4f0f2e46ec35781f907b904e63088fff1b3a1d6c2bd8a2908b205842f28f83093e39c47ad9015038604e45d9c2bf08f528a66dd8bb3003628a4272525b8cb617742cf92539c6a24aa908cb0b15120fec5594ff5a54e381c39a8dbd254e365c7fa44f189e22bf28fbc4c30949469654486eb1505465625c876ea30b11343ac87f49783491c7d44b999e0e303a278caf9150a2abc9028aea85873d5404a85051732023c38a84f101d62f04161465f8eae14146a8865ea2a7184c3979262a27320fc4df510d8ffa3b52885c3f5218143ae1978df7056132d63fe8cb4a1bf03c41b050c1866a006c14f910d07d5429e5798a8d199e29d282bce590b5d29063a890690d3a3ffc7e69003089e290282acb0b0dd62bca810c69f0d42022a801c44d1f753e2e3fd8cb49e8f47dc5554f2f81d633ca6c3ce370d42361a794d01507d53a2e32d8b3c8083286474584b50082011c8ec4e8b8b3e18443ce857b0986138a741d09f0b3d39663e3850b1f0601b47934e0584761b62695c0eb0b7d33ce19488e708220b041f84c458f1e1292619c8af1885197e32f87570a0a31142f286a31f1528a600c801d00810fde3768d0e878346e47ff8cf28673008401183391ce90cde7be80f107820fdc1e08b1f004a1e82009c0130edd0326400866101922ef4619801d003228a400d8337008e2fea619c65f18f50cde40080c9177a198489640c99002032432f8dd522710326064866110023a0c00c40c98cc22004064865f1baa30ca064c0c90cc220047418d2a8193032433088010d4a1a8c6e08e588193198440087910192007c19a83370036197c619c7ef0aba3dda19bc8010cc2032419b8791066a3814195801f0d6e11343f882ed1e5e3a2c07a43379b82006c32f8dec819320043308f290f22032461983371c0a030c797c79b0b461cc40124c339b82006432f8c329e531984794865f011e14046ea8f769e5319844008f291b8200746d54f298cc220048408e83889a484272cc047235d198640086611e5139263aa8f2e9c5738dc24f8e9299071bd46414dc38eaa1c6266ecab31d662a7a5ccc5e50bba060c86c44cd80ca13343308dd4899b019432d84cc89ef0f044e844cd80c6445c0318cdd09ee16fc66e84f700c601946dd84cd003a415c52044cd80ca018c3ad808f099a355c74144f780c601946dd801f02c62e6400c85e50eb6141427b8d571b8536ee22b8fba99bb019403191a50ffe192c7a38c7b08ae36ea032c06300ca38ac34f86a10d3a33740b081b91c9104d626492770b621e8409a804e99bb018c37980631c561a74350869f0f1e019432c8cdd008e41540b1879b230a1e8266eccdd147a2cec36c4cdd99ba400c36c808d05de25f266ed0a705e63372724c09101160cdc13d4e2b80ca19747154d6f8f4e35bc3ef4e2b80c601943798e1310563a4a709c55f0ac61b4a5d6c6f300c5))) (q (q (ReplayFast.packedGroup 6 0x1594316830d05ea0a048e8820f00e2010c25984fd09822864252462d9e0e117c262840906520fc414e82a500e2010c25988568acb11347838551898a28a226ec9f5020e1be404590f9021e042c1e1804d0e6215440218b1b041e137426a88d304663c1c5148d7b224218b42b2864f1481154659781110116041c37c8061009a008c2608a190aa21394259902500e2084c8e891c1049d2cbe1e180ed16430724733455189ba129429285510a192866260810f0116041c37c8061009a1e3c24e8e4309ca15547838a3d089a47443338579225527d608386f921f2043c08583c3009a27d458d84c109ca28642bc8525094a1a8c8d04a198786286473381c912f928661e180ed025a286258dcf090086083c1198f07098a13942b9902506b127d608781110216022c1e1804d13ea04b40e48b1b1e0e25f42598043041e08ca58dc0951636008c259824f23a201c258dcf091ff927d687c810709aa1be4045810f0786013473380ed143212cc8f5820f04663c1c5148d7b224227d4520c5b71c7527d632789f49453198c2d54061803201824fac57909ca2d6c3424993841e0cac20f90ba820f043c083899313ea131478349f593260c346ba820f021613042d4894a820f022c1e1804d01e203b4096852d23d6041c26084e88a5b008c1078ca7003613146c54107a3d612cc8128071061e27d2045c3c3009a1bdc4fe808b1e0e131c4c984eb01e2155c93b8c7881171bdc1e1804d19a2041c0da81c30116399c26180ed09d613a42968a19a04a3aac03849fd84760c3414449f593ea0a2423d837f049d27d604a8091061a0a2451e847a93270f0c0268e6709d613a40e4852d12fb4094827807091ff155c2b1868a91cf15f456d484b883e201c3e7483d8c42365a0eac1d505ae0acc117883d0605192e78a85aa879f00645544371956a0f3c5454299825e16ca126c2990b6e2c6a0cbc197032a0dc209ccb03160a191c09c91a116022bb412691591632376c00c862d0c6a2a7457b8c3b14de197432c912d061a192c19d83b71095192e3098019150e0e448558daf043644a422090bf05f60b148ca8734827346845808139153a18d4126864b07160e44425c6130ede310463e909f217e14d43af82cf10922a1a325c797129a2fd466a8ae119de27642df876f096a46d2126c019160d03d687f8019849a006432580f51bda212a455c2cb05a21202425c0f50032192c72b82c31cca06d4632465b88aa1fca126c65b0032192c1268e8b02c6409c73247438e4623fa32dc0190c9603d4161d1871cad093600c864b058503d640180198032196c07a8063049a1d446e94661a2ea2a9a126c0f50cc2093232fd18d249d093607a880101ea0064031824d0cb631ec89640f58cb6212c3a180f51156197c2d548b9871e0a3a455c01913261d5c2828c35168a22e40ac8d430c6637ac153465f849a197c7d484c9097a197c5728019158e212c58785f901ea2ad43d58f890e7a2c2457d8af11632239a425d0c90e851c2e82d89c281eb197c126865b01ea1d0c3858bc08e87197c58140f58cbe093432d80f516051cce0b08f828e171d5c6ce46d58ac216aa32fd0270cb6093473280191cfe3d821e8c36307a11856451927b1e950f063a183c08a1707b412344f1844a099207ac4f11f5205f422c850b01e913c63ab84f10fdd142e0b085e10a16022c385897c8a173dc45d144f18a0a2d0c94887c5053a1c52273c31d1561135e54f839115110f5e0a883d688231a844ea43c184563712142c27d16120a14577427d9cda3fbc539424d8cb6006413e8063099a3eec3ae82f11aae093434e91050e324904295873b0b5e177c0358f26849b09f432d801900c602443ae84cd1f760bd4126809520ad09f632d827d089a1fdc3ac8b028587212c2f2420984120dba13ec65b0c2a09f404a865b235616bc2608e5884fb09f42db873315c10a6656f86e515c509f600c873315850936010869f0db6127c7bb423f8dee38120afcf6b0f2d045628585e481eb11643fb40c985de0faa046c45b047e0cc41c44041941e164c50540198032192c60380410182334a020c0410032192c6038f8b0c122d14464808d173200643258609180e069c4018686811b02443ac8411011a1a9414c40198082093425c80c90cb603d419680eb221a0f0408a827d0032057c8f94019803222ac3ab82c31ffd09f6020865b0c29045608a873a81eb093406484b5008203d473d808a81eb0934064865b04fa010425a80f51e0e006c4fe427d808212d425c8cb501ea02443998759011a47a4195873b05a20b3c13e835f0b3a177a08ac2d1059e353a064c65b0192010471a85af022a185400c43c18e6613c2142c6ef14e107be53a871d14e10326020865b01ea03220b2caf31f6229d207ac65f11710326064824d0cb61b5458c84b9096a129c02081650782491c04581e30d4a3f9c4fa806b143228a407a85ab1f121e442d084bd09ae1cf40f785e7050a139c86d4a298782196c73f4a1996122bc4587871d14310a16106830f050927d690c91b88783196c12684b50082252c30a801a82cb196c30985df2466196c30985df049a12e4020816500d647bc1e0416580e2454c0b246d5896a010452090690d3a1d445a291150daa13544fa4a1996122a2c55a8af1161e2bec9008cec849b0934590824d0cb601048b692c291cf) (ReplayFast.packedGroup 6 0x120417a87d708560be47ea87e30db61c545868af50d1e443c683426b8b5616c431a83f50f2244c434e84611682107c8948cd522462c4a0e0c4c90b5616c40db8021017e031408b832d0c6a384c6c5868f0d3a013c5ee81f904f209ac1ad90410ac640f400d8b3b05e60fcc89483f5195a443c48b81c097bb008426485b11b16013c05f832d17b92fee00f84c90b622fec0278e931fde14d471c4fef817e0cb48a74e93859e0852709ce131d252fee0228731168713242d885ab036e1a7482f8ce693eb2d0c4fa4bdf8d3a1d445ef8bfa9fdb49fc5864ddd9bba2b3a7f0c63918e53f0631c8abc9f7b2bd456e8639159d397e77e89a89c6f37243de4e2b988a0d626a5c44307d5307e3a986f58eaa006a34cc44300350116021804484ef09dc242418580e218ac18792d281ef1e3c34f86a1011632b2022c045030a08f48289059220e418c3b28117208e03dc36d87531c0d061637a8699030a107c02283b7189a14dc826836106b63f044be878f210a062436b826909091bd60c2841f076e0cb4656835901ce0b3c038853718991a6620f83b70d3227d41ac820f0de927d619586f5a10a16c234cc41f076e046c0da81a908f609dc5a18358830b1bdc0c2426f953e0e5c52b41858ffa107c1db81851cd609bc3c78327065a27d4842912f0126384c6a5426f883e0edc73588090ffa1bd4022871b195a0d643c8914303f21a3c34f869923d641ec2d78635038225cc45791c91c362d2c84341c195da33545868b1114ba2a941cb8d06830b1a743c88b470f8a07040c280e70d3a3924404841f076e0cac1948dab210a307c36b80931b6e11ec13791d89bbb1bac56a4db7837237720e0c69d1c922d1c20f83b706c20d6c7e08329065a36ac8428c1f0dae07041348fbc983f1a7400d8e2b1cbd27d63c7832b065a36da37ac6f5100e307a022c0450a1a279629a8fe08ecb419482c450d876e3a9481289f4808b1bdc4f2832d06561e3c02283b7096a3f8439a82cf0e6a0c3c141823b098647dc3698e370eca00642864fe18a6e167a4f2c9e5065603ac34e8045096a130c8fb86ff0da53f4e29591f693cb3f4c4f283b71fe21cea7e9c3b71fe2017c6fd8cad1f820cb46d584b50b493ef60c88fa9836211ea0aac1550bc524b64968be69f4f1c6c38e8baf16253e2e56585f115b53e2656385f115ad3e0e5ec85b49eef089466c4ba19012300c23f4911986a141432c85dd03061d4c34e891113922d1c5d04f7195e61bb453a4f4b8cc61994264823f00350afe15f83109e5f2be454f91e314e13c568ef90b50bc53c1e1d38f0a9dbf086c69b4ebd83ce091a755c57d1cc1011e26080468fb707fc00587db068e05dc76f4bdf97be1c62750c6650cc6006a74fc03b007a02a44eb4e8f8fbe0b943f14e8b8dea031a22ec45d003539e63e886231ca139b61dd8bfe9cb31f9472c87e29ccb0ea41ad465f900e197a72cc7ad0e7e2b526dac59f0b4214d43af465f882a1f446da865f003237f630980649b6b10543e787d10a6e0ca400f8db51ca201c434c80c11fd936d6035818d1b69197e20a87cf0fa214dc1948dfd058a37ec038865f031a07a46da4e058652105480b8f689c0713243798b3d1bdb3ab48ec4deb900237866e08df30036113c6f04dd38e3a2e1a161c6510585109621287ce9b7b0d2c1a38177057a025a6d8c395044a28724d3cc990e9215243614857982202ca3fdc7fb134e20f43e7421990ae0862157c3d9181a0abc14848579706215a6c3c5791ce535d638d90008037006c7e94d4f8b3e17542524d4da0be490a296c5a30a661682023c04d077a043c085852d008d350e2d481b71d25346e7098fbd1d252d0e193832b16b242145a14d139fc21b5a685c395073e2a9452e8327225533f64058b84984f309c3cb4cf3876e4b5a48dc2411235334e50f8019147d33463d48aa500322a52663c65d0b5532d654d8aa50e7e18e43d687de99372d547014c8b962618e456c4c7d8c722b4a618ce9f162530768088aa2980f25cc6998fb2980317c45614bc19bea01c25d1cfd5162640243ef4b99847233f25a2c7a71a321efc28b816f200d2d0e0db85aa965f201c5c24b1ba02646cc1f64a2995662ab44ae8aae94331eb456949f5a3fe01c24c9c9cd1a164b424a5c71f1a25215e3e8872f1bf11f2611e8bce8c5b0814376871d16a9137645781fb83f64002127c6a915b22b9c2f48ac884331f3c3e684171bf1041e6d880f10f92365c25c85a681c70a24143830f0431022e0718daa8087010c1e1804d027e04c407181c30116093c08385b30982252a127c08b0086327a045c08b008601341e1813f01e232c41278ead0dee1be4331912105ef29046bd424f808604c40e1804d078604fc07181072506010c2d84107841e08cc00d408b8116010c02683c3027e038c0788b2f13264a0a045c04d0786010c09f80e301e22cbc4c98dab083e32c404580710426474485d878f061e438c6ba86f7049e0bdc1778feb1aea1be48d0408b896613942b991d50a5e1f52021d0f902162cbc26e8993008613042d5808b020e1be403090f9165e1374085899300861304316841f021e044402688571e0e199c186880925a5215e04a8555049e13948e884b300e118b620f87fd146216ac3e786510acb14dc31544dd93ea1374087810b0116041c37c8061165e059c08883c3009a)) (q (ReplayFast.packedGroup 6 0x34cc441839304c6047c1b94e81a15a2b026ccc4851b3211fa73ec42b08fd248e4918fe71b552d4e7248b5282b305646d54e05a41e39dc55b4dd78c8e2cf261acc35003531360e7868496a7006c3a98b52962b06346fd861301d60b047024737883e31343e7818d162a0b3c5a385370e721cdc31542e987020ba485a458f8f0e1e0c3dd858f0d592f7e34e89c917bd011620f80450f9d374651885370f9d366617590429a9b03c48834ca581fa02a263ccb0b0f523f2c00c8ad4910303c48c048158bda3fd2084ce17078e31e456a801900c60cdc40a8a9f10ba325c5ff90f5065e359c0848dd71601205663c8ad51c2e018c1e38aef066e2a2457c88151102280618a8691071a1b8c789481598f22b5470b8063066e2a2418a801923de205458687af1f9637f45598b47175d20561e38e1718f22b545778019161a2be408e8a3313ee2054440cc9514e120564b8892911522204112838d0dc6280411189a70b2e205263ccc3d15de201c585880b15c617b465283c7023a385c57c8c79153e361458687ad062a28cc4fb89b50d220224538838d0dc608143638401080635346308c2318ce23b479e82ff0fb643626a6c6e3044a2204454892912e2097c2cb8223134e4242500c225071a1b8c5004ca5878e36145868a89008631e454f8e1715f22ffc76e8aef16162b8c34886391b323fa4194840917ae170c652808522ba35326cccec70afa43e45624d4d881240846a581668497079c1254ca58ed20d7455980f11d8e324e2be8ac498f30f1c70b86b718f22a247728089064e04445068f0b12fe11946524c799c2e325c19d83c717fe044461f90f6920b2414031474d92e21f8a084c01f021225fa03fc07d00fe1d324fcc315040a3dca4ecc6f30f49042e08590468daf0f1c3d085bf17fe27e44ec9117236a42146cc85b1235e353c45080251a9a1cc2363cc93068d16fe2df86c7253d15ae37984c918f21b5c39e8ede826b04d42b5475f9ffe167c2d0909f09721d7a615c78f1ba216fa4fcc10f13f115ae8608c78865b1e3c0d5c32b0659019687491770c2e18345bf856b00c600640328e81100e300c1658c2b03560eec8aa41ab890a11f40d58e7ca1d345dc306856b00c6006403284f7011243a28bbc56b00c60064032880718561f446268c03174a47e4874476f899e39ba2b5c76f0ad6184c912515389be05026fed1530032440c8948dfd244945d600984cca2a7454c8ab516f88b2006a8abce851609454e50c90c90ff228e45d784450a6e3fda50cca19160d453e32887eea28b0f145cf4da59b4a297289cc7570eb2006a897c80117a92c965928acaa25b199c2d5432d864e0cb48428d12a21718846014ec9803604342248ec89f833f0455d510595a215f456050ff959e15f455f50eb94ce15f45324cff99fe2b2a873cddb219223b286ccd53106d032e0658daaa19f18e4570444f889e1202864cab10f622b4a473c8e71595430637984c9167a158c18450bd90021e8a20ac329082a150c1f880c102fe381285dc7f3089e006a773c327141a04446618ee6a05f11342414fef8f52308c47287bf0b9a0fd40a283ee940b14dc7a18fee8ec30e2c75b8a5f073a290c52f90bb02223c2c3b0902f0662415c50250bb889610fc53b80c714c542d632a8cb29a27344c369508f8726089469b5081809e41ea2b2c7d10aca1f3a801c42720053406403841f1d96212c728872f1a01378e6f98e0b1bc6006a698cd311a4941ee6f685aa90e321c42e54f038f9a3c0c3e7465781da0e9c1ad40e781ce36aa32ac6550cad416e8a1835a9cd311fc24282eb062134060c683bb077e39a2486c28d0e29195e32b801a83e7340495a81f31219339610d8225154a0ed4088838519ca415e2608b289a6b34d43dd504d8dbe1d049548776a0631a4434a822ea04f2bd457f8aa514ee35161c68d448953204c2548b649a8b0c5465e8d4516ed408619483f0a02f1c4c2ae871692a31d4c4a850118e261c642958508a0170eac61f50078a66168a089c451022540161e387a09d8332bc9689156964b17a456d41df964a40aa05cc691095612b40178d2f0afa1eb4642873f12ba1e3494987df03be25c447281270b9602e42a28ec0907b3cfc41e8e78a007381c3e74ffd8eb23a827fbd015100e495a7fac6391ad53fbe1f69229030601c27cfc40f244a2ebc40387cb0e5a40c2074c0e91b5534ee18a8d3a9ec318fc89c4f0fa20649b25d1cba315f9061e0c381d09c730a9497a4bfb8e9610cc3f04bdd8bda34d45c349f58d2e3c3a48bc44f089a006a47ec4c3096a138a33ec65311f9187e34f84cf08c316ac32783098b62350c2d541c181e6187c2d040bf818a13242d885ab0c6a06dc323864f0ca202fc00d9047023627d47098fdd0dba1cf43aa8b3b23ba0e2c5818f9f14ba29343d68dae818b3d848e440bf83821bdc02784c90b5616c40db802117f6045c07e80bf15e229645638ad7154229cc2dc839315ca193c00d80c5061209ae20f826a86132c445848b0f0e3a3edc4b28d3316063ecc6c78ab484d720243eb40c596b619dc27240bf83821bdc26485b1022e3a8c36e802117f60314196801f0f2e253c4a68c2317ea09ac05f42798612006a05fc5b1022e3a8c02785ab036e008405f832d003e18d41af81f9010a085403782c7097613942aa857b0cf619f400d85090cee) (ReplayFast.packedGroup 6 0xb0c57086f315ee1be45378aed00322b4c6e98965115e32f450a8a86823f047c12dc6b90c224b8208fc11f0bce184c7ff87c71fce042407c90890b5e157c32e8bc9192e096a3e3cb0b00322c3473a850725a20c9c39e92111ade18d43e385ae823f042408f8e750a0e493478a90ae823f047c00c8b0d192e3bbc91c46b9865e39d46e3420980321d0458b8797129a2fd44a78c2318c231b47028b3111461c7410485e71cbe1ef4095894307ea0ffc74a832710e62bfc3a2882f22b20e8c35c851f1a721aca35cc3a300322bfc4f78a2b19563bac0c981470fc62b7c31a88c9243a177c79e8e3d00361ae491b4873864e310c0fc90e08e83402457e42098f2e25345a6831d1c9e0d8c5fa894f1846318400c85c31662228c38e8e5f0f7a04ac1ff8209145627bc57f89c70e8a165c7b0890e84130c743ba8c430e821a445018a3f214a2d9441b842d10e608227f6cb170f2e25345fa8c6d128638143b98fed0f2e25546ca8939129a2fd45b7894f1846318459f89c116262bfc59888a30e3a1a441e090a50ef21ef46929066945325544a68b6f17ea33c459f8a289b8f359c7f3916b22ca044c2f18e21003644546e34219900a08625d6c5ab0b62194c6cf41ab8d3a1e445d681aa97372e6c95a85df0bc6156c00d4b9b82c22e6a47cc40111f225e25a7c1111ab63c44498864f00350b2622583ad039e465423f82c906220da45a751e1883e36641ac51618eee1dfc15982db16c5037e06f800b22c11bd62f08ea91b12058437a4e658f5a1d143208dae96970c9c73247218e422d2a87ec5ed21f9474652385bd152d468e3288686a33316e47e54c0198022b4a84bc69d23693c4e2fa88368fff0be48d142c38ca238d460791990de61ffc8e88f130586006a789d097036a3c4a8e8c7ff229d47260e3847f0906106c1884ee38fb23a547718a8915061f6474a8a5f0dda283c4e98991151602cc6eb8a7f18fe1e5c86d8f1724dd470679e8f0a9dc73dfc0594da38d3a359a653c69f01f1206e6308c230d5a1eec253881a838b3a8471a8ee2808f1304262804d008e04fc0a0808b038a083c653801a9ab7194c6ad43a7874e368a8d7c0e5027d13ce26084b509e546ae0d6801a86d70dac47651a78756391a729c5f51ca50f2618a8c37079145063278b3c8ab3157c2ac85dca0f7341407c837f0d3e1b6a175c2eb00353db63278653003518ce2868f6d031a18ca7f4c0b3019d042e2d885ab021e042c7094f53894e3a3279ec4470892006a71ec327250132668328f068feb19543fa47498e9206bc00f4749a46e06bc0b3444f838e113a056cc990e9202b270fc391062a165a4ccc3150722100c71e8c2692471a446308c2311da310c19f87bc913704648ed46c7900a349a067c89b0de6033a0aecd270992202c83d9145009d033e8028a49019e2a9c61091a6823f1a7449140cf9e7a2acc44d9145155a3d4c531914123562a446f286ed1fd229247a98a7b07322adc38e912902ba226c4cc8a1713b61eec36389650802100c457889f0d661abc1a5868f019e047c779821b19c6146470f873d19bd46ae44d918d875e27427f4ce1711353d4e1dd89d111353cde73d80ea82bb2acc0ae8ab7100e179c7658ab082bb3fa4531815d154e179c44d89d10b42167c1c583af07762ab47a980cd094e29ec6f291410dda3cdc7ab4fe9a28a226a701c04f1c0505762c48fe90cd217a40ae92349fd3226c55586f318262adc2f88dd715513dfe4058d2691373fa444d8f7f156e4434558415d82ba2aa27f4caaf1fd22adc44d8f3d900e463244dc89b15223cf45248aa70b722174555489b9e7a292403191ab15723ad45578aa7155215f4556869106c6469c76e8a7b1bca21bc44d8d3b19fa450279ed1ab1e7a2aba7bfc80118d244bc5c28f7ea35737ac5584f3d878e2ffc7f48ab690a307fc79e8850a32b073c1d68482a2ef44a446890c9a2ee4322894cab71c0a00646e450e589fe47e2837c6510b5531063d787d9225241bc62088d11555310675a906f0f5e1f6489486130b7a47946208a4909fe03bc5a390e4879f18f431b83cf1571463e5fe8d3f809e349c69f86f3099241ec33d85aaa31b3b5455851898ca6043c62c477b8ade1dea5b3d2950a2a2d9a8c3cdd31565460631a85a9231e1f7a8bfc29303c945de00c9128a2bb0c6c06a834a9e7b1e0c3c3878b1e7912a648486af0d5a07fc2545155896a167a898c69f0d4247aa88bcfdf0b3d25ae095896b19b512c6258859aa1ef200c49050e9836e417a86cc7f90fe1216600c8858a09b1a448264f0f8fb23c3a48dc019123509b600c826ca1131b448f041638366058a819cf092261328e00c8e2897bf1d445ef4bfb8f5e2fea198c33119453fde36f90328caf0c9c32b4fc99fee48921e0c6df0781044e19781129e0f0c9c7834daba1121b420aecfc900c903ae0758daa82af055c6d5411782ba36aa07cc1171b5503860708daa81cb03946d540c1818236aa055c0ab1b55008601080f882cf00840b3401f803e059a08dc01f0235430653385f114c942d659387970dd229c284fc803210b382c85a4b2b809a2caa823cac90f522aea5d1cc8b17453fd653f80c715513f2e0848a56996f299c65b8ad09ee715543434eaf9d5e16aa772c5e71dc93c4e3ff87f30fe21d6432a4ee59b921eea6f8cdf125613b7e31c8ad0823f)))) (q (q (ReplayFast.packedGroup 6 0x2efc16188690e3a2b747768ace981b0aec82e81bc801b00346118af50256301e38e8b0c977f003469049bf95c62fa456a486995c63bb456a400d801a202c9064511980e31ca006c8691a8622d46338c230f560fec1e5812b0f7e148c0069205116e448c5718fcb136a2fa42ff8ad51076207408f889110ce2a7c6068431071e336c5df851118961b2603e8150801b2b7462d8c230f560fec3ec87bf0bfe0f2c5f48d43116a2bac4d48aef1fb604844df800d10c2222464b83fb07962a643648c0d086225cc7dc8cdb1a663e6c114822b0521316e7458c5b001921a66118c931b6621a41bc8adc90d3324c61192050f66247c4344db398462afc9028ac49927324c6c5cf7f00c5324e6118db31efe324c6c58ace9b671ecc12788689b17324c55f8c2307f6128a649cc2307f6324c56084a315a1324e3d583170eea1a444768c9315a9352638e8a269a870154028807500ee014c03990c7184604ac69ac71d146528d65a78a068d57473450541bd8d5606f242cc5f5184d18c64048ed48a4301bc03586308a2f2d9428b852108d6166a35dcb3514b9011e00c8d211622011c57480e30c261aea023c01915fe2c3457a86911a422c4437080610bce4404306860916262b2c38e85bb14ba06fc5528047151e44fc8ad83151662341c5c98955129a39dc86281f9094e2dbc5a68a3510b1011e0268213077a011c8e380231b15348600c81aba39a06aa447c4b5111e168a680ce7501d533966c7801a99c306ac53b839b16212e5e1ca8a76922305845cb43f987f2210247ccb3d178606dc08d458b864e4382071cb1115d21aec0718b110b162ba2071c589161a2bd4670894d169a25545b7894f18ce308c6308b130e3a2c443758ae9147e270454784f301c629dc7ab8ccf07361e0434988f905fe36ca279c4030bfe1f0a071cb130e3a308c547812b15722e1c56d8c61162216f452e804d07862614552913f062a13cc07e80a904362c1c0718aff0d3a244459e86f71a85038e58886eb0d6a310c348806103f228d407144f3809a1c746118a8f02562ae45c38adb18c22c443758a3f178604fc57f806118863fdc3488ced09e607e44a280e5146a4312670cb110dd62ba459185b70b7a2b2c52e90f9151e456c1cd8f1102222ca453b84c5009a348449891aa9863110490184ff25bd122e24584f497271bac5918b310f022e4a390c69506470c8c437453f8a7e1f3204bc2050de20e6c04b8721056a3bcc0254155831e062c0aa850701952f268ee92450705157630481610ab319342ef454580461a942ae4491859a062c03843f7875624c41c191ad1e7a15642da421f8b723692058cedd0161080e3ba871d215a3462058c1ab1b9a1b74379806317922c946bd8e3b049e30c461980b12332018c19d8203144e2b3c5758a6b13d626a487f873f1ade1f7c1fa897312e225d441a88f51a5e308c4728d95019a087c3a185cd0b963a242cd8b4509160522101c0630eea1c748828a6d15a226b451589ef02cb346469a895f1196173438e8d1912be2fd44b288f50fbe1f8c7478745033a2ccc46f81650a2612ac27a416587ee166c0578908816326f453a8af316162b6457e8741174615f4348897312e225d445788f51a5e1e3405c88e51b2a05943ce821f0b3617342e58f59040612442a280b11f0d30ce71d8fbd120a18e4645877515a130c671d81ab0f1e0c9c19583291e124c0c4a180cf098218d463985b11f2625c40db8c230cce383464e910e9793107c4038d0120061592592cfd5099a3812482cad50c722b8a0d5cb25160e06ac80d8b12835706ac5478b25160e2c344828aff14ee2bd41028bc915d21c7462189a317222b6c4b3812b019e096c8654b25920a2f2457a8a7703562a3c5928b13228e2c1c586890503562a3c57a90d51f3e3e9c2159026964b2ba40318adb15fe081458689a39346374a482c6f31792132470b9080835706ac192c4f7231d06ae619890514ee2f245748af51cda0c940278b0d16261c7458383bb0f422bfc34886e3164a06ac73d8c311252318440d8d4910b239da618ce7b0d221b046e284bd0e7a16c47609032964b2c4c38e86910dc62ba456d8fd51862374c1fb8e6112ca129c4738d2f0b3e37d4360862f097a14bc739490594ee2f245748af51cda2c34589871d160e0eec57f86910dc61e1461989051252308c40d87bb00c62c92619caff14ee089478a8aa4934730cc4b2490586262bd43488a770dc61b0425e87911cea16c43529032864b2c347368b130e3a0eec3d08aff0d221b8c4e08a0319ca43e448289a31ec22b2c4738b2519c22ee443783f712ca1b046e284ab115e152c62184bf03f207f446b8b6d10260c9406749a39cee22744d14f618e3a2bfc48e895f19da2e1c2538adb163e018a78aceef160d371e48d91b71ffd268e4d18e768357018c0d58b069a7328044944cb981ca16825e4cbc91dba2a3a610c4a71ec906c60d8801e97932c1c468885d154a2c3457a8f7f15fe29dc5898cb916260cec8b84b17901602ca2aec7130e2e157428440138026018a229c3eb08a6114400d49a3899a3f523e3c0eb06b51ae635c87c70f362004583414f90ce053c2e848738776268a3e3c6b9200a1f1c57086b918411f1e33491591c06316c35cc6b90de6456235cc6b90e7a2c1c86c8d57089a3a8235ccb01221e1bcc5829159160e) (q (ReplayFast.packedGroup 6 0x1ecc09282a308820fcc5028b7d23f2038a092c0df0f6606ac0928171140a4b7c8b584ff0bc6038c806916482e304940d58b11088641b4282817113921c641ed83e7173617940cecfff01e905c6282844301be2bd40d587b30fda1d4c07185e515fe44448b286910699049606f8af503562c443d982a5024a354439e817120da36242b18557161a038c57f8691033a10fc5528c3b14ee011c90e419d81be281489d83ea82e3110c93441258dfe141434c8ea881bf037c19a86a52592302c61884430a0a41b206fc19d159606ac58890a904da095488091b322ca04949638b9a810f1ecc73b90c51faa082c06f808704aa46cc0de8c0b024a09b488040878f6639dc862820b1faa0aec0b8878105ba06ac5888b0d010e2dd421f8441154a41b4282921d1b12354457f80470e7a0d0a16ec1ab16221ecc7ea90c51cee082c0b882dd010f405407a808685bb1ecc0d58b111faa431457a8e7704162c34375871b05761e0416e8379065e0ca48ad894f18c21ab4253916c86f30d34888900d054611041f5434d8a0e2c340d58b1100de4b4491492e10e7a11043f68aa520da17743a9804715fe0d0e61d8a7685bb46cc8b283f1058a2e9a06fcfd50c1e056c20680de84db102c13642bb8c9a110c33742558d46141c12091b72201082e0b88acb035647120dec4ff037a40540388c311222229c13641d7876e21220b8ce77218a1ecc7ea819d0e361e040d58b1102e229dc57a8e9d199e2a3c44e8a5d073e1e5c4a78c610d5a129c7b280e2833b067435186a522ca06f40928fd71ffe405413641bd8d461a948b2878f0e1e13fc80a83f0833b067461881bd09fe141480a8911003506f66058dc6833b46cc19a85071b8d05c657a87b30356038c3d98fd5218a39dc0d58b110c121574603921d20da05c40ce8aff0d3a1bdc724419d8dc21e5c4a78c61184240020b8c1ab16220e2c7238aa5227e0e5c9358a5c82a30c3c038412b80e204a67ef8c54824b302c48d40df8bc6035e5cd85072365034641280bb161a0036068800d01762c22068cc230f560fec06b80d10176319c18b833b13ee00040928ad501be2b8c0958f9502520d0c0df9214825702ec57183cb104a0cec8af8c2302561eac1fd87bf0a46034415d802d1a86319c18b890702f22d3c90a40df817600044fb812515aa0f2c412833b22be308c09587ab07f61efc29185e701a20aec38d80d7023a00b46a188b518ce0c5c1bc8e55103a20ec42a88912246037c12092150da204441fb40d78176003458489f714ae000409285bb184604ac3d583fb0f7e148c06882bb005a350c6338317073a035c2de890682531eac18b8d4301a200b461183fb0f7e04ac2918c0d11da0aec41d88910cd222d463383490b22241c09285c7000e2102092c0d1184604ac15d87ab07f61efc291802d1a8621a478940d181760fec6338d77001a2c241ce8a5707222a7c18b834d18461eac3d987bf0bce03342d0884f123d02ee6a188b518ce308c3d583fb062e04ac3df81210a4602ec2c480d10bea04946bb834d0056207441d8855112204a406f412581a222d461183fb104a1eac09087bf0256148c6a185f5005a20ec44882dd0b8e21d405d85e718ce0c5c47681bd04a200046708ef681a302ec2c48c230f560fec41287bf0256148c0908d4318ce0cec09283d7005a0344128839b01660954334890681a304941eb8c2302561c743d583fb0f7e048445a80d0824b308c006812b0e3a2bc205dcc231a8600340b889b9104a2b1c30a888910c21eac7ca8b1118320fec3df812b116a319c18b800101760d342c880d502a223b409283d482e33064611882502561c743d5812107f61efc45a83d708662b2c00080d1817605c48e782dd03ae034444640bb805a308c095871d0f560fec3df85230242350c45a8317103a20ec606886710ea2244476820b05ba02ec0ce443387ae00b4611812b0e3a1eac1fd87bf0a4604846a188b518ce0c5c7ca861510762184444887505ba05441a4839b0416002c0cec1d72435054661187ab1f2a0fec3df812b116a0c5c2c880d511da05440ce86c887af308c3d583fb104a1efc2f3812b0a461c6c0908d43116a319c18b833b1aee0d341c5839b073a00ac0bc8761103a20ec41b886710aa224406f859101aa23b4364842b024a280c5838adb227e09043688e0f13362bfa092c433086a04941eb46c999b6314c36481249833308c3d583fb001a20943df812b0a4604846a188b518ce0c5c2e184a30bea3e24565899d13be207441d883710aa224400088691aee0d341ce80de90d3308c3d583fb0f7e17d409585231a8622d418b88691831312e56a84a315890b763d583fb062e0f548e782dd1895306660688ec980319444018c00904b003459b8825100619445818c01a30a30025dfc8030ea2453a59bc825177e2cdc600c8031be641dc00d4b37904a319c1fd83170f56308c59b8349019a00646004bbf98ce0fec18b87ab1846209459b8349019a00645df8c018f7e179c2d08c00977f20944018dc0966f200c19d838b07360e743b087bf166e1954226830d0906073c52a8e0b23cd2cde2f38803196630648f34689831e155c34449bf93f626e459b48698b8e354c0eb91ce904b308c3d5801907f61efc708801910d10a3638a828d104a0f4a434cc2307f60f2c095871d137d00360068c230256) (ReplayFast.packedGroup 6 0x16ec5078a1b18ae05c2156c041141613046ad8b290b56281c327839d00363cf48248a0e854f0c3c90f4261a2aa1b42020c261146e01041cf8a07072a284c1cd8099141d026e197900e8083026c039807500a601dc0288055008232ac1308a370dd20944519873f127224fc62790b4852f0c9c20f90e08137026c5194201864e289204dc2011476026c1568a0e8137098451b8a3f0412098451b82511006026c1ca839f14260b24503409b84c228dc039807500a601dc0288055008232ac374809f01362c9c5178955213e221416e420180a60154039807500ee01441a18a3f00e601d4029807700a201540208cab04c228dc374809f0142288c3fe8201141e0e6c59389551b2a22143be82970e7a22fc509420184c2080451b4261857628ec1a68a3f0ff200646698261144601cc03a805300ee014402a8041195628cc373809f013a02841b3873d0d7243646ab863506f2286c2f4867f0e361f3c781806f174a1c541ed82a686f30aec51d834d147e0d9c88686b886cf0d3451f807300ea014c03b805100aa01046558a330dce24e449f8d2f218e1a44692912f14250d361a68a2686a318e4936434d80e601d4029807700a201540208cab057628ec519873f0dce24e449d8bf5127e34bc45782510d223214692821b14260d3450780c7197a285c38d8bae869b197c6b98a1708561ebc3f04261857628ec46882608687234486642bb946601cc03a805300ee014402a804119560aec51f8775144d0aee15d8a15141d0b76132822514250aee51982ad944e01cc03a805300ee014402a804119561b9c04f80a1040a1c746218b710efd0a5e039807500a601dc0288055008232ac04f809b071a13c2136c1e71419010603b807500e60154028805300824332130c05300ee015403a805100e6433204cc201166a288a020c0410132373451b820904ab1a7430f84c9167a465c7094209944608062db85bd143643e45034099813228ec04f807700ea01cc02a80510142014c51990c70e3a1bb43bf80991476283c519805300aa01cc03a807700a2431c10286ed00821a7404f809b127e24f44418d430b26098450b838b071a086c5098e011e7a08020dfce630e91039e1cd84948133289c0208099146e267c80d88d1078e286c51185b9140d026634e8099072a0e6c5098d23141d026651986ed00821a7404f809b0f2e25546ca88851272026413240418082082451b4041837e01041c5869d04a20e7c1ca839b140e284c507841f220e2f5c1938359168e330c04280e702061b2c7f54209837e010434e8209141e09546918a1284ab09441c98a0717ae2d1c425420980820e341cc8a130bee281a0dfc041037e0824511839f0736281c50785b721f2286a0dfca3b0082014c02a807300ea01dc02890c704aa28dc1cf83950736281c5098a0f1a6a2efc51f87a70dba027c05081bf12ce36543bf8a32837f0c9c3de87bb07ea0e9c50d85f1037e287a12ac2ad00830104104c6f3146d01061048955110a0102105c11920bd0826029805500e601d403b8051092a431a0acc4b50b45049634e81248083027c04d86dd04ca086c12880410d3a2e2c7848125899e1b6c2d590e90b61040e34e86db20be0e12073c69d0d9a090c122808b0036140c38840df9e9e0c0a023c1ab16220494023824101be1a940738a5d020616f457485a123d63192081c0e714ba06ac0818b1081cf06ac58880df0d4a039c0928047048232e456580a71c5a42a206fc0df1572056454780d1129e06ac588820914ba0e7410587968413011c092899701be2ae40ac8a8f01a2253c073824103562c4457a820922b61b4479e8ff884172bd4104c6eb1619039e09280470482037c55c87b303562c4453b8b0d01c61bc40e38a8f0416039c13687110e2613fc28282551eaa07a468590e304122bd212ad02504a909b61208f0903561ecc5868b110d4a2bd413680c101d603d42ef426d93aa44f41c5820984123fb2073c20b15fe06ac58880df157229dc58686f1038e2a3c023873d01ce1a3c35287091876477c89e8aa481cf082c06f8125008e06ac3d980e316222ae453b8b0d0de2071c547921d0ece0bb417982411e12328c27f902504da0b4c74c80e684db2bd40fc820b01be06ac3d980e316222ae453b8b0d0de2071c547873d15fe1a4438e8d0718760e7c35d8aa484ab0954836829701cd09569048558841706ac58880df157229dc58686f1038e2a3c34e8159824a011c120924a81cf01c407381591851071e068839b01a5021e07585a0808f021c02341bd864e3dba0b8cf090a19011e57a85e70f6606ac0238b10824b021c0d58b110f662bd409285e7008f05c40718609159603d42dd8a5d1e22375c5528047172d04960d587b301c630bc0d587b301c60494872873a824b037c09281ab0f66038c03582cf083606f40e3820b0d8a40da105c1b3119240da0e3d1df06a21c0c3c841bd8596106c7f89127038e3ea2092c1ab16222bd458686eb0f66038c06f8ab9151e03444a783670f2d037e04381ab16221ecc4e08a3f01be1c6c57a81250f1e0cbc19491b3154a44fc547850702e2179c2ee85e307d21c6458680e30e7a1bac591900d17ca253c4aa82d51b86146c6308c671b2a2bfc7fb8cbd13322d8c3bc417183562c445988b0c824b037c09286a30d4a1c0c38291651376178a092c0df0356))) (q (q (ReplayFast.packedGroup 6 0x107c003807b13f600f401d80f121ae441c18989d706e6373c4fb895916450dde002810b13dd099603d89fb000a27bc2de826486eb00140ef89ee800f01ec4fd89df000e0dd20efc4c90dee0eac3e481df1a06329a003c00513de001c08589ce800f01ec4fd80070de227da1bac5bb1395001e03d89fb000a27bc0038395073e275c132cf171395001e03d89fb0f2e09444ef826513ae0dd44e983771396261c4ed8007018e280a1bbc07b0b7627ea1bac26513ae00e401e8955110a098c0fc894f184601ec00289ef07460a5c4ff837513c63b9c05f4375864e277c5c484a284cb00e401e8955110a099417e894d169a001c50189df00f627ec00289ef00763e6c054837513b6274c21584090b6e02fc4f383b91205001e00289ef000e279c1a6c6511679001e03d800713f50ab600286f713dd042e37b84c9021502861e389d880f700144f7803f8de6385c0ae4005807e00145bc807b0d2227aa03dc03f000a4a4c494892f18c2221c03d82ad139e02845b083991dfe272a156c07b252624bc6e7803f055a0e2c1d98e9e855b00fc002879e80f700fc00289d3077e00fc4e99293125e00144e7807b18e2275a03dc005007e22c44e58dcf110e00f401c803b07260dcc131831d03f22db4067403f93f601ec50189f70dca00fc15689cb0f2e0e5c2de89d7002a279a156c07b140627dc372803f055a273c85a839b072a274c4f489d6807f001401e803b007e25544a68b6f169a1b0436189f30f121cf46f187f113ae10ac1bb42ad93ee1b9401e803f055a25545b78c8713d50ab603d8a03055a275c16ec1110b5e24c475042ad8f2e0e4402189d2829f1024194882113063a8203dc07b13ae27dc16e8391072a0e5c4e989cf0086272a03dc9eb00f6053c1c58b290982131436891c0851b194c892414f807e00f466c407b807a00fc4e5807b139e0e7c0a7407b939600f401f807b13a60e740a7ccd913d501ee03d85bd13ce3ebc832407b874a0c9c1c190491762046400d80f9099616f42d5864f13cd001600289ea80f3046489b40098b7a272a002c00513a60a344fd800913ee202440189ff0eea280a004c9e70b6e16f44ef90f91395001e2db89de800b0a344fd80050dca27da002c34d14060a344fd880313ce00143cb85bd055a0e441cd89cb13ae273c225908d0da10016020834d140600644f187fd13fe1ea440189e70bda27dc03d8009000e01e4002897b129e255461188e5104a2dbc5c390fd1caa4a4c39189c5103a1e1c0a742ad869a280c40189e7051a27ec3cb85bd07220e6c4e589d7055a273a1a6c28d13f60d341ce83910736272c4eb89cf07ab2ca4156837989821b421a6c9f7051a27ec16ec03d007e1b9439f8831164d0a364fb82dd140627ac3ba828c85bb27ac01e803f00321fe416189e313fe279c4fb86df1ba625946978c86851b201c4ff428b9d3e274a104c63113e5054e22688aa8027201400940a193ee27ac36e89cf16c232f41cc871d139640a44ff409f808219043218797129e308c7db84a3057a17c42be88e511e61ea459988df013e01640bb816f0b36122c2e8409f8082218c2be88e511e6145a04ec327047a41641d290511afe44c41ad4099954e2adc2518aa880ef45dc03acdc90f622b62039c2a5053a045c0a984fd00e101567e389f080a7070c7cc813080a311c4144828b046e3fea020c051146e0104355405180a60154039807500ee014486380990dd628ca04cca330412014c02a807300ea01dc02890c70f2e25345a6895516de365404f80a105ba1dfc39e871b0e3a28bc51d834d14560de410480991426027410d8a3f143a285c207873d0d3a1c4c14e88d105190de604e8041141608ec10d8099142608241bc842b1d66111450b4379813a332c3fb434d80a60154039807500ee014486382dd0e7a027410d80990d6a321451f84230e261a948698b94813b01dc03a807300aa014402990cd0082282c04e8a2b0d3a2f3a16ec2090dd62c8c5f78938851b4a746fd87d4813b082404f809d01420a3450b8a330dca2c9c4aa89571b2a244c3be873d0e7e28fc66984450fe21fdc3fe88030c6a28ec51185ed0ce90a361468a3b1466082404f80a10dca2c9c4aa8d951a921dfa146c34d05ba0fd41468c02869b1ff4519834d147d0a365d28a330132284c18e8209013e02843728b27129e255445a8d950efe24e438d873d0e7e28fc6698a2f0f620a3216ec09f01420b7451f87fd0f9e1c6c1bc89551b2a28cc372877e86f308245938a3285bb026450982090f5e10c416e434d8412027c050834c86cf28143e7434d8e7e1b945f88b268687055c03842bb858a36d204cc2bb0da2026482b8a070b76286c198c4b5059337d444742bb8082282c1d582c914460aec0208a0b07060e045d8811904722f6489b42bb80a60154039807500ee0144104842b087e112c50b8a3f0f5e0aec65582dd97f228ca15dcf3d04120104505809f014208f451982bb0f2e25546ca89390efe1cf438d8a2f0d3a24b2164c04114164ab4156c1111ff216c4788855f1e7902660208a0b0132281c2de8a231ab63ebc00d8f3d209108261568a23071601045058209141e0e741c88a07142616dc50d811106622ca402684c1235d0826156820885771bac51342ad8082282c1568a1307220e5c5078043140d0ab60208a0b055a28d40208a0b073a) (ReplayFast.packedGroup 6 0xafa17ecdc90f7d0bb620f8bd71da50bae5eb85648077202401d42bd9faa2b6c5898acb161a2bd42f88b30855b0f4c1ec816f1f710a2e21587dd1e8211ea01ec4411c9a0b9c23d400980122a8c1568039007a2a7c5988a9883a7056486b403d80122a8c01e8a950be243e4549403d807a0064323930303a500f6004803d0bce3df460e403d952e002455182ad00720a2c61383f505da00f2156c7a719a10a2e02182ad14c100f601e8a968077107c02183b9039e0a2a004c41f0076435c54985b700122a5a01dc2eb0086298401c803b02b22a4c3cb894f23862a540ac8a930afa0ca4189880911a20af487342eb883e010c4d78a9705d60bb60ac869a85d7107c1dc8cad06b203b40428a9d1da62d1c5ae8b7f0422022a01ed0d70d3500e687c8039072a00f48fa42ad8de22a7a0e9c009055903762bc860b0d0900f601c839503a600f400480dd167a250a156cdd71285074e01c8395153e00f40048aa301ba2a944ca863521f22a4c3238a951532059602080050be215f43d3871d02c9037601e8009039e010c1dc8019100619447d286870af2409486b81ee807b00e41ca81591526470c0e780430652499c01e87ab00720e5401d8f090f1e0ee454f80dd03a60cb454c871d055a2a94175873d0d9a0bb4199835305fa11ec21591790ffe117c1d081410372179c270868486a72a9454f878f0ef224ec5fa930323022f0a199d025096647dc27e8a9c85db2a7c54c8f4515390bae0218f0909860cac3c786db048e0bbc7f942bd9e12130c021832d039e0cac3c783b9057a1b6c123903b136d0af60e783b911fe0af417c8dd8857b073c02183b91e3e47240dc8d0d09c21a2a156c80320ee453c5de88ff1e3d074e3d99135128503763d980dd204a106c7a1857903a643dc4a140dd839e1ecc02183b904ca200c06e894303a73c243c7873b09663f4a06ec3b90086073c13288030f663c2419583290f1e0b2c23d91792076037424c89430db60cb43ff915281bb1ecc4a184c323ee1b6c37f8730807b00e41ca81591526010c1dc8aa3083e16dc54b81cf055900ee36e86e9065a2a6a01cc043007200ec53481591e4900ee7848329008629841dc81cf02b2299401d83f5204a107420f835314ea04f4793913514ee00f4533860b09f500f61948a630946257c5fa81d318e500ee0ac804314c200ec0e783b9007a0374156c80905171f3c132c485059639a20accf0901e2056206ec04314ce073c1dc811d14ca037453b90f7100607be2908e6881bb0ca4531833b03a629d42be85f101b9074e31a930281bb0374639403d808626bc53a8a7114d6006453b87751bae29b201dc1cf00860ca45318f0907721e4c2b385790aee40945388a6b17ae09f4038803b14ee00f44d781ef06661cf49688a6e807b15e40218bd700e240942bb81cf077200f4242847f1b320c2c165836100361f3c07881b90a42449201ec67b260500ee4019077090a0bac23f40398086074c53285b714d2073c0048a75007629c41458a7704ca010c0e98a650b6e29a40e7803b051629dc004803914d629c453a8775007903760208a750f5229c44c6897312e223d461188e50f7e1eec3a185cd0b960af40b781ef168a20dc763814d10a6235424b80dd096100e60218a6714c2074c53285b714d2073c01d828b14ee002453a86350072010c0e98a650b6e29a40048a75039e00ec538828b14ee299c87590c10c6a194c327801b055a0ee423d82ed05ce29bc00d82ad0f5229841ba871b1f6e35ac4af873f17ea29b4639869d1b26499a1bacc490e2a298c277887118e50ab63d4842b05f20bc43f18971184623943dd85cb14de1c6c2778714851b073c1dc8687051a2484327857900364094916428b9006468a01dc04303a629942db8a690012073c1dc803b14ee00645e588030a4215e48128e688077010c0e98a650b6e29a4538800914ea00ec132cdd7041329b43ba8a6a8077010c53081d314ca16dc534800914ea0ee4533803b00f714841ac8e6b042900f659e8a6c80771e9c2f383f5204a10247a184a30a52298c4af831d0862332445983d30e7a2434537403987ea1024251920714c500260e78043077220248f04007a2621042002c009000e01ec4fd800513ce00ec4e990f913960e7c1cb89cf06ea275a002c007001201ec4fd800513de16f44e590f906ee3c5c75b400980f627ec003800513de09944a68b4d0012279c2de89cb21f23c5c1454009807227ac00489ff0e3a27da01cc26512aa221410489cf0766274c4a78c23001227fc003803913963df444e926b1dc900e610489cf13d609944aa8885007200f403d89fb0dde098c0fc80070766274c00289ef023a013c2648bc3167a361c329902521c6095672d8b5906bd082603d89fb000a27bc37b89f713d61bac10489d3000a27bc12a89f284cb01ec4fd826513ee1bac4f5426580f61e5c4fd420980f627ec00489ff000a08244f7403b80f627ec1cd803b139d08263cb894f129a03445a689db109a3a7a01dc07b13f60e441ce89d7169e272a004c007001208244f34009800e01ec4fd80090076273c1cf839b072a272c4e98d4d13ad00ee156803b06ee272a01dc07b13f600144f78397073a275c4e9841f0139002603d89fb0076274c1328e9f115a22141d989cf06ee00221d9c9eb00f627ec3778b60807701ec4fd89eb0012)) (q (ReplayFast.packedGroup 6 0x1e5c31a864f129e253400d8bf5088203dc23d8adb1626239c7c582bf1fdd027e01e803b077201dc204813710063f5419483cb039e43e401c80431ed60af46bd8797129e25544a68c231b2a2dbc5fa80f7189a159c09681330fc21d0404f8bf904062baa04fc0051ed626d45388ad515f22bbc111809e82673dac14587dd1e5e2bba096c32908120ee43f1842b05ce2ecc1f540f78c6a194c3278f0f0fc6006c1518b5e80ef00f401d90f9001200e4021811d0266409403b80f70f2e25345a6812d026e200c15e8c6d055e38647d941378076073c87c8043077207bc146412d8cee19ec14640f780863daa03bc0431ed600e400490f9007a00ec03b81cf179604b4099902500860ee43cb80f7026e18d462693030a420b9a07bc797129e308c0968c27189602647c580f71d0104ce01e803b00ee073c87c80090072010c2bc8bcb025a04cc34286351ed61e5c4a6813717ea309c9188f8a826f253c4a688e517ea48c453b8adb15722bfc4738f8b0b9a0c741e68bea826700e4004803d0076073c2bc8bcb0f26010c08e85330df648fc157412d96162adc57e8b1301ef10c45fc407580ea44a201ec03d008600e487c80f7025a10241fa824f026e1e5c4a78c2305fa026456c87b1026504de7a685b71cb904ce1fa824f184e447a096c3b9026604b42609248825b0ee40998361025a16c40979249096613942928e2a826704b40378043042a0ee4735412d81ee07a4099812d026e092c0e18667049a3ab2125c12d0b6204dc09680f703d204cc87c80430772043c3338ead0aaa04bc271836105ee0ee41b080f721f201ac16382c10e9211ec19583f122f104de2d5812d81ee07a4099803d001200e402183b90f2612f426484c1098a04dc12581c900e216bc09680a704220d82125c7930772047415785af021e006c22089aa826f0ee433381c3037226aa099d0f90772092c3318ea10cca0c2c0e480710af604cc26085a91e12115c0b48353026e12ec27643539e120d8410880ca826716c40998dec86173a84226866321f2010c1dc847b061615ec03880ed027a0d842d484e305ef128410a424ba1f2010c1dc85ab1cfe390c2d784c50036113425d857b09da04cc23d830b06d21fda0f4c0f7001200e402183b90f260bdc0e4807106a607a40e480710dba010c1dc87930cc63a84185844d08fa1f9c3cb857b129a2d346b0830b0772072412585b105820b3c10880fd02661d2417d80a709ca2d0410d8b2d09ce0dca1a9c1c30dba03dc01e803900860ee43c98fd50f2e25345fa80e3101a07a431a86670fc61314215824b058e11f20f4cd6103d1092e125836086671d242d842f7807a0ee43c982f7098a136c0a08143021e03b400d8071061611ec242844d10190bde36e80f7007a43e401c80430f2e25345fa85ab0c520ee43c9863505ee3a84226847f08f61f9c185903500e203b40c890610df50bde7ea879301c6203473e87e285cf40b403841398032002401c8043023a12f426484c11e120abc4888138855f381402080051ed61e5c4a78955129a2dbc5fa8b4d19e20abc18e8b3f18e610c405a85970a9a002c42d42af955e2ab47bb8a62816b010400288b5063a2cfc63984311f663ccc2cb854d10b6020c05a8891055d093609985b0849704b42d841e9a60616cc096835a82730ca420484c1098a006c22092b51c9a0a7c8b240f781ee16ac01e801921f2132417b40f7a35a18d400c803d0f26203487c800900720ee407b813908120ca44c141398f26006407185b1226603f428840f7807a1e4c40680e321f200e41dc84c909823c2407b8e05246225cc627824d0f2d03de2048982807b002401c804307721e4c20f80f7003200f40e18139026e04b45e1806103d24c0c64f85b306b2006c25e8737049611b423c80851ed639341a941e99bda1304735808a8273107c3d98361195a39ac7849303010a3a4c5ae8138807b1ecc02183b90f2607a46569303027200f430c82ec83d3107c02183b90f2603b401e930306b207a43ea82ed0bba0b3c7cb41e9883e0ee4981835916fe0844721808a807b107c3d983b9027246b41768b47007a2dfc2ea830b22ce11ea07bc04321f20b9c1958333083e010c1dc8793195a0d6409b812d03d202542628c9f1d7a3ab42b186fb01ee1b6a0f4c333077232b4096841f06b2070c0e4804321f20b9c00480390cce006c2d98565097a1324260846d08f2092c04581e91ed63da41a9c2fb0f2e1cf4514433386ea0ee4021826521f20b9c20f87c505da0ccc3c783291e124c0c26085b1021e199c74691790a6a11ec16587348667010c1dc82650f8a0bb438d90f905ce107c01c8793195a0d64167912b077e34a429a853106660ddc26483530db50dde0fc8a190f263dac6ed83770f2e12f44a78955129a31845b78bf50d5e33c47de926c86eb010c87c82e7083e0ee43c987d5065632b41ac80ed0c5601bc29785330a520ccc1ba83bf1c520ecc57043bf83d608521d9c03900861e4c58c8e290f2e28644aa894d16de2fd41bb84bd19e231f493643778df6138a1bac41f00860ee407b84c91a52021436d871706a70da459d847a866702542628ebd09c613940978c9f0ac6085437d81eb0db50cae3c9878f06520cac7849303098216c40878667193a4682132c41f1cd2099421242e7883e0ee43fe85650f9e072413242bf85ce) (ReplayFast.packedGroup 6 0x13b447e84eb0972131c00d8053038608dc15390231ccd134e34084d3098e181c8ea8c628d033a4434e91d90aae164480f86d88a8b18946fd8613053615120d3c39b034d15ce1e18b2087bb0ec493c8384834f1bbc10283dc8283069c0d78140850f01341d88573003608e41438071097213b4297859e821b04345954573809a0ec42b980710aa612d4143823524f246ba143c287058e0a222b9c4b90ae613b233fca4d1e222a5233ec5b7159919de73c8ad28acb1f3c7038564829f0eec400814e8cdf19dc175c2eb159a3b7433f461591a22b4a0dfc3af187e10fc0df9078864b06ac6fe8fd504323ad2175cad5035647341928ff503562b3c1758ad90eea2b448e68d2713a21bcc8c6846908de2b4c34e8b751056344a2fbc6cd00750c960d58acf05d62b643ba832515a115ae3a282ae85d70bac55d901b15a50bae0d5867d05d6185475a42eb95a619fc33e85f7152a162433491cd14ce15ac1c98a4d100e107c175456b8bee2a540d5867d0cfe197c0678431063a2b548e6856b0cdd19fe0d5867d239a18547fa456b8d3a15aa30ac793100e185233ec1ab15b22b3c56a8775007e2b422fbc67d15b23cec0d58acf0bee2b443ba8ad48cfb40a479d467b886e20b233ccb6908ad18a624f86288cef37ac569466f863a10c465b4629899638a230acad715a648945d785371f921104221801b087e2a54215871b0cbe29fc2078e51159e47340c18a671c7235141238ad10d3a1d4c66f460f9b921ecc8ab8c790c1e411c3d48fd50c2a35e464083ed07de29fc54a878f23660a8c1c8801b17263d4c82546158f6631e43d491571b923f543c083f50f8625944578c4f0d5a2c8c253913907161fdc3f88679124e16f42048a4d14fe26141c88a948c1f1ecc8ab8dc91faa16dc40791390ca21fda23acc4523650c46194847482d72c0c3fe87d10f9e1c6c76a88d11ca21cbc578818902d62a2c3078b190622111476b87010fe10c465638ae5156a0c446f989168623006456b87b10afa11fc24086151c160eac188461595f61a4455089f90b7229cc1e18a588c1f1ff4278c8dd1a2a111449a855b0abe2f7a0b5c01915ae1ff476a8ac70afa1f447288183031a2bc446887cf0e362c2470a81bd183613c40b58afa89e31a4436f84f1123a2edc0fc836107720312213c18d084e0d6a116c28d10f208b2305c39316ed175660190c28ba31b4407c897e820f22c40ac81068b8f3c0433345ad841e462a1d3c327074d0ef61de904e8b271a742c8c7530e3115fe3e2922f168d15c620f8f308acf1a7c8fb445d88b611722aecbdb0f9e18946014559836e2d622a7c6a50e2d153635c8b028a8f083c0eb417d8982353a0aac17b061504560aa8161012246b408a8cc682ab05540be85070d462fdc7ff829d236e0b4478043e187c22c0a291cf6b1abd148671787ba8a2f2c4457a90ab15fd05560b08155237246cc6ff8cf482ab145c8d981b9036e32440aa8bf68a2f46cc0498733037232440b08e828a230c548eb415582c20fb467a84ff0bc2055403844fb8eb21d5c8b744f181ba21ba273c5d30b9e0f342f781ee89c33adc5398b8f1541136e7228ac08977059457544b3851604e2020c041137d025e0208ec2800b010400280968963010485944a980824582019c005008200ca251c041000a12a2250c005008231aa24bc041000a2d9a245c0411295121602087da88f300140208b5688e301046de445f8082185222bc04116c5012e020804a88670014841442d8082001495241cb808200140e54425808226ca20ec041128910460029090881b0104002890e87ef0104002842c82930014020814887cf001477943db8082001463f43d9808200144c543d7808215fa1e9c0050082151a1e6c0051aa50efe002854e876701042b84377800a01044b14375800a3cb21b4c00512110d4e0028f62865701040028eea861701044834309800a3a9a17ec0050082216a008c00500210bde002881285cf00140208f048583001440b42bd800a2042157c00500822cca146c0050082210a145c041000a20fa126c0050082207a125c005008220e2041c0050082020a111c04110750176020805c83df010441b41e980822d9209cc04119c504de0028041118d04ce0208b38825f29b4535877514e104b63978db481ef10246a540dd98ea2ad204fc9c715fd02665888ab515f62bc455086911d8d01ee38c855b202101de3d79230807b2c645848afb15e229cc5888aa10e7e08942188fd8807700ec450850a80771c642ad866720220244011824680731bdc34e8b52801300f403b9189000e19444018c59207a1fba003c03d00ee375c26483b9007643e4004803900863f5403d83f5204a10242bc800718b244ec07e85e70a66138c15e86dd0f2e309c4a68ab7169a3eca003cdd70992193c15e85b101321e3c003409986121b743cb894f129a308c5fa8b4d18ba026203dc03d00ee375c01d8fd5099243e4004803900862cf431a82bd0b6203f403d878f06260cb436e87971b5e253439e8b4d17a61b6a03dc077099216c41dc835b22621e4203bc3b9007a00ec0e790f900861e4c03b864700c203749819025027216b41ad8359025e3664274868124b101de1dc803d007643e4021807708120ca403d803d00760ee403b8409026e200c7ea8329039e43e401c8043013e15e47b5867d0d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x40143cc8bff0d6e041c5cf8942820f041c53c86b7154a0c9454e853d187a2a7c802879904ce2ffc55183250d6e2a947a4825d0d6e46d436b84cf024a17dc2d54325987a1adc802879906432ffc4a14107987a40143cc826701e20cdc54a8a9909ee2a6c0ac8107153e0d74551894303f20b0c4d18a9684cf0f1c3cf8a9300c620ca101c327171507663378ad70b762aea014c029005a099a05dc94f01760f6c53f40b1949a2aa41cb8431063a040401940a181062262031c0b1019e018c3d98589058606ac050880b19fa031c1618d271d2902c60318cfd00c63dfc031885d0f66162403180b105863a54266866f0afa2c940d5894303b208241908aeb040608144058965187a227c69d8da48643018c16181ab062a1ecc2c484cd0cde15f4592873f0dce202c61e8c170d1e46d42608bac83b30c5457c810914ae2bbc53882050d2230dc69d40b1858602865fe80b0812f06c41f840118d220042031c097142a018a04bc06310022e1405081d900c6025c6f58aec812f025c03180190cde15f419285f923321a443d4871d1346144473040a183b2028404b8063003219bc3d4857d064a17e454d8aeb15f20c5438e8e611bd6376a0ecc0a1012e018c00c866f064a29e45428991213a2a0c54480118f5215f42fc8dd30e3a1b7c4d1896512ce398468781d91a5e36542448321095612b400882f7209a238c157863b09ea2f72050c0a11e42018a050ce0300c6200405043a98fd23a8210fc4d120f616d204bd12f00c7018c2c48097075232540584097812e018c01f821f130e3fa210fc21f0649025e64b8063864a473423681ab0b12018c33786390f662c942fc80b112863a5418a821f023a0424104838d09761dd439f82251ad626a46b787df1a6e1c94391840312ee10dc21c80970612211a25dc9ad0975087e3d9821e88db1bcc8e68589026901de06781ab007e01da192c32508da1bcc3d98a151c750c962c4846d0de6018c337857d15ba2b7c34886a90f6638ec37c8a690dba2b8c38e892715020c944fc8a9688db2b8c56e871d124e16243d9803f00c62b7c71d866f0d221b7c2be846d152e21cc4008a8113f22e14534446d8b121aa443f832595c61c744938a8108da25943e083fb064911b654088af197a325c5344325819e0bae85e8801075e196c04d8c3f0ac638ca0dfd175081e06fa05cc08921aa004e60986f9058606ac468801308561f2c8e580ce80271b1c00982c3064a304c37c88050f3e0e2c73688d115ee1ae40d58a6f153a2a1c112928e811302245648af308da2c4c585857f15ce00fc57e8063174630cc2df86df05d6093c4b98a750162464c45780b91f6116fe5fe8a8d192e2a8c18a846d0afe2b9c0448b2515922bcc57e806317461a4417589730afa1e322bfccfd01122b242368d8b05d615f45858b2515e629d40588f71151a217455183151efe2bf43a085738d22305a2a6c11707d915167b38cfa8a7b0f1c067833b162e3a2c3d242218e8e088469b425b87ce1ac2044c25b228a096c0448d3e867312bc358425b88da473453a8af316162bf436f874104b6217476e8aa3076a2a3212dc46d162602248e6804f14ea096c5798b0b15fa1b7c348874115ce2e8c4b98d2f1d76349464284bd1546086c2d885ab17aa0ebc04d811921ea199c19385551bee39c473991b1169501762b7805d11d5096e8e6846d15e62c2c57e86df0e8229d419c8a8d229a0ed4551825b160903260f880c90491044e8b2811318690ed63488d391a490ce653a846d16262bcc5858afd0dbe1a443a0808914b62c147778e7b15460e4c1128d25125e373c50e8ab7065239d407587ea8113022419c853d0a8a0cbc1da454588da45321dac339076a3c4459481110a873c2c2af8385037228f229ec339076a0c9c078888104da275219cca7515e611b45898aa306722bf4112825d15ce2c2c642892916de25d45d1833714022a3219ccaa309ee2a3418a8a75071a2bcc8c990050dba11b461e8b17156e0ce46aa868f160a14f48da433989ee11b45898c3d162e2adc802825d15ce1e4c4b885bf0dae3f5464587df0e7a15348da8339099e00ec2d5453d98ce0d2c06685a3195e1b34092450b85ee14f2269c2ef0a1511b66f58b04882b079c124437d86fa11fa19cd07d23690a6629985270bb904fe0c08748827b0ee486f403d807a2ad207dcf2b01f6241206bc41f1daa0ca406b813d217e37ec14e8cbf082a11a458a8cac827b0ca476a8b470e5a3a94079850d08d2150c0428f6881af184c769815b01ae357207dc73f1dbd03be7668eb51571014676a857f221a18c402890bf081e37ec31286130a8a0a7407791b301ca029c1f5846d08d204f2077c4b509821a8c1e185a301f6171c14c84e480a304fc0288a7b156603bc260833881df3b542bf84d301de03942a2868489a7443455c84d3155218c455586390f5a406c55a8ed50afe16842a280a717862abc39f8daf07363e8453143c38996388a19ccb29067104fe1e584d30c6215cc1e1804d09da2d1c34285450d021a8c07280a7027d1a167698c5518051a06312854501f61a042d1813f096a029a340c0e50982358a2b9d10d0c6202ca276c0ef0ae5134e30991ef23ca3b4c27f8c02854f2cf4264865d1c25014680d82850786010c02840539b5608f48394051809a1b743188ed520362c644fe805109a6) (q (ReplayFast.packedGroup 6 0x86c38e8c43200207e405e82671c6d146656781ed15a2106456c8adb1faa146473d8a7e8a3319bc56b86e1046a1e5c4a68bf501062b341b6895516de253c61189a1116e034472a8aa9092e18fc91e44199fce443428c894d17ea2b6c0f68ad1152a2b5479c8419155114663378ad703da2b4456786e10a2301ec0418acd0f2e16f41ca867e88333aa45ba85e11b5a106400f446398460ff424b44218302007a03dc07b03da020c7fe85631b5a199a03dc6a500463f9403d41ed8d4a008c210875103da41a403d82a11d4107b621087510d4a008c0f68b3c872b19bc1ca8ad68843108459e4395872e0e541c88a4d14ce29fc20f820f0279108604186a50046107433385630abe444c03d8d05046e134a20ec1b7178507b603d81b903da444c80c44138436270a1a1c1190b690cde68486c281d345540744087a2aa021a0ecc24d10f904fe1978453027e0fca0c2c66f15ae1bbc3708a6720822b42099c66f15ae3f446cd410d85f206e4080c563003503fe7d9810101fe04ca05dc3151e65020e0418ad4816308d4337879715ad020e569808311a22b62041c0b114fe1ecc19b8adb1faa06144a78c230176048404140bb88060d043de408395a6043405889a1030a253c4aa894d017636545fa8b4d15520d04041407385460a74039801b09f23f141a14083984631843d98fd10cde2b5c0588a7f0cd21ef43dd84130e7e1d143a38ad10d3a076428d8d67152a387c0418899083a0c0c6ee877e883b19bc56b86f105fe2b3a0ecc3f50f663f443378ad7016229fc33489a102aa04e42c4828b1c3e2a54197884d07d60afc48a81d91499104e3d98fd10cde2b5c11a89a10fbe314420e81e9082623a40408f4f0ef510763378ad70a3637743bb4413834a04e40f4828b112a0efc2a0901d01bd0d0638e8ace830b08d41a041519012300c5d0847d039a0542086c66f15ae02c453f8413021a0e441cd839d15b22a545338a4d10123cf40e781851ee624820c2c8090c3a188c6fc862108420612209c41315b6107456c8fd5085602c453f866913422b541a0894d01762fd45a68aa918a210fc3a38a95062a165c019441d8a2210744048c0308c618843464511883a13de2bc8c0288bf110434c441d901219da209c42b089611145548615152a19bc56b80b114fe2b6459b88a919d603f460743418cde2b5c6ee879681632b543378ad7066e2b6c1a0823508262b442368797129a2fd43d98fd5016213dc21587e30c6a2aa422084432322006a058c45f152a19bc56b8341066e2b6c11a846d0f2e25345a68bf5129e308c3d98fd50cd226841e58431063a3ecc0588c470b2e03f41dc81cf114a107455d44f79552104c5688ad30d3a10245ba83291be1117e22f8aa9050f10fc143445f8cde2b5c1a0833715b608d42098ad108da1e5c4a68bf508be314439e8ad309ee41647838129017d13de34e84471e7a418c4a88d0520f63e0a236c66f1bba2b5a22fc3a3064e19bc56b8235134210ac21a905923ba3044533812913da2aec4a7894d18462fd420e853b2535104e1a0833715b61dd456743418c2a2b62184c80911a22f142b882cf0e710b3659e8bc30b42194c72d40b195522d345fa866f15ae02c418e8f32850f30442098749168109b655d866f15ae16dc1848acc825304a413641bd850e2b32094c66f15ae04a42de8acc83530e8c1938f3d08f6061c0d48e3c825308d43378ad708da04a40de8c5721e603ac56784b50b3e179c5988ad48253106c0949024846b19bc56b810d0682117c55d823514ce0e7c1ca8a4d152a03c44408327037a0b3469490251fbe37dc2bc8920846b04341a0845f157619bc56b8235152a0e5c52683bd81e240fc20d83bc846b0434193834108be2aec286861b090e08d41008adb15aa2b3c3ba8ad11f5e1d92243cc2d010d117e1a0830902191076417828b08bd0c263378ad70b760c245264341821a19bc56b8acd0682299c1cf8395152a17ec136ca4d01e22204136913c868304343378acd15ae010c0ca42dd8d2202b424b42878cde16f456b410d8cde2b5c53f839b07220e745338a4d06822a5456a810d0dee2b44567877505ba2b6a086c4ed050e070c08643418cde2b5c1ce8a4d07222a541cd8a67157604444988341068b3db478843418cde19f456b4037806e0a3218fcd41063e0dba184cb35001102f656683f5017a29fc0d1c66f15ae16dc2de8abb03a6293205ec691159a19bc56b83fb155202f468385bd072229344c38a94817b1dd456d83fb155211143378ad70d222b342db8ccf14ce100420183f50dca26841a0833f068a2c9c4a7895512ae25646ca8b6f0912244c826812315a62dd405e877f0a320c2420e81ef03261edc46a860f095e121c91b80c11f4206562de8a4c817b3184667830308ae1dc44498895214a0a2c251841d03261e0c3078145017a06540d1867482471de40918456897704fc1f5446d8f663a1484f8fd4878b1b9456a435d8012293219bcc0115a50c86567801915e9099e19a930a81d3167c2d084b901d201c20aec2a3003504967848df0820f099c551815d154a0b0c54b8019152a041c54d8a99024a298450a8a79040a268c54f415d8642041c8fe8a9a820f041c379815c864b34ac3c84125a28a0492190caa304cf099c4038ed884cf2a4c03180b9152e041c6a34125878a36141904107987a) (ReplayFast.packedGroup 6 0x1e3c8d987190936167a02ac1131dae0974038827305a22d1c1f583ef0f1e1d2402a85b084e74054624423b8b4208ec12ec5370a521c5211dc113203640541f591b3195e168a0cac5091d7214a42d2411382260f9479a8e7522ca055c91b80c12036117c2d0852d194218ba089cf35022606542328de6822711140d5901b0112117c08980391cea1a8c28183e30e321c5c2c8873d021a155c38d88151c76202c23341958192041c22281ab0226406c7ea845f032a10ac8d991b507e21a7414e823b019603f4296807104ba40fc74a8da518660c541c78d9084bb0f1c12e87a1039238fc704423ba3d616bc2af91ec832b0ca473a84091e6e20d2089c45f242e14143088fff0bca405414e810d07e21e3c7e640c9865e08ec0ca8115019239d47f3811281930ebc64b8195065e08ec3c889d10ebe01bc21f809b202a03220cac2eb04e6065404442a1a47a49b2139c3af187e463442e87b3007206ac3d68c331c7617b41388e2f1ac909c61978e751e6a03e212ccc23170e2b8211dc2eb032a04d60448063026a35ea11ac6a30e0a055c1f841bf8d4617420d6cea1207104d63798c830269065640381be812f025c1f54185819e2ad2099c1ab162104a66fd80e8822f3d6409c40ef8dee414a05ec6a51301002e623831d016a002c17e40b18faa312414e8dfa80f73a843fb403980f62b4401c8b3c80ff18fc03f87de812708141714083888a41a201cc0830072199456d403980722b6423680b1129a2fd456786351fa21f7c05e874515a9020e31a866f010600e403d8ad1159a2b5c0498adb1faa199c29d8acf017a1bbc533810b032902f6337808300722b6411a8ad7025229fc56689a1016204cc6d7894f129a0b9461180d117ea22dc96e8e55155207a405e82ae812701ec5688ea10eba19bc01c8ad9025229fc56b8acf012603441fd894f04b202c4533823b0309024e03d8ad11d42113401c8aa915a600ee34e82a31b1e46d46e18bbb02ce14ac7ad403995aa01ec56882d705b22b6c094808300723fd4569869d0126199c26885632226359c01d409380f62b4420e82d680732b3c03d8ad105ae0b6456d82b30cde2b5c0948a7f01de1cf4569869d004e2a5418a8391164625345fa8c731552103c1508039012606b41388116807301ec01c8ad081df01ec5688ad3007201ec56882d705b219bc56b86eb15b604a453f82b315a6009c54a83911b5e03bc20783150542024c0db8117099e16c2138c4cf0db61dbc139827085b33c8c75042d780f63f3a159c07b14422b420eec1dd05590ac63fe8f2318f642ea013c69d047a254479e8d1f004e1b4408c905f20f9045e5ba91b307da0fac08b82a31da10a8634e842b08be1d4c26889510da6086c36e8b5080f719bc56b8083159a17ec03d8ad915a619bc56b812901062b34028819484cf1afc3618697097d07b63fe8de080f704a453f807b155203444a78266817b392c05e41bd9c86029a05eca9501062b343378ad70b7a261c526407b95aa19bc0418ad7159a17ec0948a7f037a01ec39e873f15b602f41898315152a0eac5cc8a11199640e205ec12914fe19bc56b86e5046a07b405e81db1dc2309a05ec341017907b60f687b5017b2b3c11a866f15ae020c593894f18c202f20f6c12914fe19bc56b86e5046a020c593894f184606f412881ed12aa36546338acd13420d1c1a087c30bfa19c425441ed81060ac4566407b837a0944569866f15ae04a453f823501062c9c4a68b4d12aa2dbc6ca894f18ce308c3728acd03da09b4150807b05630d0427942a1824210041598f8c84db15b4247407b80f619bc56b86e5046a26840f7845705ae089c16c86bf0f121a5c1b782c1152a02ac1978e7483db19bc56b86e506821de20decad303da086c1e58a67037a2a54197843f00f60e2473a80f883db0f2c53381bd152a19bc56b8235164e25545b786e515a607b435f868f1acd07b654a832f087e1cf439f8adb207207b46968663054604fa0f6c43f0fe230fc237811a837b04a453f8377159d04a609482b0817b02f467641a388120ca41af835b076e0852094c1a315b207b41368129047a06f20f6c66f15ae020c56681ed15b6112c783819483db0d8c0f6821b03462b6415080b112aa2dbc56882350cde2b5c7e88ad50e7e1b0c1aed2851b5d068e0418acd083e068a158c083159a19bc56b85bd06b9093e2f3859f049d0a86568866f078a2b5a0c3c32707463c1c608847b0232061a0f6ca95037b283452680830379046e158903901f70a8c750407b80f61a940118083159a19bc56b85bd149a15440e287590542404203dc07b085607b456886a501062b3456d80fb054a046c56c8fd504ce253c4a68c2317ea314491e873d0e261c6c3358d1884cf08d4337826715ad046e03d80fb087e2b3c0f68ad101f60e544a68bf512aa2dbc56d807b08562b5472c895d0c6a110c06b8051097a046c2d9439581f607b456886a50cde2b5c6b38a95072a099e56786e10f2d03ee56d807b085607b4568866f15ae2aa456786e104ce2b6407d8973189e144207dc1ed00f610ac56d80ef01061f8c07d87e084cf19bc56b86e101062b344d087b3046a04cc3cb863f0c7a253c4aa894d18462dbc5fa898908c501ee3378ad7159e07b456886e108322b6411a879712aa2dbc4a78c2318c201ec35280830a321fdc39e8dc515aa))) (q (q (ReplayFast.packedGroup 6 0x176406791650d462dac00980191c0a033c8b28af30d4617640b08b0f20aa018400e875505f2480c57e871b0a6e1cec0728f43252e3d7c07ec797065e497a072c781129e25546308b6f0d5a129c4c940618026006470280cf22ca2c3c82a8b0b0e7a2bcc35185d902b61e043a9856115fa01844e684a70a6601c48db82cb059e1c6c356891d172231845dc8955127a1afc3cb877904360e2c12b828314e9033e00985d9003238140b0815b16261e045878335054a1a946a8854f0e3614dc7a18b0b00e24a5c5799055059e49444b6821b147a36242ab8afd00c232144948c610d5a129c27140b9803238148b2916b0a0e023c56485a9096a2732047c01300322c4c58785b723f223ea044c013160501de1fa81f90b15018e12981d4807f0df4241402585b20ac2009c013004a44bc083402580261adc0098d8500ee004c8bd8deb0d721bcc6ed880118d21be436e8025019e0c741618019007204241c58af7007e15941fa8ac30afa2a1c1e480e4807f009404480630cc1004e03b80b9007e0094067808f165e39b400980b28173435409a408f8112018c6bd4077811e06ac01f91cd01723b7487c804f00ee03f408a8d731872044c08c91db0b562c0408f814e822b0c9c8e690f9009e31a479e84651c6a13142aa88350b6239cc73891b0822739b40448775239a3bbc57640fd817201dc19391cd1cda3b7401f8e3b035626b457c8aeb14da045407e8112829f199c04a8555082a39cc8714113804a033c21a8e6d01121c741dd87a10dba042440d8113127a2e444b392dd11462624216874506a5045601f8af9017239b40448edd15d61c7403b832707761e8436e8e3b239a06ac084802501fa206c4b881131722259c6e9803903c63bbc31a919a82270eec3d086dd239a43e40278c690d5e1ab40fc84a721c633e42cf852f08ca139444d8c3880ef02e41dd87a10dba00fc73690f91b4a02248e681ab02120094067810700ca0c74218807715f22bac536871d072636fc40d80fd8d1e1e4203bc1ab004a033c0838431063a00fc05c8e6d21f2369404491cd021201dc104873f211d01de0d58025019e041c218831d007e02e41dd87a10dba39b487c8da5239a29c457782250c1622b46998b6f12e6321c94280768173473401f80b91d2a06ac07e8025162e033a07ec025241a033a05cc025019e1ecc59780b90165023e4008b851bd629bc89781070d6e28540128de51002349c6c2838b1bd62bdc6ed86b90f361b746928225125e373c1b980fd0b62130426a8df50b4620a40478cfa8213009406787930f621ebc01c8019026503a600c803881cb29442b98a4280cb3c2498184c100c903261aa8d00812f139c2f585ce80cf16ac032c5590b61015613b8d98804b473401f8055004a1ecc032865f2052103c40392250f962ebc05c85651bf637fc70382c502fe223c04b8cfa804b473401f80c9020e0f2c0448063004a2b146bd8ac114ca2afc0a7837714f9009602a8089007e009416181ab00ce3e1457b406780aa2c02012c03f022638ec06481ab00aa443c39880890d7247346fe810701ca00e408a8109200a227407482090dba009474a85e71ffe0e342d183150742346415580cd087225944b38067115e36542018e5f06a5045608a8055019205fc93a875f0cb246b4205829508be0faa0bfc0c902fd044e0648dd50d6e1994089817fa3662d645c04113a17a375475082f30d6e11140a783f307d63efc296901481cb015435c80891c5e00fc6fe81ab01ca38ea074d2bb2009039631c90451df10156072880b01ca02e403180551e36039405c806304320b0c0d5805522c5039602a80c9020e0f2c072808900c611dc5328113157e03a453e83771589044e02a84cd01ca02240318ac1031e06ac7e08abd00721ea455f817f022602f491e871b208a25c20c7c7512179044e02a80e50112018c5608abf019211dc0898091048e1a7402a80e50112018c55e84cd007237ac0d591b520fa05fe39e88150e3a2b12089c69d01ca0224031805508ee13340648deb236a133c89685ab012a09e2074c0e50112018c02a8477099a0ca42048b6d106a021481083eb01ee450c0bf81670362022a072cbaf01ca2e0c5a380e90f222d1c403853f03062e0c0c7870107de0be427d81130e02015426687670b8e2cf20c7c8070f4646cc2608055099a063c8968db71f3d063e8d980e517062d1c07485030e320f8c7cf41138ac61b52074c78f046903965d78b83168e38e40c1922480ab01540898f3501ca063c0ab827281cb03a479a8055022608ec038852d04ba0394139d1b311e246d2072c23b00e239d425b84fd01c909760608e750d4613f44a4423b822603a4205829d07d60fbc3c791b3236e2d7424f833281d3015437e86ff0f2246d425a80e5898211d202ac055053a03943c791b301d22794038818f896a37d2074c711165a13f45e040e582263aa402a829d01d2044c12e83ed00aa0a740c780710a66168c02a81131d5208ec01c829d1bf602243d4825d07da179c1fa87910d3a39d40648107019a3cdc07290bd1d2a369418a88b884bb01540898ea91cea0a740ab80c100e2401c0898ea91cea03042d0423b85460a7408a92bd1ffe006c2ad8e21173a0fa473a405582263aa402a823b0f1e490c8d9423b9cea45941f9405582263aa411d80551cea03041f9405580aa) (ReplayFast.packedGroup 6 0x283417a8f06860f0bf41d840df81be0c1a16bc3a305ad000e18c8002856301ac1584073817a01ca1e3c7fd0ab909763fe825c878b170c31743c38b86199a1ddc5c30c55007e2e1801e82cf170c0b343b58b8614220b4c5c302d100e62f180388763177401c43af8bbe00e21d0d16500710e562808038871b184401c43818c3200e21bec5d900710dee2ed803882b7056c01c416182c200e21bbc61300710dc630b803886cb197401c43558c9a00e21a0c64900710cd632380388667183401c42fd8c1200e217dc50500710be632c803885e3141c01c42eb89fe00e2174c7b3002e3952025c7b3002e2cc2014c02900950b6637183b485af0c9c17440038006121205dc3910175088621b8220858b02448e442c39dfa128a0acc7a917b901960ac8064854f0a9c78642b3875a3b22158c2d106f50aa685380e483c7078c67842a580de175214fc6d107b90a660178478852b447c07242879eda44da142c4471f210a0e35183c284fb1a7c83e40f7865203da13dc32f08a509de401844e84e70e8c71e425d883e374212bc3b712f9094e34e8e48849f1a746e1410d87620432124d0dd01c9091e3128c5484830d9407d423b9cba033a11cd1a5018908d689981848433415407242099e3a03120fad1bb011d07ce93980ce83e344fc09941e39d3a04ca0eace1b011d06e658e80c483631d8408a410d822208f481583870f1e1b44267907d021a16d20d7c1111e222ca47b68239211606bc17882f90f1e1b4424f8718835f04441d88384835b1b9435f41ab8f5e1f8a0cec38107460eac059400d98e600344b8401380260f820cac01309c1063e00982848303004c28b416b802605aa0bfc01309e100f6009803c81c7004c07140dd80260372020c013008102660098098817f004c05f417d80260dc20a7c01304f904fe0098934826f004c89041358026454208fc0131dd104560098a728227004c5724109802626e207ec013154103ee0098b0881eb004c40640e580262c3a067c013158d03160098a8a8183004c52c40b980262bea047c01315e1023600986fa80eb004c58c40619262111c42b403b951a17b4540401d8f2e1b84878401988aa0cbc00c801d012200ec1c4808d05de09141f583f319f606040b3403b803a025422a832f0032005c09f82ef05e60a7c5089039071603e483f81111ace194424e8089049e43747178b990a450076197801908aa018401d81f5003900ee13d803b09750186805832f08aa0e243c881f104921b3c0d6403b84f60aa40358748803b42c400e40358026031200ec3eb08420fca00bc01722ae00648814017803a00e43d4801715e5008e8d9854c802f00d4009801d00721ea47ea80230ea22bf45878c790dca01d489c84590e7a12f43ce8b6f12aa02e4047803b002e06bc030403b8026007401c87a91faa008c3a88afd161e31e4372873d097a00ea05cc013003a00e43d48fd500461d4457e8b0f18f21b9403a832901f9023e00e8fd500ea008c89c8459180a48cc1f6406180c22a8c1c88409151901ee85882a51f45011e08c9138802f007401c87a91faa008c03a913908b20e2c02380171545011e0098047161d0186009873d161e0e0c1c4838b25ed00ee5f9879c806b00747ea80231ffa16aa011c01d1faa01d4030803b00461a8c07d87128047008c030801d00ea3f548d980351d41008e0098061003a00e43d4803b00462c3c03a8fd500e61a8c06086631d4219441518715032a447a039c71300e61c42030c01d1faa367403a40478722306c546403b8e36007403a8fd5007640e4009801d1faa01d419780390f522c3c3c08287214e2e64750403b803a00e43d4871b15460184009804718f2007401c87a915e62c3c3d880751faa1e143c08b8d00360a8c188803b151a429c57e8391061a2c9c17d894d04362d34855837306de068409b4061803a011c7ea809500f5011e00e8075088a3f52011c01d00ea3f542228ea8803b006470280cf003a46cc8b282a50d4a008c38c8e1d0a0a117a011c0190212033c03080191c0a058400e91652366056c01186ff0bba41ac37a8b7505a236d404740238d4a4b3c4cb807100363d7474c401d803200740238b12803b004c2e180191c0a033c07a85070d46008c0b087810f4e2c3c030916b04821c6c63c90550172253c4aa8c6116de1ab425384a51d1a12f400e895d0546370c57e40b98026006470280cf161e018482a802322d602e428386a302c21e5c072838b00de0a749688563021a00746b48f5f1b860e1c74a8391128503d657987a70641023e0098019224203d46bd87a7011d04263d3804681cb141c35180191c0a033c0ad807101ca177414c8537020f1294267862881cb004c00c8e05019e056c03885070d4605842eb82410a6a3a3400e82a31b86448407287a7011e05f456440e58d4601c4120853502fa03d2067c0191c0a03942838c09020e178c3d38133033a302428380ce81cb006470291b301ca07cc1f683f11c720a745cd8c35037206d42f292cd0195039607287a70032011a072c10900323814205901509fe35440728b9c8213006470291b30212141438683f30ffe04342d741098bca006470291b3021a0fcc15191ac820f006470285071812178c07280cf819e4b42072c013161e44047ff911e819f158c351829d236e0b441f78f0105f20072030c0191c0a)) (q (ReplayFast.packedGroup 6 0x42c0e280b900ea0c344d1869119da41340fc81ff1cc21234140858504360bca02fc2d100261f641c483410329004e02f81311806004c3ea40998afa050a009c2d107120fcc09882d10132004c0f84099980605aa009c1f3026206541c4805f083201341c5818d070201c4187810b08420a9410680130c6a060a009c19502620e04038805f07160e24026830f0216108415281f903ea0b4405c869101f61cfc03a805500261e0c3ef8973115e3eaa009c195070201c402f82a5041a1f6460182d10026026419e841d202e006a211c41d202e0df220ec78f0d460e841f8433d870201c404a844106fa1e3c65f418d877607240c68e6682630cf420e8389032a017c1c5806d048e04c423987d48843108c4a94131809a3a5c098433d883a1ff40f882d1032a0e2402f8419022603ec01080c5062a18941b881f30afa1eb431c833d0172050c047441d832a0e24085841d0c4a07cc1b8857d00da004c21081ed05a206541c4805f0832044c0f88639013110862078e50883b3b2c009441990120e4488584f712410fce028808886fb0a748db845f06fa3d6a1f4c43112d501f644a890b060601f40408644817b363c34e80bd0e220bec17882eb08be006c80a802287cb1d1c2b543e18cf6392c2b587de85131a743a982888723202496987d7061e37e219ec19502160e220cfc19f055e00cc0a685c906d21e32168c3e1032a00841c8803b07120b4419e838887c300841c883e5151a07cc2db83e115010f961c480210722065401d87b305a1017e02f83898042030c1c480c4857b1d1c18141b583da02220c8c9e51805017e009805f03da06440ca805f036a008407d81f50e36031418a801701ca03a408985ed1ba625944578109023a042c05c8691134633b40088e6103fe12342e08585057a23da0dacc0101c1017e0ca819100be0384468834081c3073c0da873080bf004c0ca802103ea06440f8834101f603141c58b4700be13b40f983e5070203821f2c3e502260c542be86390286042c05c41438d221cfc77d40e189da072402680e10262050c87685a9075d0f963d787ad011206145a3805f07bf07241c080e08683042c09b4191804206541c8803b03220b460858e948323064400941b590120b4439a8531036906460ca802107222d1c27681f311a23e02070c15b1c72064407082f100710b4618782d125a50a2617d871083770d041d8414185d60ec202ac10f038634340a083650375008614480fd018606540858943067a03f4061802100aa2a5a19ec0510025050e0a189410072234c74884e4851303a407e80c300422a5c0ca804d14f226541c584d70512005c55185ed0f2a042c54d81c503ea0c3438e8dd313461a444b2896703f207fc19e8d2f1b2a0a04730904d0436160c2c282f38a16321a144c0fd0186008454b82f305122a4a1e4c7fd038a091c186844d07bd0bce2db80fc8513443400940558b6e07ca010c195009a03f41c581cf0512050c010857902a201545528803079211fc187818b202a10a202ac0fd051215dc0108195009a32c40e7838b0216043c54d801b061a0152144c0c3004206541c582f303e20a240858a9a85e7030c17986551f490a260e78055061e489c0dac8091bf21a3202ac4831012489a010c38b032a01340e78143196206d40858a9b07ca0a245e584e5004207c43278f6d244e28f4186880921460152144c195071615e42bb801b122e0c340f88a3d00ab0a241408491244e202402a4021809a3134272818d0b3a00845ad43e5832a01341c581cf196206d40858a9b098a16a400d8a3d122e0c340f8828909b2330491343e382b600e21eec59f163e132459e804f09ca14bc2aa857a87530cec1cd81b08707477494d838286470c8c219438f82c20d541d74389871e03021bcc49f1d0d0d5e31a83ae837b0e041ab4183837a16ba00fc183003e08441abc37100e10c4e0b3801f01150bbe2dc80c0844f0d9417c801a843f0e6406042018762474c01c41bf9ea224ac92a83ae81231a848da4069879a07ba023c21f0e3600ec02382f500d21fec04882330111024622d90490122025419380e90eb247a43c886a301f217441c482ef1ed21c541da806d0a5205a43ea8357019501a622d90490122025438d910f0eb247a410083a3037e01a2023c03b044e443c7508fb5008e323a11cc3a5064e1f54911835b084e083c1098dfb0a8908ce6778ae0844f3a846b8421f844e11743ad83a9043d089e01d832707521cac3fb8fbb0e16006a0dcc65122822e346dd801a820312fc46b88db05ee089c126403b87ba03145408101151208240e28239062606e486d830d009a2a14593838b01d22a0c84e8a8703da005c546803b1ba6268c687896503f2129c69782330502086c64384bd09ca4a8c74886a309490c4e085818f21b504061ee8a8115120404541423987ba08e454442f3832a200c226830d079108e622580c5150208e4541810105e61e5a080c0e9129e04046118dd315190bce104838b03672ca408883790705040608083e514f611143fe87f30fe23ff454341018ffa0c4c1f483e31bca32ec20783ed0fe21fcc17981b302010fa63fe8de3150d0f9607487b1129e0f8c54387fd01d23b5468a8a7d213a37ba1f1cbab0ffa37cc54343e191a22a1a1eecc01150d0f261c58f19018501e6750807886331de428e877c85eb) (ReplayFast.packedGroup 6 0x814014874518be2f9438f847080532c8c4a68bf50cf62d344aa88850dd61ecc18a8e1f040a069c1458de902ee22ec20382b500b600a2053c01d014e04960038012814f01140e6801d164625345fa80a7152e042c65a40a7803a029c2db847701ae0142080c22702c1029e00e8007003a0114591894d169a23ec5fa8a811c3e0c544d2895516de253c375805108ee042c56f869112ba23b444b80ad0926040200ec04504660114843804503aa01148e88045003a00d2033c69d0f22019c784401d803a3a8c0228b23129a2fd405383ef024a04b421892aa824b2d345fa8aab0666287459f869d04361cf48df827d0249029e02280a704650d9e2078b7506cd029e02280a700690dee207832908a205441c0837100e20a7465f902108d2416a1b3c329168232fc8a181a2814f029c1abc37702a1029e06b801d031e436c4a68bf51d46029a00ec045003a00d20eec7af1e7228747d9831d08620772199ca9715563ce456f416183ea0ebc0b0801a85631bdc6e5410785e2041a0e6c151081e0e041b88b4700e20a7418792d50845054620787d51da60f8c17882fb0e0e46cc22f8cba816b1a7484b879100cf133c033401d808a07541358013003a421c591894d17ea05441bb80b5037d054602281cd048e300c02280b50c4e223c8d987ad02a10076022826b002607540c8801d129a2fd41998377016a0ac2199c013008a1eb405392310c722a5c5558f2b167d0ac662081910b4248c47df835684d7091c132c0650a1907368678cd483231bdc34e82a682a305441a88ae082a32f0c59e85c50c6a345c1f640b582b61682053c7ad1daa103c022837b1bf6189c3e2888f014e46cc84b8639197e2b7c571842b17f101164688b0711a2011440480b502a2073c1d6811119423cf48ca8569212505460228191016a20240e6910b0c4609940a8843f065e0d9a132d107074602fc7b392ef0ba107360c88045016a20241588809220e0a5c1d1826504d63a4c0e692ee856328e40a8d183156216ec0638a44816b0ac41d58809016a1a0c31081511c6a3cf2158c3ab10123db4223828512624b9c0a8878f0b523b1205ac3ab0aee15e405a41b1a4de06c205acf3d02a10116468804500ea376c8ac80b50562004c3cb895516de49f2158c0b5032220241c891a881c30ee413240b5832201146ed8075016a004c3cb894f056203841fa840f150e0fe46f2844315850ac60c891a8816b0644404841f076e03842b88df905622f12022c8d1008a063c05a83f31602004c3cb894d169a2fd44a78c6706661eb47328ac30afa26c45768a87153a29bc42883151c3e088410288ed051a457422a43f3901202fc1c8c3b9039e099205ac0451012187451c845322910116468819116020114009839107f20ccc5588ac30b7615f41bc8b23129e25345fa8b4d0e4202d454e437982162942199c80906660fcc19a84190d0614941bc4391881e11dc2dd8a5501c303841c841918c3a202443681910f990116404804488b72a7c5448af9062a3afa22cc4db15262b047138ecf18762a9c23b8a6488ab1a4c16044538c3a15c21ebc21b19490dae114917e857718dc15d402f87ae0daa016c4d3087100ae017802b005a3dec4c844519e7e0e041b88d971ca1113e10d843886a31eb41a8444398ce16344764345865e3fe42288344835f298c0d78a4888330cd42d5420b8832082c3aa8f6c887313245f3420b8832082c62c44198d3a13247ee8418886f1b7403a843389921a742304319956626d454f8cdd063a165c18c442d8dba372c03a431987ae23b2029c69d0dee014a02ec31900b9109e157828b03d2122c2568cec847f132411f442182162baa11fc23f08333db459e44178216090202ec05d0ef90fe63d7917687e70cd419983b087df02cc95743dd821604520a4c317079a052444683f903dd008e89c85ab0982008a1cac73d07132f0c59e84c91e2e41d408c8d0519ce0f0c07c804f20e102c617882f2814f1f8c3ef842b0e7a02c2048c5ab0b5e133c04880a6831702541e1415b8b3e12d425c818b1f7e404c8d9815b1a221f521bdc5a103173efc1bd818b082e20a4094437b9da638e41afc06b025106fe0df85a0840336342c941f183e2023430341f189920f7469586f703e106fe10081bf0b3d06ee1ca81ba8683121c03841699cea3cdc1af40cb8c9616ba036c06d064e16b42d284b701f24b9c065917d02d10cf608880c0861b1eb431c8dae857718ec157415b8e6a056a140c075031e083659e8fc30eba3d2a0adc0711bf616840c587d4825b30541bb812d1806103c62087e30c6a0ec4293859e825b30541bb87d5025a1f8c1408c4102b6466c703820d06ee1f54168837b057632ec8d982f3896a159a168c03917520fba0adc3770faa3b4c396815b07c6156c178845f163504b660a863506ee1f541d783b1025a14ac1bc85aa850330541bb83af0fc61f94620815b1da62cf48ac420d85f2117a0fac2fb076107ce204832906be0d6c1db8085204107c668d85aa838b4474072418d9e1234f407541838f1e1a9435187c6826317c4755405f85e21a8c388404d8d42369a010c0d11f39004e168805f02660e240ca838b0026073c40181c5061a40ba009c2d100be04cc074801301ca044c2f680170712065402680fb0042031418a8109071607d438e8dd312ca259c4578d2f1b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x740da801f803a0224012801d0226012400f80cf003a04d44c382ee803f0124012801d00a2007c09a4049803a03140128115011e081409980fb0f66004c07e813501660c5404c80cf009202e411283d9190a16644944049803a04cc01281350132033c00980c5022a023c1028113014e1eb431c857d0bd20bbc2648049183e043c2d8404989921a740c784390436134c38c84ef1d22234c2e584e51202012444182628133007407e808f022a031407d8051016a02e439f82d8804b0074089802501320f5400e80e185de033a04cc01d004a033c062801301fa038400e80fb026602e439f83150226042404780750d2202640e681850f5e10c479c8d3712e625d411488af113e1e346ca8ff7128e0dd408b40998f5a18e404c40e1804a032e0858034804b00740998113018a03ec084811f00a2023c07b801301fa0c540c880b900ea1cfc348802506ee1f146fd87ad0c720aac3ef814312e625c44ba85831a5e22d46aa8d95169207e47ac82a502920a740c24025848e300c00e808f01f6167c2d087d5094e056c38d8ced030a24745fa8f38803b032c012841f003a2f1c5188df9059609dc18482970ffa20f41a686730ca2453c09d8db90aae3e9412a85b4819700940a9801d0ffa28c412e80e901960eec0c480e10069032e012801d178e28c46fd82cb083e1ff40658ea10cca11348f84025803a00943fe876c804b06fc5768153037e007401d802502ae0f1c38d8ddb199e29ba0dfc1ed0039054e00e87fd02a61db40abc01d03da467a0a9c01d0ffa1db400e910d078e381c3fe824701961cd475083c91d36054a012c0250039015e1dc8da0808b0e8c1938157037d007600e804521a200740228ae921f6015c0e9c41f03a5015e00e8b07003a011402b805121a1015e00e8a5d003a011402b41e78b0e08b20eeccd7149d04b679e8382814f05441c0837080530a341e6840c803b007401480a704662c02053c01d160200740538029803a0114843401d80520074096829700863c5c100412d83ba2bb4022801d00520a5c0fc81dd0472063c0278327010a04b486481eb1bb602341218ab103e2079c0ce424388563cf49158973115e1ac4253855283e3007411c81eb011a013c01483a3052e0c9c20f8045042a17444bf82c7023206a404a84cb1bda44da0f5c01d00520a5c0f8824303d64b0479e9113167907c600e8239009e00a414b9107083e011410a806f058e06a4268803523da12d40f8423983ba0074014841f04fa0a5c107841f2132441c19382390f22381c39a86a713ca3d9a13ec6f70139077601481dd0467007414b9107064e107c0228657074e2d1c7698043010a022c108854f0a5244aa045c08501160854351806f0e2e0eec178420185ea1054506415782ae3cf45e441dd803a00a402281dc81e7107c07983771da5077601a81d5852e441c12390f3019106fe1d1832702ae3cf40d491dd2085055e34e8085202e0804749412d887e32ea014c029003a01140ab812d156200a44c3801c825b00a400e8045025a055e1ea80b2825b04b4022801d0052261c11a412d80a200a60228029006904a691d8a86824b292c1ce8a7c803f256c7df801e805300a402281d480530114119801d005206c407bc1251fce3cf409484c500d6223c844402981ee00a4022812d01664aaa096c0f7164625345fa812d08560074092c3ab25ce2ec41af888e81ef00a4620801d06c601144d28a4f15562a04059839d00022c8c4a78c6719d203dc0138ade81ef2c8c4a68bf5105e25545b7894f18c21bac7fb869117f23214056832b086a08b438f8d408053011400e895b1f7e08cc00fc32f12b610fc2078b75197e37ec76985a5096a055a00ec01d000e007c5808045003e2b8c014801c803f007400380f71532007c55684310f5e011400e801301662fe421040f7803a001c00f801d023a01140098de51646253c4a68bf5169a049407b90c919aa18e40df914904a2077454e41bf86ee06fa07bc045003a047400f80131bca2c8c4a7894d17ea2d3409280f70d3603dc022801f04fa02cc11a427d808a007c0098b23003a04746f2894f129a2fd45a6812501ee09f412881dd0f5e08d20eecb23129e25345a68bf5116a263c33d8597055e0a34431887903ba08d213ec94d17ea30542db8cfe824b2a5c47d8aab0b2e10c40058b3e81ef014400e401f803e2c0400e8007003e0074053c04515c600a60288e40803f007c576801f003a047402280a7000e2b848ce86eb0026436c4a68bf5081e0f2c53780f706ee1f5438d8a9d150e333c3c0898f005103de00986eb0f5a2a1c73280291539029e00e8007003e00740098045164625345fa8ae101ee029c2078377025a1f542158e0705a2167c6da84b5236648a207bcb23129a2fd4570810b06a1007e00e8007003e00740228add00a24c22053c5b708ed007e00e8125014e00740228b23129a2fd413e801f0666011402891f4803f103c5eb82ed0ed22d1c042831101ee4084215845f003e305420e90168667011400e80a704fa2c8c4a783cb023a0e441ab83df06e20ccc3c185b708b229f2199cb23129a2fd44c785b706650dc65a3869d217e0a241b8837d00e10f7e20783de87231bac1e5811d0f5a39942db8051066729940148a7c84fb2c8c4a68bf5129e319c37583cb023a1ecc54b89a511f629a40038a81062a) (ReplayFast.packedGroup 6 0x20402880fd062a392c06a4051802e007400280e5011e031407d871d005e033c08985f90f76259404080d7008a014408a4045913e22bc102804500f900be017800500a60014009805100260e2c0628115026a0e6419e8c3e805f00140178053977e0222017c005005e10dc04440518756014c044402f803a005c0288971127a22a40028133011e039407d871d019e0314084805512ca22bc47a8081005e03f418a859701ab19ec04c805d03d20b0c30084ad0b0203542cd402f803a001404780c5019e03ec072871d005e05f406680d9109e030206bc01d01ca1c74062840301b618b40be884d022901f61028f5722ba0a6202ac01d002e04cc07281091f2a015403e80fd01230c542cb867b00b90206200820716a901f600b88b70e8607a202ec017055e0f9462f8d1c80ab00740729205005e0612028c01d000a04cc04780e501f61c7406780c5184603447db8185005e022419a8091016900be6d18088800b00740028051005e2af453e8abf15922b1426d8d7b0e3a03a466785ed14ca012c01a83d5002500be002911900a200147c0802f00aa004c1d485b707aa077202ac01d00ba03a4520405180aa29f4028801d002e01545648abf14fa2b1411d899d000a2af40258b230bfa17b42ff894f12aa25340748c2301a222145fa8b4d159622dc11a898f03d22b0c23b8da3152600f472582ae80ab001488c80051f0203cc02a405d8be2012c85c4055805e00147c080350b6e042c06b402f803a0a54002c01d000a29f455f8ac9158a1c7401784db1af6333c5328477154e03444a78b23002a004a017c005157e29f4562823b005e01460098125021a0ea2017c01d002e2b2453e871d133a19a40258b23129e25544a68c6118462394068888517ea22dc3de8aa71586100c23b8bbf14ca2fb456582ff199e0b8c18581e902721e1c3c4869307ce39941578ccd034e13d405786430ba5001600e8017000a03a4401802f15e60d3403a80510026421402a8ddb221e04c2028c01d002e2bcc07485f11abe3004717402f803a0014401803b005e01441c5801307520e748428019089629540e79195214211fc18786550fea10a4344876280a300bc03a80051006012400b80e90be2012c2be85bb14ae1e5c4a7909508b50126600801e805f0d34002c01d002e001403a80e70cd201243cb802f129e25544a689a915e62bbc57a8aeb184636545b78bf501a23e5409087431fb62fe40f487df034a2314028843b07660efc86386c30efa0adc112807c80a3005c0408f4f00b9012600e800501ce004c1d4839d07aa3692017c01d00ea1e5c4a78c6118de00bc06885bb18da36944c3894300a2005c18a8797129e308c7ca88b7129a2d345fa895516de36540248e1f1e66041c57c871d0e8607a422b83e50ef1041e00b82dc805f007400b80750f2e253c6308c6f129a2fd44aa8b6f18ce1d045858b1315fa42ac3f0879d0fbe1a447fb808b034a1524213802f128e1282002c01d01ce03cc0028af315de2bd40838a9922e6026408787970b760de40c7410f803a005c57989a9129e25346118bf5169a04843a18f8f1c3e07a486383e50fbe190401241078d6a0d8c2dd886481e70e2c00983a9073a1f2411e80530d421a7c14f8a54800b039c2dd80250afa03cc00285f1009626d420b804914e1001600b801d137a08645858b131546296c3cb83150216253c4aa894d10de29d48c980c718c2319c44289791032069c8ae80db000903ce00e820b03be443c0c78b010f2e253c6308d810b2a012c58240e7803a3a54547801d151a039c00985bb148a261c1ea8ee314f5039e00e8a83151a2a2402585f10049037652789871555035e4d2804914d1029e00b8349191a1f0204cc0170806180c06d828e812710041038c9a8117005c3a592da80ab007401d9173062e0064556405195fe1a4400b89c10f2e253c6308c2301a2214494488b71f2a2ae409c837511da0c5418d8aa505320d1467b86b08093005c377820501ce253c6308c2318ce214445b8f9505fe457409c829904b500f600b80bb01262982012c3351679007e00e8b04802f005c00ec051004a01540538049003a044c09981d30182007c31c80f306ee168200fc02500aa029c024801d0266035c0c2801f01fa31cc4b98d33013200f408a83931fc63eca02fc1fd04bd015600e80cf0226026408a801f01fa0424012841f011e012407d818f02d604cc04580dd030a1ebc087805f020e015405c41078e7e15ca02fc41f02d604cc04c818f01f6045407e878700aa02e439f8d311e71015622880990d3a019c17683b90f221f14784832d020e017c26f8055183d043e3d785e90afa18e47638c7312e225d44728d9513c217340a6814b06d20f9c1f2848b0ef20c041a9408b8092009404c8329021e11440a8837b0f8a06f41c083b90ed208440458cac821f009400e804902260264087803505da2f5c3b48b470776426c045410f883e05ac09986390f5a033c2f4832903e632b40a283b9024e0d9c472842b0e9903de003803481c300d47888b2902220eb42a140458d2a1aba00fc01d003e02246b887fd08961fc42b181130132382c8868d150566038200fc01d0112007c04c8297083e01140ea82010069029e00e841f02d5026600e80890132029c0ea826a814f0264028804300690266012805191a2012600e8088804b)) (q (ReplayFast.packedGroup 6 0x53c3cb894f1846048463080c70e3a012c77e87bd02aa143c28d82ff17ca298c39e80552366032e4f8873b05f6117c91440c1803a005c0a78797129e308c0908c61000a162488791230a42397c0aa851f1b5102f600f8091032200748a58053003e0014058909681230094029c00f006200142c48053017a0304048819115d9024600b86eb0e3a012c59180a30bda17d44a78955129a26946118d9517ea2d340908f4703d221340488a968183005c0a78797129e308c72981210182005c3cb8957122625345fa894f014626a456e81e90bda18e4186904507ca1dac0cc40c19ba601fa05ec01d00a6003c0028af304322b9c591830d129a1cf45fa8b050562007400b869d15ce18e48a5923d167a2f0c1c481b7031609e205dcab1109a2a72051c0170e4617cc6af407b9eda16aa039c61f04a646cc7b6801b00f616ba029c0050b1200c4007866900e601fc02986f708662bb203fc6eb00fd01ce00e80530dee10cc58240538cd2003c01880050b12053c063805300fe29ac00b8aad13521e5c4a78c230242394c4a68b4d17ea25546ca8e650cd22bb40398d5f0be607a4474856f17ca0f9470f820b153101ce00b869d13521c6c3918d8f027207a4474856f1de20a2c0c98e1f183e006c54c8d8300e613e4932407f802e1e5c4a78c230242394c4aa8d9518c2399438e804b1dfa17cc11181e903de226447488d50ade35f468e877f040a0af2029c01d002e2bcc007814f0f2e253c630803114ea2c148c988e518ce031c002807f05523d5c05187870f12129c0d380cd02ee169c2f38fdf0556101c02988bb0a262184235407f803a26f438f8471062a082c551400f801e2c3202dc28919c900f63c4803c801f016c0078025013100de00b8431143a311c18f803680b72bbc00e8017001e00c435a80050b12016c0c78b0b136a457c5388ae30f2e08144a78955129a3184611888517ea22dc05782e905c62c0409c81ef1266235403f828b0c7a1f7c39e80bd0e3635f2057c01725ba0bfc534405b803a005c002800f05fa19a40188589031e2c2c4da915f14e21e5c102894f18c2308c63388b705fe2c0402a871b1a3201141854055817a363c60f835502c1003e5778b0d00aa003c02d80998216421a02dc05b0f2d01560288031129e308c007805515c62e1c0c88e2e80fb38bc12c405580aa016e21b8b0080ab005c4a78c23116e394c4a68b4d17ea03446338c6100562acc580884d153e02ec70f914100aa1eec2f981e9055e19046d7873d047d015600b871b0e4e363c0f4801b1eda0abc2d585af0c82133c91e8fa2801f2bbc0078b0c807b129c41181a6801f00c4002803d00a2063c35a858914e2005c6af85f50f2e253c6308efd0be6308c45b81ef11aa088c44c887b027207a44a68b4d17ea255444288e518ce0814667800f05c61e1c1f38e1f17a20abc057864110be36ba029c01d02ee26f411188c10002101a01ec0310d6a00142c4818f0f2e014c4a78955129a3184633888517ea2d340158051007a29c400b87290f2e253c6118e530e4e088c44c830503de235443d81e9129a2d345fa8955110a3184102800f04be37a470f821d0f720abc1e6864107a5014e00b836300621ad400285890f2e253c4aa894d18c2308c633888517ea00ac0288e530e521c9c11181ef10f6226446a8a71001f0814171830504be08c400786950671014600e8b0a808b05e40bd834e8063007435a80050b122a344c88a83151e011453c803104a22a2400b805500961c74591894f18461ef40bd894d17ea3e3c5a689551b2a22d463086eb00a217f4725805300ba0ae44678d7c80ab005c025871d1646253c61187bd02f61bac73285f300a6005c02585f3164625345fa8f8f169a25546ca894f11ca1c7437582b9056a341c3bc87870f121a4c2cb805d051a237c1b4887909ea40c41b783730fba3b6a029c0170f2e25345a68bf5129e31840f4842510ee0c742188a1d1e660c7c1174031808a29e454180050b122a2400b801d151a012c52f8495129e308c38e87bd02f626445478031129a2fd47c78b4d12aa365445a8c610dde014433485fd131e392c059828d084a235415c8d7c80a3005c0bd871d005e1e2434a859700ba218c44588bd11de181402d8291080a10c41568fb2808b2a240028a83150e0074546804b0bce09845c54031802e012c38e8b23129e308c3de817b0dd639941ed8dd30be6109459189551b2a253c63086eb060221ac3bf402f82f61abc85282b90615001600e8005011e031407d802f026e01d40188013003a005c1c580e5019e03a42f8808f01721c743dd8965115e32f408a844b07aa4b9c01a84c120dd00c607d801d002e039406780e90be202e4348871d018a343c3dd8965115e310c65e81cb022a05f4018801d002e039407e8315026100c600e83ab0032391c84f80351d423c42017c005019e00bc0898031002616e478b80c0806300140178113019e023c07d80c50b72030401880450216063a022c017003a039407e83150132030438e81130bf21eec4b28081008a0f72018c017003a00140178113019e023c07280fb0e3a17e43dd8965018a01442dc80c101ae00c408a818f01020112018c6f70061014601780510196063a028c01d002e0014099808f01ca03ec38e802f019e044c2fc87bb12be2fd44b38d9512ca23d445780c50212) (ReplayFast.packedGroup 6 0x12454f878b079a07fc1148b4906de0794172829280f70cbc08d873d2272104c6e240698b3e168c2f380cd014d00b600e80170002003c07180751c763a543cb894f129a308c5fa8b4d005a2bf457c805301a222dc174871d0096374c4c78c6d0f7a179c1fa8af70202005c04a82d5054632ac13d8e1f153500b600e80170002038c00780750f2e25345fa895516de022c34880ad129e3a5471d8069201236bc3f0879d0c7e093446d802d0796128418a928711d900b600b801d0002003c03a879712aa2dbc4a68bf501c61a44056808b1c7600142c48e9500d240246d7863f04960c3458581ad0fc243bc6368251005a10c40f34069802e007407180750f2e25345fa895516de253c6308c6f169a308c71d80d1116e0ba43ba8c6d020e387c4a18987210d018e727822b0301014e00b87270bfa357a017c0170b0617b427a85ce805b005c00e8afd0dc21e5c4a78c610d223b3c4768ab7062a2a8c1d5843f25ce391c04d8c3f04360464855801b0e7a2c1414184a71aea2cb2000c005001e000401d802d0dc219a42c48803005e194441080d30dc231840688c6f15661b8402d4049802e116c38e8922805f0124000402d98022bda000c01d0cd2003c0028589000200b403a8e950f2e253c6308c6f005e016c0298b0c80b7005c3488797129e308c45b8c610e3a012c4918c430f7a42940ff817b00d20552029c01d005e01d43cb894f01a231b44a68b4d17ea25545b787751602014c17e833502020ec4151844105e20bac02ad1b31e51014e00b801d00ea03446368c23116e31846378e5300a6041a017c017003a162433480750f2e253c6308c6f01a231b461188b7129a2fd44aa8d9504a22be457f8af70e3a012c3de817b00aa0c2c01784b10a1e1a3c68e877f0e7a037c4f8889305e20bec1f3845f1d5202aa02ac017003a2be402580750f2e253c611871d0f7a05ec57f80d118da22dc6308c6f129a2d345fa89551b2a0944051822303d2226406f877907ca014e0c986431c3e0a844a191a7050d011600b87290f7a0ae43574039802e1b843cb894d17ea25545b7894f00720ffc42c4039802e308c1fe86e10d2202b494a849706562772018c32f050a01ea016c00f003a005c57e86e10f2e2c4c4aa8b6f16161d041ae895c800300b4000800f0062057c4a78c6115fe29dc1028c43161900c60028589001e19a47b58001005a057c4a78c611846319c63780310eea29c41028fb1094e25345a68bf512aa2dbc01c82fd0b3d00e600b801d000a1dd45388c61040a3ec42538691199e1c6c0688c6d184622dc7b58c6f1ca6041c0c98e1f0c86250c1508217050e2f8488b4031802e22dc57c8a6d0096081417f804500fe0c2a016c01d001e3a52000c01d002e003c57e8691162629d45468f6b02be25544a68b6f17ea022c0568b0b00021d045fc8c3b1b5e0694250402b862a2f440bb8346801f003c01687510562007400b802b001e00b457780e915e600c456e85ed0076053c5358d5f038e1c6c01c8aac806300ac007802d0ea200c421687968063007457987510076253c06881b9155900b6576802b802e003c01d80e90fb21ad4002858900621bac591894f12aa25346308c2318ce36545a6802b005a1c7405181211ba6394c0f788d5069a3d1c02a8251109a014c54b405580aa29a2016c00f005a03bc00f402d803a00c43758b23129e3184007803b000a29d401682a91eae1e242538b7b034d00f65e183d7087100b600e8b050ea21a7438d871307a200b2018c03d0062026201ec18f00620144007803b01d21e5c4a78c2301a22acc5718b8716021c6c01ccd8f1d42020a018c00f177e2c02007c01d002e1ad40028031001e00e45898af50dd61c740258b23129e25544a68c61184603446ca8b4d02421ef455c8403007a146c28f82ff214a34743bf86b314ee1e2416d8063109a0c0c552889306de02a446181a1087900f600b801d16262c8c4a780d11572308c090894d169a25546ca8c6113821bac02585e70e3a1ad401e8a77109a2a94029c31500a619e43bc4053844624dc727845719521d3a01ecf57007a333a01cc0050062003c02980bd007202440c8858915da007400b910f04a21bac0258b2300b617f44a78955129a17fc6308c2301a236545fa8e5f0242088c0f4889901be1dfc33683e10175016e00e8017221e0944375804b1646253c4aa894d18c2308c0688d9517ea2d3472f8121224600bc0aa87890a3634743bf80bb0e8e1d1406f8597014100e600b80bd00a6003c0188005029e031c3cb894f129a308c5fa8121007203040578add155a0ba44c7801715ba1e5c4a68bf5129e308c05891b314423a3c3f1923d08560e841f683f5184e1ef42fe871b218e064c02d40af802e030401c8031001e02f40a78797129e308c0908c61018e014c38e80af1dfa1ef420181ef11aa1e5c4a78c61184602bc0028589016235f484b8f788183007400b80390062003c05e814f0f2e253c611812118c200142c4910f15c2148472f82e90bfa07bc46a8aed0f2e253c6308a6f00ab08146be4039803a02f40028053001e00c42c4866905fa030434e805505e206ec1d8803906aa307c00d87110e322eec15186c480ab005c00e869d0cd2053c3cb894f18460484063805513522ab41c791b3183e016c38d8d5f0f7a055428780ca80ab005c00e869d0cd2))) (q (q (ReplayFast.packedGroup 6 0x5401d80e6802b000400a83a90002004c21f80c302c24ba43278e24802b000400980c301960ea45a7839d002a2972065c0dd00020e741cd80cb0026030c39f86e506c60474068892912e2026c5fd82b70c6a190c2d584bd020104760d78ab0820f0cd478840dd81ba0002080c6c30d7a078411640dd8752004c06180930831034e40184451cad032e061800115120e740518a568187032c0a880cb01a6030c00040d38196034c0d8800081a7034c22580cb25d20cc401a40d38196082407180cb00020e745e640cb8196034c0ca800081a7034c06bc44b075a06ca069c0cb0166034c1d492b281a7032c059811d01ba261c07180cb01660d8c91c910914c61b9c39f813701ae10ac1e7863f14120b5425040cb87aa004c00040c7955a461c55540aba4de087c06240a380262d3c1d440938982131479e92e88103308c4c48147020d00862db807c801b0c5438e920501a20fa4010800d086225944b882df0e8a056c7184031806210fc0b084cb25d101a621f8d5880bb00040448005007a000409980c5011e02440848069012603ec06d9141004a02041e5845f00e604541028c9b07ea2dd46d180fd062a05340518403005a25944b3895f115e227c6998d9517ea232c3578f57069602f43c3805d10c607a428980ca81470f2c01285e70be617d4111813903de224414980a307ce455405540a3862a08143578121124a0f3410e884480e7450437b8072810303ec09980c50122061409a9205004e257c0cd80fc80d3000404780910e3a03ea020c643035500f601b8281000202240008005011e031401b80fb0082044c05c87510122023c07d80e91ba6259469983d1007a03f2020c11301d202442f6871d1ba6259445789671b2a257c3488489188633b465e8d2f209a045425381ff010225a448988b31a6604242a8813f00d2100c1fd833f02460614063873d02c216142c183cd0fee03f402081ef0c6a065c7ba406981d2024408480a3030a02442a8816101fa0c5403440a3862e031c1e682e7111a034a01bc00101b600dc0b5818e806f000404780db018a05b40448091026603ec38e8115040a326c201840107ea044c01b8185012e0424080896512ce257c6998d9517ea05bc07e80a306a61cf401e416f887e0cbc4c3907907d6258415f848082031a745c381010546093c17891b482db036c0b5c1910111040668c8b870bce040201bc09101f648140688be312ca22a44b88115115e077c09980910eea1c7407e8147105e00da0b0c32f20160a1494d4017802e0c620aec0170645056e00b819e803b00740e24157803a0f120a9c01d18d9054600e82488033007400c400b802e002a0a6c0170441052600e8bba828b005c2914143802e148209dc0171abd038e00e80e2826f005c5fc4131803a18ca093c0171e6500ce00b8032815b005c0564125803a1d02090c01713f1047e00e8da48237005c8c04117802e27d2087c017134d03d600b8c2681e7007492040ef803a250a073c01d1d29039600e8d7a81bf007471d40db803a04da06cc01d221d035e00b8dae81ab00748de40d3802e2102066c0172245032e00b846a818f005c73040c1802e343a05ec0170b2d02ee00b8c46815f005c3c640a9802e21ba053c01711d9028e00b8e4a814300744de409b802e1f7a04cc0170fc1025e00e80f4812b00745514091803a0392045c01d151901fe00e8a5a80fb0074564407b803a2bf202dc01d15cd016600e8b1280ab00745794049803a1cc2016c0170f7500ae00b87bc8047007453a4003803a2ada000c01d005600045798a83001e2bac5778b27129e034455684450ce6007400b800115e62bbc0078075005603a45418aeb164e253c61180d1155a2b7400185ed0e3638bc613844507ea2dd42a8802d1ffa008a016cb8d02ba3122015c0011506003c0028017003a2bac577807515ea3f6c0158add17f22bcc593894d17ea1f7c0d2863515da10ac4a780d1155a308c090895516de00b40518e531cca431c1708336805b0bf4183816105e20bac15180548057007400b8bf915e62c9c4a68bf50fbe06944a78c23024225545b78d9513520db4174826d218e07bc17088d904cd000e00e8af3170e2b72000c01d001e000401680e900062bf456f85ed00962be2001c01d00920004573800f005a00ec002801d002e1624074801f0dc21e5c4a78c6116163fdc63788b518ce1a4403d805900562adc18b8ce911da27d400181488057007400b80e90bde01643708797129e31847fb8957122625545b788e518ce1a4402d8aa3062a0f0401588ed13ea07fc2c283cd05ee238415d807d03b605bc0ba809718ee19d203ec0170bde01640b9816d0cea377c04b407b803a005c3708797129e31845858ff718de25545b78d950d2203a42c4801f00f60c5c476858500fe15b438f848900f901fe00b86e10f2e253c18b89f50d2223b46308ff7116a07bc0a488d503fe0ce203dc01d002e2adc6308ff70d221b84074805b15460c541e088ed0b0a01ec2b6871f00fb333c16188270efd01ee18a869103de088c1e6889103fe0daa02dcde10dc201ec2378271187d0126370800f00021e5c4a78c6118de00b401d80e9000a162403e804900b62b8a024c017007603a43708797129e308c729869118c20114068894d169a25545b785ed00a6374c90587bf03de088c1fa889100f6) (ReplayFast.packedGroup 6 0x54400d8035000a01d43cb894f18c2002c56f8ae300962b72005cc611846002c07485ed17d2050c1fa800101d201940b487911cf6060c04380c9076e168c10a84b900d6055a005c00100422b7c571800b15b9008600680e9008e2e1a00dc0050002035c004401780860002009c99507b62a7a007cb350001002e38e8c4300ee00aa002c00f000a002c03d800300b2015402d807d012a1a443708669063a1e5c4a7894d014e15f4009400f800a002c0078abf000216ec0038a50802710c418e8bf5169a004c639400f803619a4005801715fe2b2c4e0800e802f0014005801700022b042dd800714a5004e09380bb0025005e00d8669000a002c34886e10eea1e5c4a78955129a31845b78bf5169a31bc28a80ad004200e40148017086203ba014ca9319fe0c7405e8032804300140058001154e16ec0038a4880370004002800b01ed004e05e840c800b0014000805500f61b843cb894d17ea016409290ab0132086c21592c0800b0004002866900ea004c5758af5155a26a43cb8955129a2dbc5fa8bfb15de3f6c1ed8137013610ac21a92c1081a086c0874013800a01d400d8aaf15fe26b43cb8af907b6004a00dc0050cd2002c3708797129e3184637801b1596003e55c8c070d221b843cb894f18c24a2409d85f1001d006e3708797129e3184637800500161dd40a98039020e0902009c0011ab6476c20c400f8dc21e5c4a78c610d22308c022894d027600ac80083ff02aa12ac09c858f02b9001600580050016446c00590d1001e3dac0af894f18c231bc4a6895516de002c11a92a118460ff45fa807301023caa007c07500164344005911b001608d43cb894f18c231bc9508001064e0a1401c80128017006c7b5800b00aa1e5c4a68bf512aa2dbc02c807b024a3224942809a8017006c7b58797129e25544a68c61110a2dbc5a68c6f0052002c57f8aa515722bd453b81e300960c74348822512de2ddc03183731a4a029c217854b092602dc208828d00be0b02005c02900363dac3cb894f18c231bc4a68b4d17ea0084029815307b6003c0058a9b013e0c7459f8641024e0762029c001129e31847b582fd066a16842cf84a7011605041d79221010e4c0c893821105361a947d6402980363dac3cb894f18c201b4010802900363dac3cb894f18c231bc0a983db15f23dac3cb894f18c231bc1ed803915dd00ee037812a80530bf402985a08037008402e807b00b2015434886e1000602843348797129e25544a68b6f17ea2d345fd80ad0036025418e8c73143a02f405382290051006e00083270382024c142801b21c600ec00f40938002084c1078fdf0681017603a8797129e318402e806d95fe2bd4586804b80961c742f381fa80bb1e5c4a78c6118de25345a68bf500da054c02e80930017003c01c82b715321dcc18e8431143a002c08b80fe8127066c54d406d8042017400dc001074a356c19382850a1a3db400d861b00da16ac2ba84cb2276063202ec02100ea1e5c4a78c6105fa167c253805d011738bc6ed90b680bb000417e8335060e0504178817080a70cd46ad9127075d0086010805b00ba3dac029808b02a5014e7b5815f129e3184637894d169a25545b78c2302a6024c57f8aa515d20c8453b81e30d220c74029898912de34945bb81e90a960fda049cf6b02be253c6308c6f129a2d345fa895516de024c5758a6b1b622a62049cc2307fa024c56f8a9b013e014c4c48147063a049c31e84b28127308c1fe808114d236c454b405b80f6000c02c805500b6025406a86e10f2e253c4a68bf5169a02640a385bd00150176010815300ba01d4045c797129a2fd40458af515ba3f8454c408b8f2e253c6308c6f129a2fd4071803915be18e404f405d800200841328041871a3152010c02100f6015402d86e1008201742de807e80e700043708797129a2fd419390ab0132086c215819c8083007c0008059064e1434142803b024a0c3201dc38d044e0502010c02102be253c4a68bf512aa2dbc01d804080bb0004100888080773dac6308c6f007600f60008327007901060008327156200f67f38e7501d644f201dcddb15da308c6308af7160e2b8402280808043000402183a5064e14347528093004212e42d885ab0b3e04641e185551d36179c27284e300ea025c13f8cc501e900860008327050a004e04982270b55003619d8000800b008402d4001800a00ec1a6800102660034009803b000a0e2c06280912282356c79e838300361e3c19786d1048a0614267838701a216ac4b8811a80770004002800d0026036c84f8088800b001400680130002077c78b80ab022900160008113012200ec07485ed017203ec04780750d2203042538001018a023c07d80e9012202e44d18205022a0014006801307aa0034009844b07160b24973403788162ed2006c03d000200346008088801b000404480010212024407d805d029e00dc099803b018a077c07e8669011e003403981848077000406d4015816a007a007c4350081000600a80010716004c0078f170361003e00a800f047a450479e83830f1e2f3a007c015001e00541e8803a801f004c007403b807602cc000801307524acc0d8403b802a0004009810d004e04a200ac015011600ec03f839d0001028e2dd807c8077005404580c30146000200ac015018600040098a8507520e745a78a52802b)) (q (ReplayFast.packedGroup 6 0xc00380190016005200cc0270005004e001801301a6001a009c00100aa01ec3488051000604940038027004600c461d8094801700c40014007800200140a840018016001401d8007003238bc00580050006003c0188ea30276179c00085a0800f002c001800f0012001c02b8035007e004c02184b7099e12942948064804f003c02b80350c36019200dc00d00050066001800b001b003c5c5400b805e0034001800b003203a471780051d4605142f680d315c10036005800d000600140078009008e11148a1803716ea0182006c02f0016000c0078009088a2dd401b821500d5002e01780030796009c7178ddb15da002c00d814502be05ec4a78c61184631bc02290a50019002e002800b0091009e002811f004e00bc001803100060024002811f001e16f406f803d025600dc14e845f07e217146504031801201a4042804a805f00bc0188003000a003c0048007008e450c009403388820a8c0294031800600bc23b80050b762f3452e402f800600c4007879101d200240038057005e011c03386a702c6059a018c033000a000c0078057006a00c402f805a8063013421f803104d2017202dc13b0bce0192018c009087e00c402d40339c5e000c00787910d461a94031803300c10006192800080d705a4000406783060002032c4870001018e79b800080c3068c000405da582000202dc1870001015e2a3800080a70c44000404d83ae0002025c58b0001011e60d8000808703ac00040419e12000201fcc2b000100f60e08000807702fc00040358a1a0002019ccf3000100360068424805f3a94000402d991e0002010c3a30001007e1938000802f0d64000401386b60002007c329000100262048000800f0edc00040058006005c00f8001077210240748c1b088a0c4404282bf06c211ec07681c30625000e0008005001e000c0038ea30896013c1c5800910060d3416282d7011a11f4812857923b613aa004c0010006003c00380051d46323c027838b0232476c2a88059011a4762003c001000e0022007c001000a03a4001800f002e016c00980470be215f40209169004209bc38e802d017e16ec4b28c011bb6291c18e80ae8043005c01a8013800a0834007800300ea004c025826f22d2001489a80010006003c02d871d0d2201042c4800501d200fc2f68dd3018225944b3895f0b7a34bc26e8d950912232c00e8a47209a04c418e850f0152160c25788cd119e333414582bb029600ba009c00101e20014001838b1efa2c7c01985331e12409412b8499027a072402b8eaf04ea113423d400f800200141938b99191e000c1c5844b176201e2003c00113d2001600080050026000c0038049017e002a003c001000e003c0028035003f00040038c99098a2ca2002c0130006007c75180490716002c002914100b1002e0298bcd073e04ba002c03d009a3a8c02980490716421c002800b0eea1c7452983951029007e87c80008027000401d80130042007c01d800100ba0074166861b0a190086000803b004202fc007801e80830104001403b800200ec001804300bd01761de80008077007c007811f0042009e2dd80e480430004001801f064e0e2c752803b0a19007e000801f00ba03dc00086f7003a0a9c695852d0a19007e02e80e3000241642158765047a009c01086f7098e03641fa86d90e7a0264082801e80bf03bc1cb811e80bb005c06f85bd023d016e04a839700fd016600083270259014e011839f00fd0136535839f14a1012e52983971535012653b839f14b9011e5498397149501065248397152100fe54b8397149d00f6534839f149d00ce000850d1efa14cc58f402980024a6c139401d80ca0002005c39f0b7a29a2002c001064e038487c80411d4a40948718071058e06a417c8e348007002c02a805116462534002801d07a2002c00284c9169a000c04a801f0ea210e410d87d314590076005805100b2000c0028055164625345fa8b4d003a025459f8a1d0066007a00ec00b000a00a400f807d04160072014c0050052002c015801e8053002c0288055164625345a68bf500b2000c002801f0052025459f8a1d00671cf422740298016000c002801f0072052400083a3004e0c9c264802500523c5c0198103012e0dfc0e88245007d00ce2648365068500a6030822700020e8c1938385182216d42248ef48027042c05f400b8002001400983d1001202fc000800500260f440048029031e1e5c4a78c230002019447c80871716002a014c013041a0012009c0010026001402482030012019a009c001000a00a400980be80431bdc01040138026001471780330002019419285a10b46179c299813b0a1a063a019c001064e41d43c84013800200a400280bf007a00cc0148005008e013c0c780130002132459e8bc31f5e361c7b68653038204ac6cf83b50eaa3ac2009c797129e308c4a680e3018e066c00940478002001437b804700963c240e0812b09860bcc737809308360c3c38682d28097000437b83b70d3a1434752861b097215e424380930a7208dc0fb804c808f0644002403d800200a400280bf0002001434e80b1249500ce0008005005200cc05f403980020e8c1938289025900ce002869d0f9200f2015cbc30416046460f8388805300040038f170009008604e80008017179c0a14005800a44d4005401b8f2e3094066400b8036) (ReplayFast.packedGroup 4 0x38005001a0044000800f000a005434e8009006611140418c0516ea09e2000c011000a2efc005800300220004002808f0e3a03a40898015001a05fc00980cf0afa1d4434e84c908722f7c26984ef0e2605640a4852b0c6a01c45b99069059e113423480a5002d004e00880050d3a004c006c3d100210016002800d002100160058001000600440998019019e023c38e801b1f6e257c5fa8185000a03f45108c72800b0044000800b000a000c067808f002a045410581130c72059200dc00100320614099800b0006004400080cf011e1c7401284c9022638344af8bf5003603f46b68c7280370044010803900b203cc17c81f48033006400d80110d3a004a00dc02b0021006600880b100822e2a00acb43002300040088088802700743c84011800202e40478075002a004c00280030016000434880fd01d2300408985ed0022030406784a7003a168c73a8062802b002c0008003002603a484f81130bda112c01680b9011e01d434880c1094e005404681110232013c89c87f70b5213a200ac00b0006000403a808f002603a484f81130bda02e434880c1094e00b42258021003e2e645d880f9050600a2009c00101b5002e00080fa800f0004044400580020422001c0910003000448c801b00ea0006000800500fe028c0098001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h96 h100 h105 h107 h114 h120 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z3297 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z3976,Z856,Z856⟩,Z1499,Z2346⟩,⟨⟨(R u7 Z297 7),Z3509,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z4055,Z998,Z998⟩,(R u96 Z1637 96),Z2475⟩,⟨⟨Z480,Z3737,Z480,Z480⟩,⟨Z1176,(R (R Z4158 u53 53) u120 120),Z1176,Z1176⟩,Z1889,Z2730⟩,⟨⟨(R u70 Z667 70),Z3898,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1370 u123 123),(R u57 Z2074 57),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z3998,Z903,Z903⟩,(R u96 Z1522 96),Z2369⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3568,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z4074,Z1043,Z1043⟩,(R u65 Z1682 65),(R u121 Z2529 121)⟩,⟨⟨(R u44 Z531 44),Z3778,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u57 Z1232 57),(R u6 Z1924 6),Z2766⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1398 u32 32),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4014,Z937,Z937⟩,(R u96 Z1562 96),Z2396⟩,⟨⟨(R u65 Z399 65),Z3603,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4117,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 (R u100 Z1774 100) 107),(R Z2618 u59 59)⟩,⟨⟨(R Z578 u108 108),Z3829,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1280,(R u7 Z1967 7),Z2812⟩,⟨⟨(R u96 Z768 96),Z3937,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1417,(R u44 (R (R Z2247 u36 36) u43 43) 44),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3441,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z974,Z4033,Z974,Z974⟩,(R u96 Z1614 96),Z2424⟩,⟨⟨Z448,Z3665,Z448,Z448⟩,⟨(R u7 Z1127 7),(R Z4142 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1844 100),Z2649⟩,⟨⟨Z622,Z3874,Z622,Z622⟩,(R Z1321 u122 122),(R u71 Z2003 71),(R Z2854 u120 120)⟩,⟨⟨(R u1 Z808 1),Z3958,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1462,(R Z2326 u125 125),(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u96 Z3306 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,Z3980,Z866,Z866⟩,(R u96 Z1508 96),Z2356⟩,⟨⟨(R u71 Z303 71),Z3517,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,(R Z4059 u120 120),Z1002,Z1002⟩,(R u1 Z1644 1),Z2485⟩,⟨⟨Z503,Z3749,Z503,Z503⟩,⟨Z1190,(R Z4162 u120 120),Z1190,Z1190⟩,(R Z1900 u69 69),Z2738⟩,⟨⟨(R u70 Z674 70),Z3903,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1374 u123 123),Z2117,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3341,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,(R Z4002 u114 114),Z913,Z913⟩,Z1532,Z2376⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3574,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1699,Z2542⟩,⟨⟨(R u44 Z543 44),Z3786,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u121 Z1249 121),(R u70 Z1940 70),Z2771⟩,⟨⟨(R u71 Z717 71),(R Z3925 u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1405,(R u107 Z2214 107),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨Z947,Z4018,Z947,Z947⟩,(R u96 Z1566 96),Z2410⟩,⟨⟨(R u65 Z411 65),Z3613,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z4121,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u107 (R u100 Z1780 100) 107),Z2624⟩,⟨⟨Z590,Z3837,Z590,Z590⟩,(R Z1292 u58 58),(R u7 Z1976 7),Z2823⟩,⟨⟨(R u96 Z777 96),Z3942,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1421,Z2289,Z3200⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3469,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z4040,Z978,Z978⟩,(R u96 Z1620 96),Z2435⟩,⟨⟨Z454,Z3690,Z454,Z454⟩,⟨(R u71 Z1142 71),Z4146,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R u100 Z1849 100) u108 108),Z2656⟩,⟨⟨(R Z630 u69 69),Z3878,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1328,Z2013,Z2860⟩,⟨⟨(R u65 Z824 65),Z3964,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1471,Z2330,Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3984,Z876,Z876⟩,Z1512,Z2360⟩,⟨⟨(R u71 Z311 71),Z3524,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4063,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1653 1),(R u57 Z2490 57)⟩,⟨⟨(R u107 Z510 107),Z3761,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R Z1212 u120 120),Z4166,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u6 Z1909 6),(R Z2747 u125 125)⟩,⟨⟨Z682,Z3907,Z682,Z682⟩,Z1379,Z2124,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3357,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z924,(R Z4006 u53 53),Z924,Z924⟩,Z1547,Z2380⟩,⟨⟨(R u1 Z376 1),Z3581,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),(R Z4085 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1716 u36 36),(R Z2565 u58 58)⟩,⟨⟨Z556,Z3816,Z556,Z556⟩,(R u121 Z1257 121),(R u70 Z1947 70),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u71 Z726 71),(R Z3929 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1409,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,(R Z4025 u114 114),Z951,Z951⟩,Z1571,(R u107 Z2414 107)⟩,⟨⟨Z425,Z3635,Z425,Z425⟩,⟨(R u70 Z1103 70),Z4134,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u107 Z1789 107),Z2639⟩,⟨⟨(R Z602 u5 5),Z3860,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1298,(R u71 Z1988 71),Z2843⟩,⟨⟨Z787,Z3946,Z787,Z787⟩,Z1440,Z2301,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3486,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,(R Z4044 u120 120),Z984,Z984⟩,(R u96 Z1628 96),(R u44 Z2446 44)⟩,⟨⟨Z463,Z3707,Z463,Z463⟩,⟨(R u71 Z1150 71),(R Z4150 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1857,Z2665⟩,⟨⟨(R u6 Z642 6),Z3882,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1345 u59 59),(R Z2034 u36 36),Z2869⟩,⟨⟨(R u65 Z834 65),Z3968,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1479 u125 125),Z2335,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z896 u114 114),Z3988,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1517,Z2365⟩,⟨⟨Z315,Z3550,Z315,Z315⟩,⟨Z1035,(R Z4070 u114 114),Z1035,Z1035⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨(R u107 Z519 107),Z3773,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u57 Z1225 57),(R u6 Z1918 6),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3911,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1389,(R u44 Z2132 44),Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z4010,Z929,Z929⟩,Z1553,Z2385⟩,⟨⟨(R u1 Z385 1),Z3596,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z4089,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1730 100),Z2601⟩,⟨⟨Z567,Z3825,Z567,Z567⟩,Z1263,Z1952,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1413 96),(R u44 Z2236 44),Z3178⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3424,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z962,Z4029,Z962,Z962⟩,Z1576,(R u107 Z2419 107)⟩,⟨⟨Z437,Z3645,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4138,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1831 100),(R Z2645 u123 123)⟩,⟨⟨Z613,Z3864,Z613,Z613⟩,(R Z1317 u122 122),(R u71 Z1997 71),Z2847⟩,⟨⟨(R u1 Z800 1),Z3950,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1454,Z2311,Z3211⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3501,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z991,Z4048,Z991,Z991⟩,(R u96 Z1633 96),Z2464⟩,⟨⟨Z472,Z3729,Z472,Z472⟩,⟨(R u71 Z1156 71),(R Z4154 u120 120),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,(R u100 Z2693 100)⟩,⟨⟨(R u6 Z651 6),Z3886,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1351,(R u100 Z2048 100),(R Z2881 u64 64)⟩,⟨⟨Z845,(R Z3972 u120 120),Z845,Z845⟩,Z1487,Z2341,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u96 Z3300 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3977,Z858,Z858⟩,Z1500,Z2348⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3510,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,(R Z4056 u114 114),Z999,Z999⟩,(R u96 Z1638 96),(R Z2482 u108 108)⟩,⟨⟨(R Z496 u43 43),Z3739,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R Z1184 u32 32),(R Z4159 u53 53),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1890,Z2732⟩,⟨⟨(R u70 Z668 70),Z3900,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1371 u123 123),(R u57 Z2081 57),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3999,Z905,Z905⟩,(R u96 Z1523 96),Z2371⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3569,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z4075,Z1045,Z1045⟩,(R u65 Z1685 65),(R u121 Z2531 121)⟩,⟨⟨(R u44 Z537 44),Z3780,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u57 Z1234 57),(R u6 Z1925 6),Z2767⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1402 96),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3385,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z4015,Z939,Z939⟩,(R u96 Z1563 96),Z2398⟩,⟨⟨(R u65 Z402 65),Z3606,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),(R Z4118 u53 53),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1775 100),(R Z2619 u59 59)⟩,⟨⟨(R Z579 u108 108),Z3830,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1283,(R u7 Z1968 7),Z2813⟩,⟨⟨(R u96 Z771 96),Z3938,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1418 96),Z2276,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3443,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z975,Z4034,Z975,Z975⟩,(R u96 Z1616 96),(R u107 Z2425 107)⟩,⟨⟨Z450,Z3670,Z450,Z450⟩,⟨(R u7 Z1129 7),(R Z4143 u120 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R u100 Z1846 100) u108 108),Z2651⟩,⟨⟨Z625,Z3875,Z625,Z625⟩,Z1322,(R u71 Z2004 71),(R Z2855 u120 120)⟩,⟨⟨(R u1 Z811 1),Z3961,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1465,(R (R Z2327 u105 105) u125 125),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z3309 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3981,Z868,Z868⟩,(R u96 Z1509 96),Z2357⟩,⟨⟨(R u71 Z308 71),Z3519,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z4060,Z1003,Z1003⟩,(R u1 Z1647 1),(R Z2486 u108 108)⟩,⟨⟨(R u107 Z504 107),Z3752,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u96 Z1191 96),(R Z4163 u120 120),(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1901 u69 69),Z2739⟩,⟨⟨(R u70 Z676 70),Z3904,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1375,(R u44 Z2119 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3351,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z4003,Z916,Z916⟩,Z1534,Z2377⟩,⟨⟨Z368,Z3575,Z368,Z368⟩,⟨Z1057,Z4082,Z1057,Z1057⟩,Z1701,Z2548⟩,⟨⟨Z548,Z3787,Z548,Z548⟩,(R u121 Z1251 121),(R u70 Z1941 70),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z720 71),(R Z3926 u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1406 96),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3401,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z948,Z4021,Z948,Z948⟩,(R u96 Z1567 96),Z2411⟩,⟨⟨(R Z417 u105 105),Z3620,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1099 70),Z4122,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u107 Z1783 107),Z2626⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,(R Z1293 u58 58),(R u7 Z1977 7),Z2824⟩,⟨⟨Z778,Z3943,Z778,Z778⟩,Z1428,Z2297,Z3204⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3470,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,(R Z4041 u114 114),Z980,Z980⟩,(R u96 Z1622 96),(R u44 Z2436 44)⟩,⟨⟨Z457,Z3696,Z457,Z457⟩,⟨(R u71 Z1144 71),(R Z4147 u114 114),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R u100 Z1850 100) u108 108),Z2658⟩,⟨⟨Z633,Z3879,Z633,Z633⟩,Z1333,Z2019,Z2862⟩,⟨⟨(R u65 Z828 65),(R Z3965 u114 114),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1476 u125 125),Z2331,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3985,Z882,Z882⟩,Z1513,Z2361⟩,⟨⟨(R u71 Z312 71),Z3545,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4066,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u1 Z1655 1),(R u57 Z2496 57)⟩,⟨⟨Z512,Z3762,Z512,Z512⟩,⟨Z1216,Z4167,Z1216,Z1216⟩,(R u6 Z1912 6),(R Z2748 u125 125)⟩,⟨⟨Z686,Z3908,Z686,Z686⟩,Z1383,Z2126,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3372,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,(R Z4007 u120 120),Z925,Z925⟩,Z1549,Z2381⟩,⟨⟨(R u1 Z377 1),Z3589,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),(R Z4086 u120 120),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1720 100),(R Z2567 u58 58)⟩,⟨⟨Z558,Z3818,Z558,Z558⟩,(R u121 Z1258 121),(R u70 Z1949 70),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u71 Z727 71),(R Z3930 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1410,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3158⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z4026,Z952,Z952⟩,Z1572,(R u107 Z2415 107)⟩,⟨⟨Z427,Z3639,Z427,Z427⟩,⟨Z1105,(R Z4135 u53 53),Z1105,Z1105⟩,(R u100 Z1826 100),(R Z2641 u123 123)⟩,⟨⟨Z609,Z3861,Z609,Z609⟩,Z1301,(R u71 Z1991 71),Z2844⟩,⟨⟨Z792,Z3947,Z792,Z792⟩,Z1450,Z2302,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3491,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z4045,Z986,Z986⟩,(R u96 Z1629 96),(R u44 Z2448 44)⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,⟨(R u71 Z1152 71),(R Z4151 u114 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1863,(R u100 Z2681 100)⟩,⟨⟨(R u6 Z644 6),Z3883,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1346 u59 59),(R u100 Z2038 100),Z2871⟩,⟨⟨(R u65 Z835 65),(R Z3969 u53 53),(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1480 u125 125),Z2337,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3324,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3993,Z898,Z898⟩,(R u96 Z1518 96),Z2366⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3563,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z4071,Z1037,Z1037⟩,(R u65 Z1673 65),(R Z2511 u53 53)⟩,⟨⟨Z521,Z3774,Z521,Z521⟩,(R u57 Z1226 57),(R u6 Z1920 6),Z2753⟩,⟨⟨(R u7 Z697 7),Z3912,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1390,(R Z2142 u58 58),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3378,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4011,Z931,Z931⟩,(R Z1555 u32 32),Z2386⟩,⟨⟨(R u1 Z386 1),Z3598,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z4114,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1744 u114 114),Z2607⟩,⟨⟨(R Z575 u108 108),Z3826,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1269,Z1958,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z735,Z3934,Z735,Z735⟩,(R u96 Z1414 96),(R u44 Z2239 44),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3425,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z966,Z4030,Z966,Z966⟩,Z1578,(R u107 Z2420 107)⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,⟨(R u7 Z1120 7),Z4139,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1835 100),(R Z2646 u123 123)⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,(R Z1318 u122 122),(R u71 Z1999 71),Z2849⟩,⟨⟨(R u1 Z802 1),Z3951,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1456,Z2317,Z3226⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3505,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z993,Z4049,Z993,Z993⟩,(R u96 Z1634 96),Z2469⟩,⟨⟨Z473,Z3732,Z473,Z473⟩,⟨Z1158,Z4155,Z1158,Z1158⟩,Z1883,(R (R Z2695 u114 114) u120 120)⟩,⟨⟨(R u6 Z653 6),Z3895,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1360,(R Z2061 u120 120),(R Z2883 u64 64)⟩,⟨⟨Z847,Z3973,Z847,Z847⟩,Z1488,Z2342,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3302,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z3978,Z860,Z860⟩,(R Z1502 u32 32),Z2351⟩,⟨⟨(R u71 Z301 71),Z3512,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z4057,Z1000,Z1000⟩,(R u96 Z1639 96),(R Z2483 u108 108)⟩,⟨⟨(R Z498 u43 43),Z3743,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨(R Z1187 u32 32),(R Z4160 u53 53),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1892,Z2733⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1372 u123 123),(R u57 Z2083 57),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3335,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z4000,Z907,Z907⟩,Z1525,Z2372⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3570,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z4076,Z1048,Z1048⟩,(R Z1687 u105 105),(R u121 Z2532 121)⟩,⟨⟨(R u44 Z540 44),Z3783,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u57 Z1235 57),(R u70 Z1935 70),Z2768⟩,⟨⟨(R u7 Z706 7),Z3923,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1403,(R (R Z2168 u105 105) u122 122),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z4016,Z942,Z942⟩,(R u96 Z1564 96),(R Z2404 u43 43)⟩,⟨⟨(R u65 Z405 65),Z3608,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),(R Z4119 u120 120),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 (R u100 Z1777 100) 107),Z2621⟩,⟨⟨Z580,Z3833,Z580,Z580⟩,Z1286,(R u7 Z1971 7),Z2814⟩,⟨⟨Z772,Z3939,Z772,Z772⟩,(R u96 Z1419 96),Z2280,Z3198⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3445,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z976,Z4037,Z976,Z976⟩,(R u96 Z1617 96),(R u107 Z2427 107)⟩,⟨⟨Z451,Z3684,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4144,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R u100 Z1847 100) u108 108),Z2652⟩,⟨⟨(R Z627 u69 69),Z3876,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1324,Z2005,(R Z2856 u120 120)⟩,⟨⟨Z814,Z3962,Z814,Z814⟩,Z1466,(R (R Z2328 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3311 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3982,Z872,Z872⟩,(R u96 Z1510 96),Z2358⟩,⟨⟨(R u71 Z309 71),Z3521,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z4061,Z1004,Z1004⟩,(R u1 Z1649 1),(R Z2487 u108 108)⟩,⟨⟨Z506,Z3756,Z506,Z506⟩,⟨(R u96 Z1194 96),(R Z4164 u120 120),(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1902 u69 69),Z2742⟩,⟨⟨(R u70 Z677 70),Z3905,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1377,(R u44 Z2121 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3352,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z4004,Z919,Z919⟩,Z1545,Z2378⟩,⟨⟨(R u1 Z370 1),Z3577,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),(R Z4083 u114 114),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,(R Z2562 u58 58)⟩,⟨⟨Z554,Z3789,Z554,Z554⟩,(R u121 Z1252 121),(R u70 Z1944 70),Z2787⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1407 96),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3408,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z949,Z4023,Z949,Z949⟩,(R u96 Z1569 96),Z2412⟩,⟨⟨Z421,Z3632,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4132,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2627⟩,⟨⟨Z599,Z3858,Z599,Z599⟩,(R Z1294 u58 58),(R u7 Z1978 7),(R Z2829 u53 53)⟩,⟨⟨(R u96 Z781 96),Z3944,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1431,Z2299,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3472,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z4042,Z981,Z981⟩,(R u96 Z1623 96),Z2437⟩,⟨⟨Z459,Z3701,Z459,Z459⟩,⟨(R u71 Z1146 71),(R (R Z4148 u53 53) u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R u100 Z1851 100) u108 108),Z2660⟩,⟨⟨(R u6 Z638 6),Z3880,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1339,Z2025,Z2863⟩,⟨⟨(R u65 Z830 65),(R Z3966 u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1477 u125 125),Z2332,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z894 u114 114),Z3986,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1514,Z2362⟩,⟨⟨(R u71 Z313 71),Z3546,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4068,Z1032,Z1032⟩,(R u1 Z1656 1),(R u57 Z2497 57)⟩,⟨⟨(R u107 Z513 107),Z3763,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1220 57),(R u6 Z1914 6),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3909,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,(R u44 Z2128 44),(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3373,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,(R Z4008 u120 120),Z926,Z926⟩,Z1550,Z2382⟩,⟨⟨(R u1 Z379 1),Z3591,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4087,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1721 100),Z2594⟩,⟨⟨Z561,Z3823,Z561,Z561⟩,(R u121 Z1260 121),(R u70 Z1950 70),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u71 Z729 71),(R Z3931 u120 120),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1411,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3167⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z955,(R Z4027 u53 53),Z955,Z955⟩,Z1573,Z2416⟩,⟨⟨Z431,Z3642,Z431,Z431⟩,⟨Z1110,(R Z4136 u120 120),Z1110,Z1110⟩,(R u100 Z1828 100),(R Z2642 u123 123)⟩,⟨⟨Z610,Z3862,Z610,Z610⟩,Z1303,(R u71 Z1993 71),Z2845⟩,⟨⟨(R u1 Z795 1),Z3948,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1451,Z2304,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3495,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z989,Z4046,Z989,Z989⟩,(R u96 Z1631 96),(R Z2459 u64 64)⟩,⟨⟨Z468,Z3710,Z468,Z468⟩,⟨(R u71 Z1153 71),(R Z4152 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1875 u5 5) u53 53),Z2682⟩,⟨⟨(R u6 Z647 6),Z3884,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1347 u59 59),Z2039,Z2875⟩,⟨⟨(R u65 Z837 65),(R Z3970 u53 53),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1481,Z2339,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z3994,Z900,Z900⟩,(R u96 Z1519 96),Z2367⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3564,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,(R Z4072 u53 53),Z1039,Z1039⟩,(R u65 Z1676 65),(R u121 Z2525 121)⟩,⟨⟨Z527,Z3775,Z527,Z527⟩,(R u57 Z1229 57),(R u6 Z1921 6),Z2764⟩,⟨⟨(R u7 Z700 7),Z3917,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1391,Z2161,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,Z4012,Z933,Z933⟩,(R Z1558 u32 32),Z2390⟩,⟨⟨Z391,Z3599,Z391,Z391⟩,⟨(R u6 Z1077 6),Z4115,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,(R Z2615 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3827,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1271,(R u7 Z1962 7),Z2806⟩,⟨⟨Z739,Z3935,Z739,Z739⟩,Z1415,(R u44 Z2242 44),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3427,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z4031,Z972,Z972⟩,Z1579,(R u107 Z2421 107)⟩,⟨⟨Z442,Z3661,Z442,Z442⟩,⟨(R u7 Z1124 7),(R Z4140 u114 114),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1837 100),Z2647⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,(R Z1319 u122 122),(R u71 Z2000 71),Z2850⟩,⟨⟨(R u1 Z804 1),Z3952,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1459,(R (R Z2323 u105 105) u125 125),Z3231⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3506,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z4052,Z995,Z995⟩,(R u96 Z1635 96),Z2470⟩,⟨⟨Z474,Z3733,Z474,Z474⟩,⟨Z1163,Z4156,Z1163,Z1163⟩,Z1884,Z2727⟩,⟨⟨(R u70 Z661 70),Z3896,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1362,(R u57 Z2070 57),(R Z2884 u64 64)⟩,⟨⟨Z849,Z3974,Z849,Z849⟩,Z1490,Z2343,(R u96 Z3294 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u96 Z3303 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3979,Z863,Z863⟩,(R Z1505 u32 32),Z2354⟩,⟨⟨(R u71 Z302 71),Z3515,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,(R Z4058 u53 53),Z1001,Z1001⟩,Z1640,(R Z2484 u108 108)⟩,⟨⟨Z501,Z3746,Z501,Z501⟩,⟨(R Z1189 u32 32),(R Z4161 u53 53),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1895,Z2736⟩,⟨⟨(R u70 Z673 70),Z3902,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1373 u123 123),(R Z2086 u43 43),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨Z911,(R Z4001 u114 114),Z911,Z911⟩,Z1526,Z2374⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3572,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z4079,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,(R Z2537 u114 114)⟩,⟨⟨(R u44 Z542 44),Z3784,(R u44 Z542 44),(R u44 Z542 44)⟩,(R u121 Z1246 121),(R u70 Z1938 70),Z2770⟩,⟨⟨(R u71 Z714 71),Z3924,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1404,(R (R Z2169 u108 108) u122 122),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3388,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z4017,Z945,Z945⟩,(R u96 Z1565 96),(R u107 Z2409 107)⟩,⟨⟨(R u65 Z408 65),Z3610,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4120,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1778 100),Z2623⟩,⟨⟨Z586,Z3835,Z586,Z586⟩,(R Z1291 u58 58),(R u7 Z1974 7),Z2815⟩,⟨⟨(R u96 Z775 96),Z3940,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1420 96),Z2283,Z3199⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3446,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z977,Z4039,Z977,Z977⟩,(R u96 Z1619 96),Z2432⟩,⟨⟨Z453,Z3689,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4145,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1848 100),Z2654⟩,⟨⟨(R Z628 u69 69),Z3877,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1327,Z2011,(R Z2857 u120 120)⟩,⟨⟨(R u65 Z821 65),Z3963,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,Z2329,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3317,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3983,Z873,Z873⟩,(R u96 Z1511 96),Z2359⟩,⟨⟨(R u71 Z310 71),Z3522,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1009,Z4062,Z1009,Z1009⟩,(R u1 Z1650 1),Z2488⟩,⟨⟨(R u107 Z507 107),Z3757,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u96 Z1200 96),Z4165,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1905,Z2745⟩,⟨⟨(R u70 Z679 70),Z3906,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1378,Z2122,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3353,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,(R Z4005 u53 53),Z921,Z921⟩,Z1546,Z2379⟩,⟨⟨(R u1 Z373 1),Z3579,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4084,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1715 u36 36),(R Z2563 u58 58)⟩,⟨⟨Z555,Z3792,Z555,Z555⟩,(R u121 Z1255 121),(R u70 Z1946 70),Z2788⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1408 96),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z188,Z3410,Z188,Z188⟩,⟨Z950,Z4024,Z950,Z950⟩,(R u96 Z1570 96),(R u107 Z2413 107)⟩,⟨⟨Z424,Z3633,Z424,Z424⟩,⟨(R u70 Z1102 70),(R Z4133 u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u107 Z1786 107),Z2633⟩,⟨⟨(R Z601 u5 5),Z3859,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1295 u58 58),Z1979,(R Z2832 u53 53)⟩,⟨⟨(R u96 Z784 96),Z3945,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1432,Z2300,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3479,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,(R Z4043 u53 53),Z983,Z983⟩,(R u96 Z1626 96),(R u44 Z2440 44)⟩,⟨⟨Z460,Z3703,Z460,Z460⟩,⟨(R u71 Z1148 71),(R (R Z4149 u114 114) u120 120),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,Z2662⟩,⟨⟨(R u6 Z641 6),Z3881,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1344 u59 59),(R Z2033 u36 36),Z2865⟩,⟨⟨(R u65 Z832 65),Z3967,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1478 u125 125),Z2333,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z895 u114 114),Z3987,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1516,Z2363⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3547,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z4069,Z1034,Z1034⟩,(R u1 Z1659 1),(R u57 Z2502 57)⟩,⟨⟨(R u107 Z516 107),Z3767,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u57 Z1223 57),(R u6 Z1915 6),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3910,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,(R u44 Z2130 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3375,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z4009,Z928,Z928⟩,Z1552,Z2384⟩,⟨⟨(R u1 Z383 1),Z3593,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z4088,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,Z2595⟩,⟨⟨Z564,Z3824,Z564,Z564⟩,(R u121 Z1261 121),(R u70 Z1951 70),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z730 71),(R Z3932 u120 120),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1412 96),(R u44 Z2235 44),Z3168⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3422,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z956,(R Z4028 u120 120),Z956,Z956⟩,Z1575,Z2418⟩,⟨⟨Z433,Z3644,Z433,Z433⟩,⟨(R u7 Z1116 7),Z4137,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1829 100),(R Z2644 u123 123)⟩,⟨⟨Z612,Z3863,Z612,Z612⟩,Z1307,(R u71 Z1994 71),Z2846⟩,⟨⟨(R u1 Z798 1),Z3949,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1453,Z2306,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3500,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z4047,Z990,Z990⟩,(R u96 Z1632 96),Z2463⟩,⟨⟨Z469,Z3725,Z469,Z469⟩,⟨(R u71 Z1155 71),(R Z4153 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,(R u100 Z2683 100)⟩,⟨⟨(R u6 Z650 6),Z3885,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1348 u59 59),(R u100 Z2042 100),(R Z2880 u64 64)⟩,⟨⟨Z840,(R Z3971 u120 120),Z840,Z840⟩,Z1486,Z2340,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3997,Z902,Z902⟩,(R u96 Z1520 96),Z2368⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3566,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,(R Z4073 u120 120),Z1041,Z1041⟩,(R u65 Z1679 65),(R u121 Z2528 121)⟩,⟨⟨Z529,Z3776,Z529,Z529⟩,(R u57 Z1231 57),(R u6 Z1923 6),Z2765⟩,⟨⟨(R u7 Z701 7),Z3918,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1395,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4013,Z935,Z935⟩,(R u96 Z1561 96),Z2392⟩,⟨⟨(R u65 Z396 65),Z3602,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),(R Z4116 u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1768 u36 36) u43 43),(R Z2616 u59 59)⟩,⟨⟨(R Z577 u108 108),Z3828,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1274,(R u7 Z1965 7),Z2811⟩,⟨⟨(R Z760 u32 32),Z3936,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1416,(R u44 (R (R Z2245 u36 36) u43 43) 44),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3437,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z973,Z4032,Z973,Z973⟩,Z1586,Z2422⟩,⟨⟨Z443,Z3663,Z443,Z443⟩,⟨(R u7 Z1126 7),Z4141,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1841 100),Z2648⟩,⟨⟨Z619,Z3873,Z619,Z619⟩,(R Z1320 u122 122),(R u71 Z2002 71),(R Z2853 u120 120)⟩,⟨⟨(R u1 Z806 1),Z3957,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1460,(R (R Z2325 u105 105) u125 125),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3508,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z996,Z4054,Z996,Z996⟩,(R u96 Z1636 96),Z2471⟩,⟨⟨Z477,Z3735,Z477,Z477⟩,⟨Z1170,Z4157,Z1170,Z1170⟩,Z1886,Z2729⟩,⟨⟨(R u70 Z664 70),Z3897,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1365,(R u57 Z2072 57),(R Z2885 u64 64)⟩,⟨⟨Z854,Z3975,Z854,Z854⟩,Z1491,Z2345,Z3296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
