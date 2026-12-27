import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1711436585126035516) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 15301640197) (lf 56628540203047) (lf 56628540203047)) (lf 9298010295745849426076) (lf 1135028616360984732)) (node (node (lf 1302663) (lf 3211535) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 1786001) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 1892455)) (node (node (lf 118208171548823) (lf 3522875) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282405043) (lf 125356540198966) (lf 12282405043) (lf 12282405043)) (lf 6241755211) (lf 62129722712165)) (node (node (lf 12684861589) (lf 3309933) (lf 12684861589) (lf 12684861589)) (node (lf 16711622839) (lf 136355146301546) (lf 16711622839) (lf 16711622839)) (lf 5704818709) (lf 132507192058031))) (node (node (node (lf 172037) (lf 1720444884026638398) (lf 172037) (lf 172037)) (node (lf 31339370061861) (lf 1187975) (lf 31339370061861) (lf 31339370061861)) (lf 12819292319) (lf 1004422578034032798)) (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 17046839422) (lf 3288719403) (lf 3288719403)) (lf 56630151012419) (lf 1071983720075411622)) (node (node (lf 88520954929301) (lf 3162439) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608667668) (lf 138550948364346) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 14966595743) (lf 3252619) (lf 14966595743) (lf 14966595743)) (lf 34638710399019) (lf 52232641372183) (lf 1974385))) (node (node (node (lf 1122313) (lf 17249067249) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 1785991) (lf 128104447385737) (lf 128104447385737)) (lf 17248542905) (lf 6913024067)) (node (node (lf 29138736029715) (lf 3375401) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 98967321215016) (lf 16040452267) (lf 16040452267)) (lf 15637995717) (lf 15638241449)) (node (node (lf 10404224882845128286226) (lf 3277139) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947558) (lf 128657222615126) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040730831) (lf 139104127590605)) (node (node (lf 6644080675) (lf 3539325) (lf 6644080675) (lf 6644080675)) (lf 102816351084699) (lf 8120868889) (lf 132507057856689))) (node (node (node (lf 1417349) (lf 3416479) (lf 1417349) (lf 1417349)) (node (lf 10994736881380318609451) (lf 17046757502) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5033730115) (lf 1603336999258325028)) (node (node (lf 117110136348821) (lf 3375413) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686383) (lf 116560312827956) (lf 16174686383) (lf 16174686383)) (lf 113813212455107) (lf 131407546245323)) (node (node (lf 2214830107) (lf 3309923) (lf 2214830107) (lf 2214830107)) (node (lf 31339772813337) (lf 16107044960) (lf 31339772813337) (lf 31339772813337)) (lf 1080978823360118928) (lf 69826572574799)) (node (node (lf 99517413531813) (lf 11274616837) (lf 99517413531813) (lf 99517413531813)) (lf 12685107381) (lf 68725987057693) (lf 1851570)))) (node (node (node (node (lf 286739) (lf 139104127525053) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 15704342533) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705591) (lf 69825498701855)) (node (node (lf 1695903) (lf 3326223) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 15302008932) (lf 11879686315) (lf 11879686315)) (lf 13758931139) (lf 1612345298024710182)) (node (node (lf 118209782145171) (lf 3309885) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (lf 7315529805) (lf 68726792478821)) (node (node (lf 1302559) (lf 3285391) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 138554572243056) (lf 12416622761) (lf 12416622761)) (lf 120960574849172) (lf 131407411994831))) (node (node (node (lf 1220741) (lf 141304358756543) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145800) (lf 11275395112) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 105015911309487) (lf 6510338141)) (node (node (lf 1812127763) (lf 3277089) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 102264782405656) (lf 3154468903) (lf 3154468903)) (lf 12027736546106338197510) (lf 128108608659625)) (node (node (lf 101715094462601) (lf 3162443) (lf 101715094462601) (lf 101715094462601)) (node (lf 99517816152213) (lf 14227865684) (lf 99517816152213) (lf 99517816152213)) (lf 5436465227) (lf 132507057873101)) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 14899929238) (lf 13577312605488510795824))) (node (node (node (lf 237585) (lf 17249018097) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 15301927012) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17248526513) (lf 15504023779)) (node (node (lf 46732801187861) (lf 3522857) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 117659019165736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15638077637) (lf 16712016041)) (node (node (lf 102814874558611) (lf 3424599) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 139652339056726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972615) (lf 8855504637150434525356)) (node (node (lf 6644129827) (lf 3441023) (lf 6644129827) (lf 6644129827)) (lf 846779546229620890) (lf 121510733373595) (lf 141303419314353))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 11275477032) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 128108474425541)) (node (node (lf 7822230220957885309060) (lf 3506485) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686377) (lf 125356405981236) (lf 16174686377) (lf 16174686377)) (lf 129206375243971) (lf 130307900137643)) (node (node (lf 2214830101) (lf 3424613) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136281) (lf 126459138850916) (lf 66524279136281) (lf 66524279136281)) (lf 5839151171) (lf 69826438324303)) (node (node (lf 810742502202318980) (lf 12214255621) (lf 810742502202318980) (lf 810742502202318980)) (lf 103916399665325) (lf 12839492372788570325020) (lf 17181909224)))) (node (node (node (node (lf 1204357) (lf 1153060608667254972) (lf 1204357) (lf 1204357)) (node (lf 819750800968704134) (lf 16643981317) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823216672799) (lf 122610245099727)) (node (node (lf 139273) (lf 3227925) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 15704662122) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 131407277777095)) (node (node (lf 7896026205551489900678) (lf 3309887) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33538930286643) (lf 117660227125306) (lf 33538930286643) (lf 33538930286643)) (lf 14027432139) (lf 68726792478765)) (node (node (lf 4228112411) (lf 3408241) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280873) (lf 139654889193596) (lf 136901614280873) (lf 136901614280873)) (lf 120960574849172) (lf 140203773452495))) (node (node (node (lf 73735) (lf 140754602934462) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 12214919222) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866527) (lf 6510321697)) (node (node (lf 10134659219) (lf 3195173) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 10201333784) (lf 7449468967) (lf 7449468967)) (lf 14430101703) (lf 16712016103)) (node (node (lf 6789122479188201341064) (lf 3293515) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 828761849185206420) (lf 131955623329876) (lf 828761849185206420) (lf 828761849185206420)) (lf 5302214727) (lf 130307900350637)) (node (node (lf 1318945) (lf 3187075) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 6510272597) (lf 132507192107241))) (node (node (node (lf 368669) (lf 3195139) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 15704580202) (lf 1400875) (lf 1400875)) (lf 855787295642878112) (lf 15504007363)) (node (node (lf 99516071190675) (lf 3260715) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215841098488869093392) (lf 126455112319016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1044949476048404616) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 3277151) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 15705260138) (lf 105015642742935) (lf 105015642742935)) (lf 1712209) (lf 1957999)) (node (node (lf 55528088969251) (lf 1105925) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504349) (lf 999920078253801626) (lf 9445818464107209818288))) (node (node (node (lf 647185) (lf 3260681) (lf 647185) (lf 647185)) (node (lf 128655344124075) (lf 12215001142) (lf 128655344124075) (lf 128655344124075)) (lf 13624713411) (lf 130307766132901)) (node (node (lf 47832447000599) (lf 3424567) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 129207314800843) (lf 129207851638955)) (node (node (lf 6241624093) (lf 3408231) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 138553766936676) (lf 66524279021593) (lf 66524279021593)) (lf 6241820755) (lf 110620845065368920025317422)) (node (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 139103053766861) (lf 140754200363192)))) (node (node (node (node (lf 1597587) (lf 69826438225983) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 17046683653) (lf 1384489) (lf 1384489)) (lf 12819325103) (lf 140202699612319)) (node (node (lf 1187977) (lf 3277079) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 16644186232) (lf 15906218149) (lf 15906218149)) (lf 15369674949) (lf 1071984270166999238)) (node (node (lf 1677910025) (lf 3195205) (lf 1677910025) (lf 1677910025)) (node (lf 11363464596172608782372) (lf 126456320278586) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 6375858207) (lf 3359091) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 6376054807) (lf 8855513644349823500462))) (node (node (node (lf 1122439) (lf 141304359002353) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 14228185172) (lf 97318121808009) (lf 97318121808009)) (lf 12819341497) (lf 7181475939)) (node (node (lf 12013723795) (lf 3211559) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 131951596797976) (lf 12819243183) (lf 12819243183)) (lf 127007486173379) (lf 16175145189)) (node (node (lf 828750302635278472) (lf 3342673) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638441930791) (lf 14631485526) (lf 34638441930791) (lf 34638441930791)) (lf 7449862223) (lf 132507057823949)) (node (node (lf 10805813401) (lf 3416479) (lf 10805813401) (lf 10805813401)) (lf 103916399583387) (lf 6510272537) (lf 141303419363561))) (node (node (node (lf 1286289) (lf 3285391) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 16644104312) (lf 58827831894059) (lf 58827831894059)) (lf 1153025970560958624) (lf 59930162520101)) (node (node (lf 117110136283283) (lf 3244337) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 138549740404776) (lf 11879702701) (lf 11879702701)) (lf 1663051) (lf 13355938164705535279146)) (node (node (lf 981871590655615122) (lf 3440993) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552431766) (lf 17047437438) (lf 855785096552431766) (lf 855785096552431766)) (lf 12396716465226540220432) (lf 62129856929839)) (node (node (lf 55528894308389) (lf 1089553) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 53332555767885) (lf 811059))) (node (node (node (lf 9961593105864873607174) (lf 3260685) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 14228267092) (lf 4094009387) (lf 4094009387)) (lf 15235375299) (lf 1062977070778040484)) (node (node (lf 87421443301523) (lf 3277113) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691405347) (lf 116560447045686) (lf 3691405347) (lf 3691405347)) (lf 1053962173398221003) (lf 1071986469458493610)) (node (node (lf 14832345243) (lf 3359083) (lf 14832345243) (lf 14832345243)) (node (lf 101717107974297) (lf 136354877866086) (lf 101717107974297) (lf 101717107974297)) (lf 51132995624981) (lf 132507192090831)) (node (node (lf 56628003282983) (lf 1785861) (lf 56628003282983) (lf 56628003282983)) (lf 16980091053) (lf 1135028616763703500) (lf 208915598770268))))) (node (node (node (node (node (lf 548869) (lf 1711436585126035516) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 15301910628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1564735) (lf 1826911)) (node (node (lf 1433735) (lf 3244303) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 786449) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 61029808365607)) (node (node (lf 118209782161559) (lf 3178813) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550840499) (lf 126456051843126) (lf 12550840499) (lf 12550840499)) (lf 7315497035) (lf 68727060930667)) (node (node (lf 14832345237) (lf 3342701) (lf 14832345237) (lf 14832345237)) (node (lf 101717107875993) (lf 138554169589866) (lf 101717107875993) (lf 101717107875993)) (lf 12544200348022960848916) (lf 140203907735759))) (node (node (node (lf 303109) (lf 1720444884026638398) (lf 303109) (lf 303109)) (node (lf 10920724719606218145828) (lf 10200743943) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17114325175) (lf 1144036915530088606)) (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 92369177608216) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 132506789404901)) (node (node (lf 84122774184073) (lf 3211591) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973740181) (lf 139650460008506) (lf 101716973740181) (lf 101716973740181)) (lf 15906611405) (lf 110016824881924623630434348)) (node (node (lf 10671579287) (lf 3375481) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 12617996332616565440534) (lf 62129856946257))) (node (node (node (lf 9739988966106397196292) (lf 141304224751857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521225897) (lf 786439) (lf 128105521225897) (lf 128105521225897)) (lf 17248542897) (lf 6913024035)) (node (node (lf 46732801122323) (lf 3408169) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 100066832859176) (lf 12819226791) (lf 12819226791)) (lf 15638077639) (lf 16712081641)) (node (node (lf 1270031589472165906) (lf 3342675) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11437260579666835947542) (lf 131955757547606) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13893198023) (lf 139104127590573)) (node (node (lf 2886000675) (lf 3359103) (lf 2886000675) (lf 2886000675)) (lf 855787295844221098) (lf 8120967193) (lf 141303419347153))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 10200743953) (lf 102816082665643) (lf 102816082665643)) (lf 5570601027) (lf 13134568224772871192612)) (node (node (lf 6641530511650192507012) (lf 3391797) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686313) (lf 117659824472116) (lf 11879686313) (lf 11879686313)) (lf 120410416455883) (lf 131407546245291)) (node (node (lf 1946378261) (lf 3342691) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136309) (lf 16643981408) (lf 66524279136309) (lf 66524279136309)) (lf 5839167571) (lf 69826572574767)) (node (node (lf 125905692598437) (lf 11275378728) (lf 125905692598437) (lf 125905692598437)) (lf 12685107373) (lf 68725718556749) (lf 2039929)))) (node (node (node (node (lf 548883) (lf 140754468831452) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 15704563818) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 69825364418639)) (node (node (lf 1695919) (lf 3522835) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 15435874321) (lf 11611234469) (lf 11611234469)) (lf 14295802051) (lf 1612349146650951718)) (node (node (lf 118209782210711) (lf 3162431) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824083) (lf 138550679928886) (lf 12550824083) (lf 12550824083)) (lf 6241755205) (lf 59930565189709)) (node (node (lf 4228128799) (lf 3309935) (lf 4228128799) (lf 4228128799)) (node (lf 12416622745) (lf 139654083887216) (lf 12416622745) (lf 12416622745)) (lf 14765695124) (lf 131407411994799))) (node (node (node (lf 1351813) (lf 140203773386943) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218129416) (lf 12080021511) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 105015911309471) (lf 53332690051153)) (node (node (lf 5570224147) (lf 3359011) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 116558433779736) (lf 4228243499) (lf 4228243499)) (lf 13893165251) (lf 136905372803303)) (node (node (lf 88520954912905) (lf 3195211) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 125358553464916) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 132507057873069)) (node (node (lf 14966579351) (lf 3473785) (lf 14966579351) (lf 14966579351)) (lf 11584834534455803985946) (lf 14430027926) (lf 13577312605488510795824))) (node (node (node (lf 368657) (lf 1157564759124410608) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 15435874311) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17248526497) (lf 15772459235)) (node (node (lf 83417800140907063963435012) (lf 3162411) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 14631108648) (lf 1450033) (lf 1450033)) (lf 15637979273) (lf 9150666052579048063144)) (node (node (lf 120407060603027) (lf 3195229) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 1785952) (lf 105015777091735) (lf 105015777091735)) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 87650737709102135901454371) (lf 3473791) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855786745484361882) (lf 122610245001371) (lf 9445818464107210014928))) (node (node (node (lf 918828892453732484) (lf 3178761) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102266259734699) (lf 12080021521) (lf 102266259734699) (lf 102266259734699)) (lf 6644359235) (lf 128108474425509)) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 126455917625396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314784459) (lf 131407411962059)) (node (node (lf 4093911069) (lf 3457381) (lf 4093911069) (lf 4093911069)) (node (lf 31339638497305) (lf 128658162139236) (lf 31339638497305) (lf 31339638497305)) (lf 5839151123) (lf 69826438324271)) (node (node (lf 1026915284316102788) (lf 12214902838) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 103916399665309) (lf 121510733455565) (lf 140754200363192)))) (node (node (node (node (lf 1597573) (lf 139104060407996) (lf 1597573) (lf 1597573)) (node (lf 1035923583082487942) (lf 16644087928) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11732412989545260630046) (lf 140202699612375)) (node (node (lf 270353) (lf 3277077) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 16107044881) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 131407277777063)) (node (node (lf 7896026205551422750854) (lf 3350935) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538661834789) (lf 14631256122) (lf 33538661834789) (lf 33538661834789)) (lf 13758980293) (lf 68727060930661)) (node (node (lf 6375596059) (lf 3441009) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 1761367) (lf 140203773452463))) (node (node (node (lf 188423) (lf 1153061708313116862) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 12482723847) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833775) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3227941) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 125354526933016) (lf 7449600047) (lf 7449600047)) (lf 15503843527) (lf 136904835915945)) (node (node (lf 720660063086346376) (lf 3342667) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846776247694688404) (lf 136353669906516) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989323) (lf 139104127639757)) (node (node (lf 10625473221738958618640) (lf 3219847) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559963) (lf 8120885333) (lf 141303419363565))) (node (node (node (lf 630813) (lf 3219847) (lf 630813) (lf 630813)) (node (lf 32438613270563) (lf 16107044871) (lf 32438613270563) (lf 32438613270563)) (lf 1153025970829459632) (lf 15772442819)) (node (node (lf 117108257235091) (lf 3309867) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914795126800) (lf 128654135607336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 127556637982856) (lf 61030076801067)) (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096552530086) (lf 16107913328) (lf 855785096552530086) (lf 855785096552530086)) (lf 62128917192783) (lf 62129856929895)) (node (node (lf 55528894275619) (lf 1089543) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860085) (lf 120960977551514) (lf 9445818464106941382832))) (node (node (node (lf 385055) (lf 3178765) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 12482723857) (lf 1417261) (lf 1417261)) (lf 15235326147) (lf 128108474179749)) (node (node (lf 47832446984211) (lf 3473719) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 129207314768067) (lf 1071986469458690250)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (node (lf 11511308765289750265880) (lf 139653278580836) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 5704933445) (lf 110621361578709332567638062)) (node (node (lf 30239321546787) (lf 14228168788) (lf 30239321546787) (lf 30239321546787)) (lf 12685058221) (lf 139103053766813) (lf 140754200363192)))) (node (node (node (node (lf 106662426886276) (lf 210015244632158) (lf 106662426886276) (lf 106662426886276)) (node (lf 26940786663461) (lf 17046741118) (lf 26940786663461) (lf 26940786663461)) (lf 12819325087) (lf 140202699579599)) (node (node (lf 1319057) (lf 3490073) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 16912449553) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 1071984270166999206)) (node (node (lf 3825410071) (lf 3227973) (lf 3825410071) (lf 3825410071)) (node (lf 11363464596172608782356) (lf 128655343566906) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832771277) (lf 68727060930605)) (node (node (lf 10805829787) (lf 3391859) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 5839052823) (lf 9372026984762365821102))) (node (node (node (lf 1237127) (lf 17249067261) (lf 1237127) (lf 1237127)) (node (lf 128104984289445) (lf 14362001415) (lf 128104984289445) (lf 128104984289445)) (lf 12819341489) (lf 6778806339)) (node (node (lf 12013756563) (lf 3227943) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 136349643374616) (lf 16040468655) (lf 16040468655)) (lf 127008023044291) (lf 132506789388457)) (node (node (lf 828750302635262088) (lf 3162451) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 34638441930775) (lf 14362083414) (lf 34638441930775) (lf 34638441930775)) (lf 14027448523) (lf 132507057823917)) (node (node (lf 725166411895472272) (lf 3441021) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911276715) (lf 8120885273) (lf 132507192074417))) (node (node (node (lf 1417361) (lf 3293443) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 16912449543) (lf 58827831861283) (lf 58827831861283)) (lf 1153024871049330848) (lf 55531981545509)) (node (node (lf 99516339658901) (lf 3260721) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 139649252048936) (lf 132503030849709) (lf 132503030849709)) (lf 58829040083011) (lf 13355929156955920744490)) (node (node (lf 981886983952629915) (lf 3490145) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855784546461073558) (lf 15301640288) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027448525) (lf 69826572574823)) (node (node (lf 55528894341157) (lf 1187973) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 68725987057749) (lf 679987))) (node (node (node (lf 1302673) (lf 3293453) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 14362001425) (lf 7315234859) (lf 7315234859)) (lf 1017924579749298371) (lf 1044961022799544484)) (node (node (lf 100615582834835) (lf 3359035) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405331) (lf 117659958689846) (lf 3691405331) (lf 3691405331)) (lf 1679437) (lf 1062978719843958954)) (node (node (lf 10805813397) (lf 3391851) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297269) (lf 138553901154406) (lf 136901614297269) (lf 136901614297269)) (lf 46734814781461) (lf 132507192090799)) (node (node (lf 56628540153895) (lf 1785989) (lf 56628540153895) (lf 56628540153895)) (lf 16980091037) (lf 995415378645057692) (lf 208915598770236))))) (node (node (node (node (node (lf 155655) (lf 141304224653533) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 15435874309) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148527) (lf 69825498701911)) (node (node (lf 1695879) (lf 3260687) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 1187936) (lf 7315234853) (lf 7315234853)) (lf 11953868503918561476612) (lf 1612349146651181126)) (node (node (lf 100615985488019) (lf 3195197) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 128655075131446) (lf 12148170899) (lf 12148170899)) (lf 5436448837) (lf 62129722712141)) (node (node (lf 14832607389) (lf 3162479) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297257) (lf 139653681234026) (lf 136901614297257) (lf 136901614297257)) (lf 121510330671253) (lf 140203907735727))) (node (node (node (lf 565253) (lf 141304358887647) (lf 565253) (lf 565253)) (node (lf 10920688686960707141640) (lf 10201653272) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17114325167) (lf 1144036915530023070)) (node (node (lf 1812111379) (lf 3178785) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 98966247473176) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 136904835916005)) (node (node (lf 101715094462613) (lf 3227975) (lf 101715094462613) (lf 101715094462613)) (node (lf 103915996995749) (lf 117661971955796) (lf 103915996995749) (lf 103915996995749)) (lf 8707854109071898132676) (lf 132507057873125)) (node (node (lf 12819095707) (lf 3408249) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 122609976533143) (lf 1657386792662171728))) (node (node (node (lf 11342651529) (lf 17249050873) (lf 11342651529) (lf 11342651529)) (node (lf 6789194545579406164104) (lf 1106016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17248542881) (lf 7181459523)) (node (node (lf 29139004497941) (lf 3424553) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 102265856147496) (lf 16040452263) (lf 16040452263)) (lf 14027382921) (lf 136905372803241)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437233557518980268054) (lf 136353804124246) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966972619) (lf 9298240007368016167116)) (node (node (lf 3422871587) (lf 3383707) (lf 3422871587) (lf 3422871587)) (lf 855787295844221082) (lf 122610379350219) (lf 141303419347121))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 10201735192) (lf 129204361732267) (lf 129204361732267)) (lf 6644342851) (lf 1603340847750348836)) (node (node (lf 7822122132367603810436) (lf 3424565) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 14631206964) (lf 132503030833321) (lf 132503030833321)) (lf 129206509478091) (lf 130307900334283)) (node (node (lf 4093878299) (lf 3375461) (lf 4093878299) (lf 4093878299)) (node (lf 31339772715033) (lf 16912449632) (lf 31339772715033) (lf 31339772715033)) (lf 5704933443) (lf 69826438324327)) (node (node (lf 125906229469349) (lf 12080021509) (lf 125906229469349) (lf 125906229469349)) (lf 12685107357) (lf 68725718556701) (lf 25233924152)))) (node (node (node (node (lf 548899) (lf 140754468831420) (lf 548899) (lf 548899)) (node (lf 127005875314855) (lf 16107044869) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705567) (lf 69825364418591)) (node (node (lf 927837191354318982) (lf 3178773) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 15436226662) (lf 12684992683) (lf 12684992683)) (lf 15369543875) (lf 13208364209366475784230)) (node (node (lf 6715326495144419672198) (lf 3211583) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 837769598330101906) (lf 139650191573046) (lf 837769598330101906) (lf 837769598330101906)) (lf 7315497029) (lf 59930565189677)) (node (node (lf 6375612447) (lf 3342703) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 138555109113976) (lf 16711622837) (lf 16711622837)) (lf 14295793812) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 140754603065566) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 12080701492) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866551) (lf 6510338129)) (node (node (lf 5570256915) (lf 3391779) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 117657945423896) (lf 7449468971) (lf 7449468971)) (lf 14430036163) (lf 16175145191)) (node (node (lf 101715631349909) (lf 3244363) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163571364) (lf 126458065109076) (lf 846777897163571364) (lf 846777897163571364)) (lf 6376005711) (lf 139104127639781)) (node (node (lf 14966841503) (lf 3506553) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 122060220711062) (lf 1657386792661942320))) (node (node (node (lf 630801) (lf 3162371) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 15436144742) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17248493745) (lf 15369789635)) (node (node (lf 83418980732527781374738436) (lf 3195179) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 11275075624) (lf 62125695688745) (lf 62125695688745)) (lf 127557309087940) (lf 1925227)) (node (node (lf 120409073885339) (lf 3277149) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841239) (lf 15302606948) (lf 105015642841239) (lf 105015642841239)) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 1351717) (lf 3506559) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 122060556427466) (lf 9445818464107210014896))) (node (node (node (lf 253969) (lf 3211529) (lf 253969) (lf 253969)) (node (lf 128654538801323) (lf 12080783412) (lf 128654538801323) (lf 128654538801323)) (lf 5570650179) (lf 130307497681061)) (node (node (lf 30238247673875) (lf 3359031) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466419) (lf 128654940913716) (lf 1466419) (lf 1466419)) (lf 120410416439491) (lf 131407411962027)) (node (node (lf 4093878293) (lf 3539301) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 131956697071716) (lf 66524279119913) (lf 66524279119913)) (lf 12470386349580669698066) (lf 69826438291535)) (node (node (lf 1026919682362613892) (lf 12482723845) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 139100906021045) (lf 139103053766869) (lf 17181909176)))) (node (node (node (node (lf 1204359) (lf 1153060608667254972) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999046) (lf 16912449541) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 11732696719070832476190) (lf 122610245099679)) (node (node (lf 401425) (lf 3211543) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 16107315312) (lf 15906250925) (lf 15906250925)) (lf 14295867589) (lf 131407143526567)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 12483035194) (lf 33538930286629) (lf 33538930286629)) (lf 14832738507) (lf 62129722662989)) (node (node (lf 4228112407) (lf 3457393) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 5839151175) (lf 9372026984762366017742))) (node (node (node (lf 319495) (lf 140203706269886) (lf 319495) (lf 319495)) (node (lf 128104984289447) (lf 12483354682) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833759) (lf 1859683)) (node (node (lf 12013707411) (lf 3309861) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 126454038577176) (lf 11879702699) (lf 11879702699)) (lf 15503909063) (lf 15638257833)) (node (node (lf 828750302635278484) (lf 3178833) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 846777897163456660) (lf 138552693194836) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 139104127639725)) (node (node (lf 10805829789) (lf 3375485) (lf 10805829789) (lf 10805829789)) (lf 103916399648939) (lf 5839167513) (lf 132507192107217))) (node (node (node (lf 630829) (lf 3227907) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 16107233392) (lf 58827831877675) (lf 58827831877675)) (lf 1153025970829459616) (lf 1053968771944571074)) (node (node (lf 99516339626131) (lf 3178801) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914660876304) (lf 131952670539816) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 127557309087880) (lf 13355938164705535475786)) (node (node (lf 120409073868947) (lf 3375457) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530070) (lf 16644784248) (lf 855785096552530070) (lf 855785096552530070)) (lf 62128917192781) (lf 69826572574827)) (node (node (lf 29140078370853) (lf 1106053) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 122060489179290) (lf 9445818463007429755056))) (node (node (node (lf 647199) (lf 3195149) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 12483436602) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 130307497435301)) (node (node (lf 47832447049751) (lf 3522871) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 1071986469458690218)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (node (lf 12416639157) (lf 128658296356966) (lf 12416639157) (lf 12416639157)) (lf 5704933397) (lf 132507192090855)) (node (node (lf 56627600613411) (lf 14362001413) (lf 56627600613411) (lf 56627600613411)) (lf 12685058205) (lf 139103053717709) (lf 2072701)))) (node (node (node (node (lf 1089541) (lf 210015244632126) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 1187847) (lf 31338833174565) (lf 31338833174565)) (lf 17114325179) (lf 140202699579551)) (node (node (lf 1450129) (lf 3162395) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 16912621692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 1044962122311188646)) (node (node (lf 2214797333) (lf 3293509) (lf 2214797333) (lf 2214797333)) (node (lf 11363446580124630417428) (lf 131953878499386) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906513101) (lf 68726792429645)) (node (node (lf 10805829783) (lf 3424627) (lf 10805829783) (lf 10805829783)) (lf 9150418326558640242840) (lf 52232641470535) (lf 9372026984762097385646))) (node (node (node (lf 1368199) (lf 141304358969585) (lf 1368199) (lf 1368199)) (node (lf 101716168319113) (lf 14362402902) (lf 101716168319113) (lf 101716168319113)) (lf 17248542909) (lf 6778806307)) (node (node (lf 801725406134829203) (lf 3309863) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11745452199) (lf 138548666662936) (lf 11745452199) (lf 11745452199)) (lf 127008023109831) (lf 16712016101)) (node (node (lf 1269787) (lf 3195219) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 125358687682646) (lf 34638307680295) (lf 34638307680295)) (lf 14027448519) (lf 139104396091597)) (node (node (lf 2617548835) (lf 3473789) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 8120967253) (lf 141303419363537))) (node (node (node (lf 1679505) (lf 3326211) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 16912539772) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1597507) (lf 1603340847750594628)) (node (node (lf 117108525703317) (lf 3309873) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702697) (lf 100067638165556) (lf 11879702697) (lf 11879702697)) (lf 58829174300739) (lf 13355938164155175485482)) (node (node (lf 981886983952621714) (lf 3514795) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 15435874400) (lf 1515577) (lf 1515577)) (lf 16174948559) (lf 62129856897103)) (node (node (lf 88253503491431971867082756) (lf 10200743941) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11658617006051033448476) (lf 53332555767837) (lf 203416228479026))) (node (node (node (lf 1433745) (lf 3326221) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 14362484822) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 1062975421309026468)) (node (node (lf 118207768879251) (lf 3391803) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840803) (lf 14631223350) (lf 3959840803) (lf 3959840803)) (lf 5436448843) (lf 1071985919098699946)) (node (node (lf 12684894365) (lf 3441003) (lf 12684894365) (lf 12684894365)) (node (lf 12416639145) (lf 139653412798566) (lf 12416639145) (lf 12416639145)) (lf 6241820741) (lf 140203907735783)) (node (node (lf 56628003266595) (lf 786437) (lf 56628003266595) (lf 56628003266595)) (lf 139100905971885) (lf 1135028616763703452) (lf 208915598639164))))) (node (node (node (node (node (lf 548871) (lf 141304224522429) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 15436128358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 34638576148511) (lf 69825498701903)) (node (node (lf 1433759) (lf 3293455) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 11953940561512599404548) (lf 1612349146651181094)) (node (node (lf 118208171532435) (lf 3277117) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550856883) (lf 131953610063926) (lf 12550856883) (lf 12550856883)) (lf 6241787981) (lf 62129722712109)) (node (node (lf 8117414157133615939732) (lf 3211631) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297241) (lf 136355548954736) (lf 136901614297241) (lf 136901614297241)) (lf 14765695172) (lf 140203773485287))) (node (node (node (lf 1122437) (lf 141304358887615) (lf 1122437) (lf 1122437)) (node (lf 10920724715757726105608) (lf 11274616839) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17114325151) (lf 1144036915261587614)) (node (node (lf 5570207763) (lf 3211553) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 100065759117336) (lf 7449485359) (lf 7449485359)) (lf 12027664488512300269574) (lf 15638257893)) (node (node (lf 88520954929289) (lf 3342663) (lf 88520954929289) (lf 88520954929289)) (node (lf 103915996995733) (lf 14631469140) (lf 103915996995733) (lf 103915996995733)) (lf 1695823) (lf 139104396091627)) (node (node (lf 14966579355) (lf 3424633) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 14899929286) (lf 1657386792662171696))) (node (node (node (lf 6198790635083801870468) (lf 17249050865) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 15301640199) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17248526521) (lf 106993846205060452603936802)) (node (node (lf 46732801155093) (lf 3457321) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 116559507521576) (lf 16040583343) (lf 16040583343)) (lf 15637995657) (lf 16175145129)) (node (node (lf 120407194837147) (lf 3408215) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 138552827412566) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714443) (lf 9298240007368016167084)) (node (node (lf 6644097059) (lf 3408255) (lf 6644097059) (lf 6644097059)) (lf 855787295844155546) (lf 122610379350171) (lf 141303419314385))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 11274616849) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 130307766132963)) (node (node (lf 7822230220957683957892) (lf 3473717) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686381) (lf 12080382004) (lf 16174686381) (lf 16174686381)) (lf 120410282221763) (lf 130307900334251)) (node (node (lf 6241361947) (lf 3391845) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136297) (lf 17046683744) (lf 66524279136297) (lf 66524279136297)) (lf 5704933395) (lf 61030076833839)) (node (node (lf 125906229502117) (lf 12080685108) (lf 125906229502117) (lf 125906229502117)) (lf 16980091067) (lf 12839366271999003951132) (lf 141303956185273)))) (node (node (node (node (lf 9518817198302440767492) (lf 140754468700348) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 16107217008) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672815) (lf 12913153249393488019486)) (node (node (lf 1187857) (lf 3195157) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 15704342545) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 128108608643239)) (node (node (lf 7895918115861830975622) (lf 3277119) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 116560715481146) (lf 1482805) (lf 1482805)) (lf 7315628109) (lf 68726792478797)) (node (node (lf 2080595991) (lf 3375473) (lf 2080595991) (lf 2080595991)) (node (lf 101716973658265) (lf 139654620758136) (lf 101716973658265) (lf 101716973658265)) (lf 120960574849172) (lf 140203773485231))) (node (node (node (lf 1105927) (lf 140754603065534) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 12214255623) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866543) (lf 6510321745)) (node (node (lf 82814444134824463330082835) (lf 3178789) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243495) (lf 14630977560) (lf 4228243495) (lf 4228243495)) (lf 15503777987) (lf 132506789404841)) (node (node (lf 101715094446217) (lf 3260747) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163571348) (lf 128657088397396) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449747535) (lf 130307900350669)) (node (node (lf 8191210140627843104918) (lf 3539321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 122060220711062) (lf 1657386792527724592))) (node (node (node (lf 368645) (lf 3187075) (lf 368645) (lf 368645)) (node (lf 8560118009301034107016) (lf 15704342535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17248428193) (lf 15772475619)) (node (node (lf 86321931657363) (lf 3244331) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672361) (lf 125355600674856) (lf 62125695672361) (lf 62125695672361)) (lf 114362498449544) (lf 61030211084331)) (node (node (lf 102815008776339) (lf 3342685) (lf 102815008776339) (lf 102815008776339)) (node (lf 100617327796375) (lf 15436824678) (lf 100617327796375) (lf 100617327796375)) (lf 8781650092566125297862) (lf 9298240007367613317292)) (node (node (lf 29139809902627) (lf 3539327) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 122060556427418) (lf 8892402629997261095088))) (node (node (node (lf 385041) (lf 3227913) (lf 385041) (lf 385041)) (node (lf 128655344107691) (lf 12214255633) (lf 128655344107691) (lf 128655344107691)) (lf 13356277955) (lf 130307766132933)) (node (node (lf 30238650343447) (lf 3408183) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 131953475846196) (lf 3691421747) (lf 3691421747)) (lf 129206509461699) (lf 131407411765419)) (node (node (lf 6241361941) (lf 3359079) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119897) (lf 136354743648356) (lf 66524279119897) (lf 66524279119897)) (lf 1744981) (lf 69826438291503)) (node (node (lf 1026919682631049348) (lf 12483338298) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 139100906021037) (lf 121510733455517) (lf 16712007864)))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 16912523388) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12819325111) (lf 140202699612367)) (node (node (lf 663569) (lf 3227927) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 16643981329) (lf 12684992677) (lf 12684992677)) (lf 15369609413) (lf 131407143297191)) (node (node (lf 13745439023113) (lf 3178821) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538930286613) (lf 125356808634426) (lf 33538930286613) (lf 33538930286613)) (lf 15906480331) (lf 62129722662957)) (node (node (lf 6375596055) (lf 3482023) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 6376054855) (lf 9372026984762366017710))) (node (node (node (lf 581639) (lf 141304359002361) (lf 581639) (lf 581639)) (node (lf 128105521160359) (lf 14227767303) (lf 128105521160359) (lf 128105521160359)) (lf 9371806279240076607646) (lf 6913040483)) (node (node (lf 10403111059) (lf 3162407) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 128653061865496) (lf 11879702695) (lf 11879702695)) (lf 118211393151171) (lf 136905372803301)) (node (node (lf 828746454143238280) (lf 3211601) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (lf 7449731143) (lf 139104396091621)) (node (node (lf 10805829785) (lf 3391869) (lf 10805829785) (lf 10805829785)) (lf 103916399648923) (lf 8120967255) (lf 132507192107185))) (node (node (node (lf 9887797121271134814212) (lf 3260675) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827026554915) (lf 16643981319) (lf 58827026554915) (lf 58827026554915)) (lf 1153025970829394080) (lf 1876069)) (node (node (lf 117108525670547) (lf 3211569) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524526761) (lf 136350717116456) (lf 97318524526761) (lf 97318524526761)) (lf 127557309071496) (lf 13355938164705535475754)) (node (node (lf 837756402579759250) (lf 3408225) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828762948696850582) (lf 16913219708) (lf 828762948696850582) (lf 828762948696850582)) (lf 12396644407632502292496) (lf 62129856929871)) (node (node (lf 55528357437477) (lf 1187845) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860061) (lf 1810525) (lf 811091))) (node (node (node (lf 647215) (lf 3244301) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 14227767313) (lf 3020251173) (lf 3020251173)) (lf 15235342531) (lf 1062977070778040516)) (node (node (lf 84023517438318590189256710) (lf 3211577) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (lf 1053955576194228418) (lf 8781713157805590528170)) (node (node (lf 12684861595) (lf 3539303) (lf 12684861595) (lf 12684861595)) (node (lf 101717107974313) (lf 131956831289446) (lf 101717107974313) (lf 101717107974313)) (lf 51132995625029) (lf 140203907735787)) (node (node (lf 30239724216359) (lf 14362386518) (lf 30239724216359) (lf 30239724216359)) (lf 16980091061) (lf 139103053717661) (lf 68726792364093)))) (node (node (node (node (lf 73733) (lf 210015244501054) (lf 73733) (lf 73733)) (node (lf 31339370061863) (lf 1105937) (lf 31339370061863) (lf 31339370061863)) (lf 12819292335) (lf 1144036915530088654)) (node (node (lf 1712273) (lf 3195163) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 17046683665) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 84626873552489231146975240) (lf 3342661) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11363464594523139899412) (lf 136351925076026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738501) (lf 68726792429613)) (node (node (lf 12819112095) (lf 3473779) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 47834326425623) (lf 9372022478413690945710))) (node (node (node (lf 1630343) (lf 17249067257) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 1785863) (lf 128105521160357) (lf 128105521160357)) (lf 12819308721) (lf 7181492323)) (node (node (lf 1220629) (lf 3326247) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 139648178307096) (lf 12819226795) (lf 12819226795)) (lf 8486466157489704943750) (lf 136904835899561)) (node (node (lf 32437673631771) (lf 3227987) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 126458199326806) (lf 34638307581975) (lf 34638307581975)) (lf 14966989007) (lf 139104396091565)) (node (node (lf 2885984291) (lf 3506557) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 6510256153) (lf 141303419347177))) (node (node (node (lf 1286277) (lf 3350935) (lf 1286277) (lf 1286277)) (node (lf 10994736874783114616866) (lf 17046683655) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4765294659) (lf 1603340847750594596)) (node (node (lf 117110136316053) (lf 3326257) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 102266661453876) (lf 132503030849705) (lf 132503030849705)) (lf 1486230763086635074) (lf 131407546245347)) (node (node (lf 1286173) (lf 3195235) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 15704342624) (lf 31339772813353) (lf 31339772813353)) (lf 16174948557) (lf 62129856897071)) (node (node (lf 88255274378863047984037892) (lf 10201636888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11658900734477227884572) (lf 68725987057741) (lf 1859763))) (node (node (node (lf 1695889) (lf 3162383) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 1785873) (lf 4094042157) (lf 4094042157)) (lf 55530505150531) (lf 1062977070777794724)) (node (node (lf 100615985504407) (lf 3440955) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840787) (lf 12214599734) (lf 3959840787) (lf 3959840787)) (lf 5167996997) (lf 1941613)) (node (node (lf 14832378013) (lf 3457387) (lf 14832378013) (lf 14832378013)) (node (lf 12416639129) (lf 131957099724906) (lf 12416639129) (lf 12416639129)) (lf 6241820693) (lf 132507192058063)) (node (node (lf 56628540137507) (lf 1089632) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971869) (lf 1135028616763637916) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20341978183179535c632786989adf25943ad88691386208a6b6c35d0fd935ae6b387f89ad30d743f74d67991e26d26b2c9c512c925264d489489ac70e4c3f64d6198aa25924b5c96b103a21944e54d5f80f2104c487c8851312243a6aec1f10d1524164d989049ab7192c3f04d598bda204a671c4b70922338a690c52d1a41328e1c48ca29aaf0b742284d5586060f84196488987120ba4228485f80f2217c4444d31910a21644a8860e9a3b0f4c1d44d139aa2206a67cc7df0de933d60aa85d499e728146a48a00997b0bbc18e4c7986f61fba08dcd31023531be1f68812919305541e548c18e7201aa433c3f7101d046e08d8cf2867f219c464411b93ea046c07588c11a36279463989e905de31e419f8cbd118621844718c6e98f303ac08d88c119ea344a460c83f109228645068c5d0b5612c42d48a05093e180c3ad881b138627244348863118225cc63c89e919f21a2a63cc38118f21fbc0f88d1c9aa71db440d48c5935223126a8cc8f12c9353e1c28d4d8d921fba6a5cd410ff9352601280231909351e24c86769a8b1cf468a4d438846329a6a0cbb311c934fe3ad8d3d8c6e1a1269dc6370d1134e631b875b0d0d335620b8cd49a6f083434d4d35860e10b41e24d338c0a207a698c5b913f934be68b88c29a5b1e444164d2b896a1a624aac81b191e2552694c2c30119349e35587e89a4b127c3424d2386f61fb2690c52f1035347e48183de997b008c00f87ed072e32f268ec023003e1b2465e4d1b871a1fb264dcc9b0fc934664dc88e29a0b33fc40d4c6f8046008463787ec99eb33d46828a109a2f26e44b34d158e7e01aa689c023003e1fb41c6839713ca2784177822706822f3c4604cf98b5612d450281fb13c233e4688c3970fdd226e4ae889a9a1f1f943ad8c9298d331a440e4d0d8d861fa2685c3cd078934263b2868c9a0f12542c34d058fd233e662e8cf89a07218c4d34d0199fe207a44ec9b1113933fe4e18cfd90d233ee4d187e499f3281436481fb13c133de43189a70fc9325e3648c9699eb170c4fe4cf393fa33c62e18a1099df207c29c881c99db0f344074ceb8c360232674c3030789227e4d9889e99bf0c1c66f4ce78e263142672ccdb11c1338e270847a99c313cc2e94cdf87ce0f1266ec7611035336e43489c3103d3366174845899af0fb41e24cd5860e0d52669c32b0cf933460f28ccf8d8219e2666c9ab181e1a1a665c49b00d53326180837b06a9331e43288c6998b1f7447089c51331330e3088cc189e2175265fc74300d532f611389e099771acc65cc3970fd532de44f89b3112932d6301881a99671df44174cb18bea202a657c9b9136d32b620e8bc4995721844b84ca98c0616a2653c30106ea0d52641cc83118d329630a85ae99470ba422d4ca18ea21a6a64fc4f30ba923ae43388ea993b0fe40354c9b934a26e4471831c993321143f64c9787221fba64acbf911cd324e40e8c919346323e4e289c2991b1a14645cc55134532264d389a91325321e30985ae990b18dc3304c83932e26aa640c9d1003a31fe184801a9177268445d4c7d87021faa63dc3a711f721a447d4c7993ae27441c083590842107c0464c7785e231d60118021063931ce1c087ec98e3126426b485380f2214c4404c6f871a0c744f24c6d8d4a1fa2635c72d1019214e429889f028531a64d489c898cf0e3442487ea98cb12d434e4c63910624964d089249837306c4714c6187ee116a62fc30106f60d5a62ec4b50b5523464c488d098b70bc41e9831898b30bbc1af81fb063a1a2462bc8e118ab27144b74c538a3e01aa628c6370cbd313e38c871b00ad31361f9806a985314546144c4b85420972624c9291362245a623c67b0cf2148439d806a9873152c61c4c458f26152c0464c438c721c0436b4c418efe023261fc7750df930f631c87090da930ee4da8979938a25e261cc2c7011930de41e882c986b18e436e4c338a2e0a3c0354c318c9a006a617c83b105d30b63a98b5c98570f9c4074c298a2e202a613c3b70b9d309641d88309847098c1e34c21886210bc0464c1f8f0620e44164c1d92ce306e4dc89a498331f945b14c1781ea03cc6064c159562031c5734c1386821a1c608c8f3181f265c4ba4c0d83fe08045dccbb9001d302e36487e898130efc2ea4c07839a19f2602c4310c3a20d2601c3b50fc1300605f831c97ff0f140d685ce97fb05542e74bfb88360f125fcc86512d52fde078834297eb07ec1a04bf38a461bca5f8c5a7172d2fbe32787e097ab003c0ed8bd497db17c40354beb8616006a5f4c5f30ba52f9e37a86fd0536145c0354be58f1e1e340464be391022f8602b8bdf90a621d25eec7530d0d2136426800e97b7194c27986fa97b3194c00d4bd7801e2f5602b884d136221ca5e9c34117a3268c5e7c9c511d92f3641b882c97971cd4399806a979313c45e3c6170b992f1618183e107892f0e3ef8ba89783102440e4bbf896a169a5dec4ab177713b423d4bb980f221444d98880976f220403c4bb58ff22ece43189ba976311cc23886f2975f135426985190ac12eb61c181389757040c2d54ba9841a1a725d3c0d90b192e9606f858c97472e5c5d0c4990b0d2e7e59e85b716b52e5e5cb8b9d97362c942db8b28973716f45ccc5b316752e5e5998b450b622d8a5cac157002201aa5c9c029016605d40ab807b00d5) (ReplayFast.packedGroup 6 0x397454e8aa10c06175c1ae8e5b13862a6267dc7e50e262ed24e1c09d013633ec43489c3103e100c22b83cd1ccd396e53887e91d0616ac24f8e5b15121adc35286bf152a2a34534875b03f6206c714868a9cb73a2472d838d14d93a264e189c910d2218c4da89730ff21c4c54a86c50d5629a45468de18c6e3782741c7e906ba29c40758e8315123a1e3618e3d152a2a34389875b0ff238cc742cc5513693a0e35b86a50d7e2a545468a690eb607ec40d89c910c623c44b983451d031f643434e7f80f6288409280b10219396e177835d013a026c40f840308ae0e5c1e68a690ffa07644e088eb0631300e7328dcb1cba180c2eb807f00f618942e285c71cb6300c54c4e7d8f4a39ee4e18e1b938a263a601ca7115422a744248a9518061f9c1cb838d1cf6270c43489b50ff21bfc389870315122a443258e1b0cf139ee03e8a21103638143a8875b15222a3432782110d35300e54a8aa1153a1fbc73d87f9136a21a44e1881f1806100c2048bc514e939ee54a807f00fa1bfc389870315122a44352864b1cf31e743794e5b9b9601fc03d86250b8e17145428e6514e2397454e8aa11c16180c2eb8e751cb6110422387e500fa016c4d189a510d221844e189b71036207c3fc875108121bfc53a83c5078e1f7c379826c9cb7170c72d4e7788060f342284e75813602641ae836306d229b45328e7381be04ea738cd670ff939be3fc8e6d9ace206a732ce6515322a147128e6b8b862992734cbb50fc9399e3fe8cf799ee26ea72dce5b14c939966e58aa11cba2a7470586030bae01fc03d8a2113b60e043f787ed0c4a17143618a951cca0c043f08e67079a10f4664810917b22a443818e051ace1ffa733ca2113b60cbc19680d9039a19ac5ec8a891a262a42732ca9d013a026c5368c03138621a44da87fd079a0f4c228841714e9300e04e809b00b6016440d881f1c0a1d443ad840315222a34228864f0dfa300c2004e63813e02743f486ab0fa21adc54686ff1c6e2a22730c3810fdd397e04d809902060e1c09c4e5d9c1601fc03d85ed0c49396e705809f0136026409c813b0b4a39662c284ce9b83027404d883b1b81395e3a9863f0d09395618383c29c0f127c7034e53817e3932728c0eb0b55393e06c83329c9b11f42c64e439c321f8271bc1d918a135966b288ec9c17017402c8e0b1c6e184c2fd4e379c3a29e45428e371c862a52725c6ed0795391e3618a989c8b027c04e88430d561f4a721c5bd153238fe4218d0c9c6f017402c85fb0b8a382c5428e1d14f238dc5388e3f15421e84301809f013201fc03e805d13b638f4546879d0eb6391c5488e45151218dc721849d099e127c3428e4992e6218c4e4881a9c8701f402d86531c861bf2723c75b0c7e206c4e189c910d2218c4c789731c8e1af43648687151229a43808ded1a25391e04f80991a4a1352722c07d00b61cb432586fb1c871f84183826a9c6f2a8453c86031c6d390637f865c98c7129c63180789c6f38dc71fc5bd153138de71b8a8d1c7b027c04c8e3b896a1ac426a4e378eb6206c4e4886312e638dc2de8a991c661fba71cc5bf14c938de1ae875b103627244318973138621a44d187e5153238cc42287e89c6b031c18e4e338d7a1b245448a690c6e38c60fd8686995707ec3ee86871956266a717c3411c5b2724715c9a911e138a64e48e27935225ca712c09b0132388e081837f0271388604d809906ba0dbc5328e1f820604e270ec05d00b2180270dc05b13b607a270cc0190ca9385e23b847309a1385651089db0ca2006a709c3011c2319243f04e0f83b23212706c49f099d382e53e8e0994f216c45424e078ea21a12702c7551035344e31c87010eaa344c32f4e03870229c2700c3910fd537fe60e865e9bfb18e432f4dfb89ee17526fcc839101937de32a87e09beb270c43489650cbd37ce3b286849be3181440d4def81e229926f6c21b0f4d2ece5d989689bd7100c204845707ce29d26f4c7650d0d379e1ba845a9bcb175c2c748598ad221322f4c05710f221644a685e89bc7180c2e64de183f61a226efc5650ace2f5a6eec3050035376e38487fa9bb30d04634cc6911e1375e31c8dd58e021972428c9b310a12f8e5f180789ba703c41a24dd185de0d0a6e7c6dd0dae140c26f4dc3813a026c1b18dc29b9b031418d4dcb8c262a026e4c6030b9d21ce43980569b8f1f3c54a4bb5976a269a6e2c41d08ad213e20183c2909b213c4264dc394e2370621184589b7f031c18d4dbd8cba36ee5da89689b7301e43b8888712a6262a6dbcc950cbd24a64d889289b6b11c4289849c9963211c6d98c9d0e7a32c26d9c80f101a17dc6a24db18ffa26d443489c3178136be05c810c9b5b08341264c9d87f632726d5c37d06a536a661484f49b4f20b441884271871360e25e8d829b4b12ec34c869d0f0208426d1c51f093936766cc87410e8636726d0c6490cf5367e6cc873f0e7a36765f6806b1b370fec4074d99901620341fc8bec9b2f06740d4845697db17cc5f64d958f06364e2ae87d29b23108c4184d8f87ee0cba620c4b30d31231e3c08c4090cb231c4328d8d93561f926c5c0df026934560bf85231a293626246867a9b0f0b141264d85896216b26c1c77f0d31360647188611aff26943f24d7d8ea234126bdc4091a6535e65048709140135de14b806a9aeb07c434d4d73901e)) (q (ReplayFast.packedGroup 6 0x1d443b28a910c963aa2047c287079a29c42048a75081e10442018a1d011e275c31b871d1d921db440c8079110221fc4d989b110ea24d402b816b0ab218ca764c09d0136114453886870d0a07ec24f8a690b5e0e547644ecf8c7e1d947184e759cea03ac7674e75951a39d45384cfd99fa23b273ace5b15422a74540807d00b601644ed8a2100ba175c3008e750fca26944d389a3137226a44e289b7139223b43fc87fd103a0d1c1a186ff079a1d443b281fb05da0bbc5488a6914da0e24754832f01b22f6277cc0d9065d3bc648a88f49ddf2a2432586769d531f8437986f509e63aa2765cc0f0d09396e5408ecb1daa2a543ff805900ba2a143008eef1356265c4ba8ef10ea21df472d8a8d1def1a1477ac49f0b4d3bce00c80b71bf53bc63ff8ed5152a21044164eef8fca170c73a85a914ca040c5384eed8baa1bc41e44eeb8de20f2a774c75b0eaa2a343278a909dcf01ec02c8ee58176055a63fc9db144231fa771c3010fc13b563ff8ed51dc316a40818a650b862a1276fc3070fc13b763a886f49dab1ffc76a8bbf151937764ed8a211bba1f8276cc2ed17dd3b565388ecf01d63b3454e87ff0bae169c76a8aa11db61f944d18ed9138a1d444768835105a100c1a182f710c229d276dc05900ba39d43004ed9893e29c403d8a211356265c4ba86850d1618d431b81f103f62a245348ed91b5e1f8276cc09d01320e54360824c9dab127c538809d01361d6c76a89a51356269c4dc8997135226dc4ba89c90ffa1a2c40e8bc1079a07ec2018a7514d23b2476bc39508a13b564ed8a210fca0da453280fd1da712b400d4ed192e21c4c749c9b91d253b3e3ff85a89d9b2a04765c5ed1d322a12764c07b14423b1e0868daf1d8b02dc1e24ec397b21f82760c1d906393afe41c877d10593af604f8099144201fc26a84d7091612fa75dc30d0fc1380e3648a6912d225cc71b8a6d1a4638cc5384deb813a026c2018deb1c061162722c09f013a1d443e88e450e4e2a343b28a909bd7027404d8dea9d7334fc714881e9d6f1d6c3424eb59cea38845384eb3887a0cb2758c40306a53abe1818d5a9d5b1af46384e9d813e027474e4eab932e2652754cbeb04d53a9e18287e09d4b1cdc04f809d10861adc3ea4ea38c920794354867a9d431c046fe4c61813a026c1c68c60982f0d0c60b83409107220c03c4e9f8d4619da6fcc7371bf13a7639b87d092bb20ec6c8495b92ba256a74dc07b1442037c06c810c98631c0c3fc4861883a2182431c7ff0bae01fc02e886310d300640aa8dfa90c718d451089db1c2a2a344318c311511218e54887530e06027c04c87f9136a26ec434886312de25a4342865d093e11f42674861907e2182747ce9717d5218642088609cbb17b45cb4e0b98761b5a430ce5d0ffe01f402d883510c20f0c70587e090c32a641818a6d060e29c41b1830b1442276c5f587df05da1ffc41a87511cba01f403d805d00b601645428e8f100a3a6c2fd8159078e09b437787870fca268c4d2886910c225bc4718e9d092619f40e6831d017e163274eca8d151218dc342849f091611ea74dc5ed1d3316f453c4e9789e62f6c1e085d49d1f0c0c536830714e20d8c51089db17d61ffc2eb805d00b22a7430085ff1d1e13cc2ea87e5078226945ed88610dfe3a4e4db87f89d1f2a741818a6d060e29c41b18a2113b62fac3ef8a950bae01fc03e805d00b61e643a5826d078e33ec2e48a89092619dc348847a9cbb1ffc2eb807f00fa288402e805b00b2276c4038a9d1cba1f7c1838beb06060edc41a8a7114da210441f8a95153217fc1b185d509e611c43cc874b19f62a2433e86770d5207a272ec8070ffe01fc02e8059108239742ff4e738e26197272ec8350fc2397400c81550baa0f2c37784f69cbb01fc03e8a2113b638545ec87989c171bb41364c03813602641c98e72938716e454247ff9806397454c8e9114e220fc7058a9d138629f42eb87ff0806107453a82f71d26398c3fe8a6d079a0e347474e93936a21a447687ed1bdf0d741cc8def06851ffe4e18a7d1806397454c8e9114e220fc3ff8a95013a026c22c845706ba0e341cb8399079a29b45348a65105e0bbc07887511d2626d44db89bb10d2218443188ed132223941a2831903f607340ec821b151a2a243d386a50c923a5637f86789d270f347058a9d0bae1ff2748c83f013a026c211838108b13a3e04e809b08a220a422d4e6594ca037c1c5813a9cc70f4c3fe4e5d93863a0c53e47ff9806270c53e87ff107a2a142db8a988fff382c60189c314fa175c3ff4c71813e02646384e478d861f4a3ffca9d013e027404d8e6514e2398c72e845908b620ac1e687d30fa21bfc3ff89b710c2269472387e506ce1b1c5344e5d871a0e2c72e4e63953a027c04e809b00b601645368e8f105610743e88a7508021bfc1e9845b100226ec7418863153225a41cb8e6314d13a3e7328a7114da0bbc54e809d0136116422b835d079a1ff44da8e8310d22a644768397073220bc5348a650efa03c45468e8d83f60d12745ca910eee1f42741c5b71509399604e809b084611641c0837f1cbb2a642dd8a649cb71df43bb8a8d0c7e2a42705c9c31c1601fc03d85ed0c41300e4e1807f00f6189a4e1cc031cb6270c3f68a989387300c7328a711b96397454e8aa11c16180c2eb8e751385396e6018e651b96) (ReplayFast.packedGroup 6 0xb2c0f882449ecb1c4c4b38969137226a44c889bb0f4a18bc3fc4f618ea23cd2490c75b0c6e27244e58f611352265c48b896912e626544d8865d1a7e1e94490845f0a56129a769c75b008a03f47b2881b0c063b4c2d34f658eb618dc4e489cb1352265c4b48973132a197469f87a508fa3d8e24f8f569ec31d6c31b89c9139626a44cb896912e6265432e8d3f0f4a141422f84849ebf066c0b981ba9ebb125c0354f5b8bae30c27accd5515c13d5e2a884ce9e933d246a78b329eab1b143f54f539a723d463d28e1b9c3625ba7a7c611164d3d362dc8b289e971b243f84f4986fa33543f18b9702063d1e55585c316513d1625b85a69e8713bc23d4f4194f227cc22c8451108e0f341f283e3166a1fec03586ff0abe1f3a79fc48d09a53cf63d38f3b8ff632bc4c84f39892e19da79bc3cb078605dc5f34f35906a3cce3098b2691831bfc3d747478e7623023a2c74500d21d1a798c363082e2be2796c83b166a2104598875114ee28dc7968ac70d6a1b045968b2b0c6e1c4c32f865d0d0a1e943d3845f0a5609f416884a711aa3cbe4d889209e5b1d440fd8b2d0d4e1e1c5958b2f0e2618e43d3821b0cbd3cae32f86650c761212794c20d06a53c9e4d489730d0d3b0e51c89f30e023b0c5974f2585ee10241d44f2380ce01943a44f218bda203c78fc5cf0b9a0a6c0bb8c2900d53c760d481ad0b513c6e208860d103d39f673e8bc091eb1f6447a881c9837306c18c4f198bee17d4035423d847e08f426b4f17888e10f41a944c7898e16aa78ac7e519161a22789c331065a06040724f11884203fc1aa4f0f805a19ea786c6c51c013c2e41e8d0c9e13266c3ee4c1383f618fc6094f0783f6304a694c03d1a513c163c2842f105d36ce6d98f03805200b42c64f018d6e1fa277fc1a90b513bf6520808c9df71adc33f4eed85e20bbc57b4c21811a30847764eef886a3bb630e88309dab076476a8e369dc329640464edb8c6e18e45ba487f936221fa76acc9506313b3623884f69ac31a146b0865c9d9700a40c08d449d9300a4016858e9d5306042c54e9b883a20d2748ca8510c62a642db808e930b26c44c24e8f8b262e5a743c2f106313876216835a97b3073462848639502218c5ec4c7f907a1fa25eccc7f152a023c5ec8e1d0b261b0c75e4e158e121fe263fcbd9151a1ffc70a875b18fe20fc5504e158bae2f645468a9d1c3a3ab454486370e263854743847d1b793a264dd87f89c2b2f6454686370d0a25c44dc89b71c293a1e04f80991c19396e31b8e729c2b175c54e8e1d1c2a1fe438984991511385670a87f90e261af45444e158ff230c437f87131dde2a426f7c301065d31fe3a8875b105a2a825ecca8117b2218e2f68a8510c6023a5ecce5b150a1ac45ec864f1502023c3ff89db14421f841768e8717d631fc53a8a710fde38545508d7b081227247158dee9d0f193c02d805d09e6175477383c11d2e30fc3a74e5b950a2a040478e5b153a17b44314e5b80b201743fa8ead0c0138565ec87ff1c131e1c742494593522512701c3c10fc137763c3882c97b31ac43f4884917b1300e2dc8a6497b32a444eb808f0bae20fc5428a9d152a1c0c55086051ad638124ebc08f150217b470448638b6229e2430c9a912d1023e5408a7d011e2a6443085ed14f22a144318e5f1c71218e3ff8a8114fa023c54c88610b4e127c2d485ed10c629e247acecb1395218e538807b144201fc02e884518c21fb45368399072e29940868daf14d2031c77987e10c6a192c3278a89151a076462c486193ae29c454e8a7d011e2a643ff805b00b2175c2d480eb1c3a300c536886110c629d42008e63137626a447888f515422f642018dc7907e20c25ecc2ef06860d744e7c83f0fd923d653a8e63137626a44788a7105de027404d807d00f6205c204843706860d74228486395021ffc53e85a90b4e027404d89db14422fac23a846f0baa16341db83bd1cfe1142430c5d71502023c54c8a9d13ae29c43ff8a7d0b52387460185a7013e027403e807b00b601644ed8a2100fe017447a80fd0fc2273c70a8bd902ae2a345488ead15121d3438487f9137626a44308aa10f3e3a1c4318dc690c3023c54c87ff10c21fa441687511c0528764248d26939f28743f048f594e229b417785a901d601f403d805b13b6288403f805d14ca04341b080b71bba2a8472d834311de23d44dc8915136e273c73187f90ffa207453a86ff079a1d444348eed1d51396e03f805d1cb537762d480b71d11300e5408e1d011e2a643ff8a7d0b52275c03d8a2100fe01742eb8c031d3604346d7858d016e37745508e898fc23bcc2ea86eb1d0b20fc4164ddd8b5202dc538807f00ba377472dc4030812396c53a4ddd8b4e29c46ee8e759092346a72dc86907961f8437885d49bbb2a7424f8ddd103a0e343f783311d1219cc5444ddd952a1d6c7748a8d097637724ebca9d14fa023c54c87ff00b201742eb860113ae169a50ecbd908ee37ea4ebc3810fda21247488aa11c7a2a5424f8a8d12b23ab454449598e2634fc0b5ce850ff1023e53e8ecd011e1ffc770408f811e1ffc5df408f94e23b6c72d8aa1153a3b5454087ff13b628842eb8a8d1cea100c2048a75150a1f944d289ab134e26e44cb89a9136e25d44ac87f90ffa1bfc1e6808f151205ac76486350c7e1f847478a9082d701f402d89db1442))) (q (q (ReplayFast.packedGroup 6 0x30143f28b35134a26e44db8f6f1662259c1e6844b1bb63d043ba8b2e92cf1ad425a845112ce1f7c34e8d830b5e082c0d0808c980b29e41f389670fbe1a742d7820b1e9d238e53c8a39164a1bdc5968baf15563d2457c86b517ca2ccc1b48c050fca2cd44d289b9136e238c5988ec71e8211443ba83cd1bb62cba602c3e71809238e51c8b350e26238a602cec708a12f9635a87ee975f1ad425a8045049a135410585ab0b4e040429f808c90232cac59286f7165a1ad425a8f4915f228e453c883f108220ec5998b31166a1c4c4088aab06d21f944d289b9136e2ebc5f287df0d3220942d74baf90822cc441d8b350e263d2451c88e39d8e2ebc22848118d6a12d4022824d0416301441285a68def2c947a48af9043228e453b89f1146e29e44f986f71022195c3608f2d0fde2b8459982ef06c63dc46108b370fca26944d589b9132e26dc47189951b0e114c22a82cb05d20b8c598875b0f4e1eb437f85511eba2aac627880d1669313e1b187e51356265c4ba875b1ec2269c4d489c9132a26944dc88e305de2074208840f189d3d860ff86430d0d3d76360804503723d7426b4d8794f227cc1e683e707ca0f8c18c8b3500d6073424b87fb0dfe19fa610c82f10623d8430d804518420b746c34f718d823cb45708f4915f20bbc3f78b3306c61f944d289b911c63d9c7a34f6f8f42212a487c75d0ebe01e448784149ecf011409b8139017e113c18e8f65839a093a7b0c82f1062153430e8c2105ba114c7bc8458902320446a68f47166533ae3b2881a980b301467588349e9f28e453c8f4f011a18545934be590762cd453c8967175f0f343fd4967878a3d7c2284921895a16aa408cb2b0dee2c944f98045027206dc4b38811166a3d2c5998f6f1e922be45928a3914f2248459b88310c362ebc610836305ba2b841f0845292cf011409c8f4915f21a0451c844f089635345998be50d8e093412781f1042e073415e896706c62b84799c3030785259e31b87e51e2a269424f89b909a6259c23e866097cb27cc0228137027205ec2258d4d1666113c0db8f4915f228e453b89f114f22cc45f28b3710962fac3f2836315c20c0c5e280d1078605646aa828b17da006c0358813095a122428e84ce97d71d6c31b8219134a26ac7b389b9132e1c5438b8967132a25d469c8d3f03e2080424f8245039a198423e845f090a133c48d855113421eb446c82d097cb3ccc2d44baf8e261f947b08f668def3d2457c8b25043228e453b89f1146e29e44f980eb0dee195c3608f2d15c20bbc5d78b370fde2ccc5f283630fca26944d589a7134626e44cb89a9138a238c4ca89c911da0d0c1a28411081e07c40ff8beb15563dd459a8f650596313c1748b30989f1d6c3d387ad0e36348403c8881136621d44588c4f03be031418e4f6588a6091c1e681cd06312fae3608101008a03f412682dd011a006c2588f3e97cb1b043f78b331e922be40758f471e5a2b8436080450fde2ccc1b187e505de26944d189b9138a238c476834503e20934125844f039a300409d4baf8d8228e453c8baf105e20c430e861b18420b74162845308b209341f2812703752ebe7a48af91e5a2b8417786c101d61a0451c89f3107e210441d8b3316622cd41b187e5134a26ac4d189b9132e2714471899511da0d140f88baf1d8e2f947b28ec508a2043416582dd011230140d187a70f320f1437f864b17d63dae24686769ecb0f342248f6497cb28e453c87510ea6301441a8b2f021a36bc30d80b7079609a40464baf966228e453c8101008a2ebc126883505961d445f287a70e062cba796c1e51aa92ebe30d85a5175d1bde7a48af9147229e459586371a9a2ccc7968b370dee3dc455583690fca26944d589b9132e26dc4ca8f75166a3ddc59882e91ed6114c7bdc19d1ef30f940dd4f778eb63dca7bac3e708aa3b140ce810c9ee71c4c3d387fb05960f342294f718dee2cac7968b371a9a2ccc59289f3020201144088b3512423dbe59882e90d8e114c12783e107c607ba408c045147229e44f983e708a6115416e82e30372023403584b10ab6133c2448da30a422042490cf4915f227c451b871312422ca237bcd4d16661bdc7a34f6b8d8e0ba47a48af90fca269c4d489c91356265c4ba89a51372238c4db8f4108a21d441e683e10d0e207457081f1067a3d9618c81cd048d3b1e0ce844b1d8d3b161858ec49ea7206c4b7c6030b4d1bde5958f2d166e3d2431b8681164a28e44f9804501fa3d9459882e90d8e093c12681cd03e2006c10b84ad057a0b1426984d508fa36d423987c30cc21bdc4b28b2f138a1d944b7868692431d6c4908f67103a206c3f283390c5a3d4a7b2cb2b1e5a2cdc5928d4d16662cac7a48af9147227cc7b28f6b17d63db625685a69ed73b0c5954ed3837204ea761c0fd147227cc7618ed29ecb1d6c07e8a3913e6180c40d8ed313923b0c4d48303134e2b8479ac3630fc93cb65928f2d1e6620c2796cf4915f235345998637164a210441d8b31166a1c4c7b28aab06d21f944d289ab1372265c4b3899512ea197c0e68f350ea21e9c34382cb054607c479682469ecb3d2457c80451ec23d927b3c637134a26ac4dc899712ce26544ba865f0f4e1a1c0e68f669ed3184c41a4f6590822cc441d8b350e262ca431b8f650cbe07346aa8ae106c61f944d58997132a25d43d386871ecf) (ReplayFast.packedGroup 6 0xe40234c4b84ea312a0ddc09b037530e601f8c38821b00ec086410f8076043a088c03b0221084601e8210822700ec08940e9805203a210ac03d0429085e01e8216842700f4109449d805a12726b9c02b03dd07ae01581ea83db00ac0f641e9805607a2610c09b1ebd30160148ec697d3144c7664baf805a36d24b4c1e104d924761838f2892371d5476148e589e21732463c55b099d21d64248f548def1bdc51c8a790832106c04688e5123a21d417488c70d5e364a43acf7110e923c625e86a090eb246c5998b31123a239437b841715f2107459b8a3914f2106420d808d13e621d459a88f112d22b841b18cff132b100c40e496987ce3cb44b4880d101e3554791852303c201aa478ca7913e61d443aa8b2f0c9e23c45934969860635ca478c4f10de61bf45e583bf17d121d6599891d0dee105c57c841d166e28e453c841908360234201839f12d221d459586a90c923cb47c18ae1172e0bbc25e88f092d31bdc20e8b37123a105c57c8a3914f2106420d808d08060e7c43a8b2b0d52265248ecb29123a0e5c1ca8969166526de393880c923b247437b8a3914f2106420d808d1f6e24744728f548fa7153429f87d2934f1f342a087d4923b2474594499785961e9a48ec91b166624741ca89698b862aaa48ecb2d1662246c59986f7083a2cdc3ad88e50806247459586371e923b0c4d48969134e197c3f281cd1e623d6248ec6f7083a2cdc20b8af908063e0c7dc491b9816239637b891d11ca1abc53c8a390836246c21e8443083202344cb8d83172d265e37b86af14f228e420d88c713e61f7c327865100361bdc51c8a790832106c046855d0f9e3e647c083c8932b12cc60248f18d3a07c46ec48758e26086453b89f109661ad4602881d1392271c4e589a91372265c4b488f1136e26543fc88750a0e1e9248ec91b16621bdc22088e50886105c57c841d166e28e453c841908360234201891c92e713c432787890de524765998a3914f212cc35a8c05103a27244d489a70fca0da45cb8baf1555246e37b844117ca239243ac7130ff21fec0b887a704fe015c43c887510ee26244d989a1120e235c48d83dd1f123cac17783151e9d239637b8441082e2be420e8b37147229e420c841b011a100c596891d166625cc5958f2d1f062b847dc86bb16520bbc599855d184227244d488e511e20d0c07585c31ece2aaa7dccb2d1a1e2cc24b9c6f7123a28e453c8419083602344b98fb796522ccc363855d172e170c2588aab008a1352610c81d1a66207c3a88765164a180c59784b1164e2fae278854e92e72cb437b841d166e2cc43ad8441123a2ccc221841715f228e453c8419083602342018b2917d625cc4d489c91f6d25ce4b989a71a721f940f88369184209327dbc8210c0618145928f7b8962169a5f5cb2d0dee107459b875b123a2ccc20b8af908062fac57083631927324c3f24ec3939220725f5cb2d123a2ccc37b8441088a110c20b8af9083a2cdc53b89f1060635541208beb0fca0da45cb8aab1d8604e248ecb2d0dee110420b8af9083a2cdc201821914ee27c4424884516622cd43ad881d1392271c4e589a91372265c4b48973136e265448e8f7a9f6b0d845fb491d8eb634e431b871318a234fc100865d0ff60a0c48e497f932e25fa7d9c23109a13ec6022813a9f5f268c6478e049f5b1ba42e94f8386ba0d8c7c14fab935223927d4c1e30cf13e564d2897b937225ea440cf970ed201e444089b310ea3e54388870f00ad3e9e246847a9f4b125c33f4fa3834e0f1268ac80d1a2a203a7d0c7290e5601aa7cfc6ff0f4d3e765e5880c9f37099c1e1487f90fe01e27ccc28f04d93e5e2f083db0ff93e563fd87f907b60f642ef80569f270acc15883409f2310447c7c609103d3e3606283db06353e2e0b7831a9a6334c403c487b80ae254c43d4f898ff61e9c13f82d09f0f1c0c3fd4f858f9a14743e94f839e5a2b827c0c155164d3cee79d87a49eff38147becd6718613dee5958f798d7e1fba7bbc49f1ea53dd631a87e09ee711a4342491d88be2472428c851001d24763d387a505a2141446e848512a6247237bc6f71ee30e5c59983951e8d2f7e24f85ac93370b4402b8bdf11ad25d64d5899712ea26944dc899b0c6e1a143ee8469094d33e667c83c29edf015c24288771ebb268448d4f4f854a0a8c1a04919936624627a4c6ff0e262cd47a0c3e710193b1e059817501cd3b1602281309b0f37c46b8ce7b0f4d313e02281389843011455548e38d922e5a37bc8e30fde1bda4b3c28b078523b63c3883491c71b2437bce8f0ded204615e83ca8def3d2457c8b250dee2cb425a86b51022192479687ef0d3a2b8459981f104160bbc1b187e513462714476834501d6313a408cb250dee2cb425a85ab164a20447a58b3314f228e437b8b2d0d6a308459b8f4915f22cac25a896705d20b7459888e315563dd41b48b350fca26944d589b9132e26dc4ca8f73180b1d443aa8c0492cf114c22c8baf1ef5204659286f7165a12d440882dd12ce313e7a785ae980b35c459749679022112416e8b250dee2cb435a84b51e922be451c80eb17ca2ccc4718aab06d21f944d189c511da3b1408681a3078a1f7c176869d03e20d12471ca3914f2011408084d5011a14fc2d3481196562c9437b8b2d0d6a12d47a48af9147229e44088baf1556238c3f78b3306d2)) (q (ReplayFast.packedGroup 6 0x2b2c5408ae516ae0764178904f16a218e482c89c91f5638ac3ee85690ad631cc57e840906be0d041a18e87063a07cc07883d1019a215c44950599fc6206c7028afd0eca2d4c1c08b4f0d561faa82bc3870fd941564488876a0a7286c550904f1709414635887e8a09f40fc2fb85f5209b2f2c825cc9d10193bf65408efca0932cac823cb5b0b622cf2822cef10681410e178893ea0830e643f65035a06a2c9a81fc80b101e0fec5e5503d912e220a81dcfe3207324fc4e35037801e249a81acb4b0b622ce2819c855125940c64e48d03205f1f94816d02d06ce0db456e502d95820d8c561502b9fc62bf2814cb591696181459c502785ee0d02812c2650df1408e30d861d002d408629f854909a9407e566901d8b6e2b2280dc5550aa62f8a80ccb4116862cfc3a986d6a02f03841fa832ea02b40545618371154d40561b483671545404e23885d2a0232c143848b00a01f06840dd500d96122c7c7f18b8ea0172dbc6ed8b80a0133e84379500781161514802c6fd145209aa801c6ad0d3140062a4854508f53ffe04080850c413ff601f803b0b553fee0d581109bd318fc6f44fef9fde3fe65c2870916e53fde7f18b071c0a2c127facb8517162df47f9c7530da93fc60d381569fdf2e147f28b729fdb19447ee4feb9db63fa6384865c9fcf267c4b18fe58c7219727e7cfcf16fe1c245b64f0f80563c3a7f1c409103d37865b98adb16fa37845864fe18a9a1e747efc0870c4d188e01580290661187e31180890c3d3f7604280810c4d3f6e32987e09fb306ac0874fd78916133a7afcf831ebd3f563288698985b30b45af4fd383d60cd27e8c58d0b16147c2ff817f099604ea7e7c7030e262daa7e6c1570ba53f2e5098a9900d53f26325849309e6163c3798a290ba61cbc5c94fc795ae2c7c5788f5516dd3f165ad85c315653ede7db8fc38e262d327e0cb01149a2b727c1cf83167616ec5584fbf8ca6006a7decfb716253eee01684931e9128f62c681830b0d1ffe3ff85eb14793ee608483549f6f1fec1e98ae49f130bac14a82890de93e0e2db85c315593e064d885b713a13dc6238848f14b928e61828a389ecf398c3fc871315d13d7e5b18b450b722aea7accae715c616dc5784f5587a61c4c5268d410ff53d26186803b007a0d62798c5d314ba3c2603381569b4b00ac014833499bf00fc01e86a094c3167c1a24a5d8de628a43a74a59944a19f252ac64b0dea29465128678949b076462d4a498e9e291629085230b2129062c6858b0a3e28f62e285ef145201aa51cc0d9146b0cc4197829703d528c635887ee945b13cc23d4a298de60a3c37e4a25851607a2510c1d718a1287e3288da48037283c00d49d193ee27424e2c9f3138926e64f589b89367285c4d949b193fe26c24d4ca131351268650d89a0933f282c4cf499d93ce26724ccc9df13312626503898892c7280c4b1496193c625824afc9ef12bd254e4fd895293ab105c66f408d93b602324a5c9db1295250e4ec89428073009c01c402f93a600ba489c01d122507be01581ee808f009c0234043812200c4021408d93aa023200bc0170119005600a808c8037295400d49d1947a006a4e2ca39003526e6518801a9367297400d49b1948a006a4d4ca5900352686530801a933f294400d499d945a006a4ccca2500352626526801a92c7292400d49619452006a4afca350035254e520801a9297288400d4943943e006a041c08300350206040801a807f00fc00d403d807a006a01cc039003500be017801a9227274400d4085810a006a01dc03b0035015e4898056801f244c00748df9226237a45fc913117d01e64a9807890b7254c42d493192a624c243cc98910f121764c4885c90af262442b492f931224ba46dc98911b521c64c48870910b2684442485593422152459c9a11165225e4d0889691232684448486f934221ba323c9b30c8d22ae4d988aa928326cc4a5492b936624aa466c9b3119922c64d988b0911f26cc447488b9362222a485c9b11215232e4d888ca916f26c445b47dd93521f7249fc9b91e11072e4dc81ca91fb26e447e4915938a24fa43ec9c510f902be48a80ae9203245448047dd933a1f7249fc9990fb924f64cf87dc8c8f257c323493b92c6191a456c9610c8d15b64a0856c915724f42b6488b927615b2443c9430ad9221649f856c839722b40e5487d9156072a057c88b015d01e6443807890f3221403c405790fa015a43bc87700ad217643c8056801f2174007485b90b6003a42bc857001d215642a800e921f1d6c4874d618c6e35826d2c0171b49303601a8c0c9a2b026c68a4e438176390a6d3c03f1b4d367e4238d9e97471f8c5d14f158c6e3c52684c63f1a113cb61cd8f4a99731afc65c4f118736313a766c37f1e21335e1818cd69b870d746e14c45807e311207bc03301ed0b4e04a82d2987f193c61f42d5812a0b520d9c0930365033601080cc85a3025416841dd804607720efc02303bd081601a8204840700d41014207806a081a253c037094d12a601b84a8890f00942434485804a12122abc0970aad010e00f80428ab3025c2ac40cb8042032a763c6bd0fdd07be14581ee9d8721147a04db5871a35526d7c3891e5931864228c609b4700b46d14d93807636ba25fc03f097d158604f856081c700a407140e580520392073c02901cd0bae04e82ea808f) (q (ReplayFast.packedGroup 6 0x76486b405d8bda3b2484c805d06da2a6482e8f1f1b3a367c3018b6f170e0764689405da13217b4407880b05360f34764839f213643743018f210b9e173402e807f15322e4c86f858f15121cb45f450dda13217b440783cd10163b2486e90df21c2367439687371522381454a50e18bda3b24544904f1b3e2dac7028b6ca1bf07646c08e86a1bb17b47648a9920ba367c7028b86a1ab345c866c1d90cc9426e2f6880f079a0bc4834d069139142662f6880f10163b241cf8a691e3e0fec64e8c290a42174c866858ea0d33eac830c31b209702fc2c54ce59502339459a8ad91722418482586030c12181c3028b470fd216a43f680eb20d242645b886b70d4a2e245bd875b17820e0458550998fda418450a8a9b14b60bc40ec904107022af4585840917820d0c4778d191f5e0c7431d863d0c6e03044288b7b176e1aac3b18b88a0d30bc44e48e2b070241e4585504ba09641fc5b8506186be4262825cad9166a1f8c8349061213533961cf8ce51542433c59b4ce599ca29e44f98ac71ada412c86a50d9855a214a825ca7913e6434c3018f1f17da17cc2f890d91392412c14d8bcb1a8a0a545978b310eaa20745e0840315f2436e1c08452a09727cc53c904a9e3f203c78f880aa1b307644f98a7910c23eac74383cd101a203c37f85f31796435e6fe8b2ea1a727cc53c90d321ab367459550d393e629e40ec8d9f1662344c597904da07e17c42f9904c99cb0bc41cf85ed101e202c14d90cf00ba162c6728b931b9143462a28be8a19f17b4407880b05363b2479090cb030201ac61485d3219b02cc7f850cb8bda162a672c29b079a3b242c585870fda02fc0c0852106ba01ac18d8deb19c943262df90c78fda0e645524a8195022d2a862c7750d31430e3aa8bc0a18307646b682f1063a42fe06390bda0822ac285dc6a50d6e429e5ae875b16c12a0654090b7214d17662ee85d917c142e61b6908b85e2422a85bc5bd164d15ee18e87d70af6198285ac5bf155d42ce3ad8bc0a16311942434ddf839e07546ef4c95992a0c72857cb55215b31cc57e50ab8b5616a425d84b70c4a021c10950a796aa429c59350a98aca159c42650a78b7e410455750a58fd21fb4639839915662a9c35290831569428e3018c7181d616a2540cae518e22a02850c661176e14345f0505f83b218dc7d74a8193f62a0482f8b56a13741445bd5061a10641845c6909998e62c2a830d05d0c6e1a040ec82f10fd21fb41ae8faf138e1b0c8304c7198e22b2a842c5c3154640d60818c5c996340b456187e519223f8a638cb5918e240d46588b56a0d3076450a8a9b14b6344c5c49059171a349c3f68b7b0702421282cc1d90c720db43f289a51346345c68c8c8f0cbe41a47434cb185e242646588603169a2d5431c81d90b4e1fb424f835d1f5e25c46f98bbf169d32c684c8b4d03b2344c84d89c720b232c284fca8b14962f8a84ec2d30455426e84c8b4d03b2344c84d835d0fda32c65098a9919622e1a84dc1d90c720bc47d7509985e215bc2c9836d169a27e453f863903b21f944d28d171a3224fc32f866106320c74053870b0e1a118c1e8888b10e542460ec8faf9a2e34643308e53063936a608185a898e331c4301907f206a2d644fd8acb15022b945ab8b5506da36a45a88bbf169e1d9431f87e51356303c77b4e2183f207d45dc4c7196b241fc81a8c7116ca27fc5428acd16c62b9c6d4836d16be38845ae8e9d8eca3412710ce2119fe4262710c6a30fca3ebc5b04c71a0fe40d45ab8ae51c423c0c24c8c710b0e3c643a1867f052e2032710d0911d3a27246818e271c422a6456b908320ba2c243b2863f0d0a127c2d385ab0356040c31280470a7e12642674e219e061f942e186b9205a0db47108aa315aa413c081875b15a616ac31f8d249d3b1a0440d90610ea23a74849cf031961424684890930c92425a84cc64910361d4469550939e060bc45bc8ad1151a424c1b689c91f5612642c3858d1e3202fc3a1831d039a19fa84bcbbf18ba34ac2a681ab0c49425633d8677053207a2849ca07151a32c48305091a122272468186a716f2418c56850918d4e1ae4830508f86fe42360818354a1170f3c0ea8318a10f08ac11481bd040d36a63968da91e32202a6d4c7430c96203414b828d0cfa1bd437d84930a8e36a2839c92910e5418640d90731c0a1d945bb5035a06a41845ab8b9716b22ce435e908715c942267f18c7d15b9421e843902905e2414459385630b622d7c83b8b5ca10f192c396880b101a19dc28f81850bf5418681a907f20c1421658590839fc610241af81fb1c5a409a840c40917e941fe35e87e8a0fb0e643f9507b8286033444888a0a0f310241a150778c7e1d9449f9075938e206a839d0730eb62dfc54a8a0f209d41ce5038a8d209e2dd2838c6490d4a1a62830d03516ae2b945ac902920d62d14564836d19fe29f44fb881b209e2d0470287651686418459f506fa0c62d8a836c49308f541ae5a585b716a9418639b86a320b719246a35035969a40d482d8b5715ca40a4178906116b227e451f8a7f13f62b2c5408b5503b20db483189a51346413c68b8d19191e2d4432f831920d3207c40d87690e161c341e89067881a102c5f150658fbe0d52831c36d0fc9418631c89fb1502417e8278b50a0bb284c54c904f1701416e8148b390ade2d644fc8a3f13f6) (ReplayFast.packedGroup 6 0x367c2df8bcb17da44143aa8b41179631c455b50db85e2203440590ff079a0fe443188e117da2f3c47d89d313b20ea41d382ad10f2226487c8343015216fc07b4a91a2322a4486d88631bd6203c40f83cd13923eac74350db8cb6446437f82f121ea3f8c86d880f079a3a1c76a88e722362fe4883910f207d441e7fb8c7d0cbe1ac476d50db8cb6446487a881f08063f8c37f910711ce2fe471b911b21e6202440f840322062fb45e5829521b63fda88dcd9f140e27ac3558c7ca1eb1bfc17889c910c23eac87a5119901a202c1e683f910c63a1c5f688e1191e3f8c87951178752445609e85cea227193c37a5111839a0764548880d10160fe44318bed005a280c33f8efb0d4a283c3ad8a06a20b018455c8c7116852a468849105151239143968a950eaa2a42884ca030e5a1cdc5058755141d44168818d9d1b3e2f2c877cb6d0eaa2daa875c65b21de180c304910521d620745e084031bd643ec87c86ff220e239c5fc8e372212443e4f58a07221b1ac463e5109a1f2442478f510b8c722d02884c80917da0a5422985bf2201441e1788e87063a0f34063880f2202114c14a90f6a2030e641c08aa6a1d70bc44e489cb1f563aac63a897521163a1c1e6880f101a218c2f99107220243aa883c9c91f563a1c1e6880d0dfe218417890f5a1ea0c72882c65b03b2441440e8bc11bd643ea882c65b03aa076401190ef0c12180c17889c9138e272c7d588fd1d5625d487f9101220643ac431880f079a173c09e8deb0751440e2f98d9aa2031bfc4e989d914061cdc8738a0ea1ff203440583cd07f2218c18d8bed21fb031c878d04113bd43be32d82f1103627244308fab211643bc8788e87063a0f34063880d0dfe43d485250f1881a206c4e482f1138e23f471581d921fa43fc40783cd0752063c1a18c7314e243c287fc1d9103627244e58eab1c4e218c2f990ed8dfe43fc6ce8737004e00b487650ff8dfe280c6cf8bcb16da2dac3d3821b1bd241445b450fd881a271c47e89c91c560bc4406880b079a218c1d490f9031e0d0a87dcc7321e143e6406880b07f243de5f690f398e627aa877c65b103627247d582f121de0f34743831b03b2031c85250ef8cb6206c4e48fab12ea0bc463a880f101a218c2f990f3063a1bfc4e4886121de43d62c08664a1e727247d5897505e231d40ec90eea1e32c044f58d9ca1df1bfc4e58eab21d6009c0168a030e6e43b650787a50aa21af426b50eb8dfe35146ce8a47150e2db4873c7a70f4a0b3480d50e58d6e1faa672c5650c8a1f7232dcd6d19ca196a638c5a90b4e040407e81570baa11d47fe465b94d2278c63886031e3e2fb42f88c9d101a0a5432d881d1782100c86d8ac28cb7278c5348c710c063c7c5f682731b3a2b3c2f88c9d101a1cd456986390dfe27244308fab0cbe25d432d4c7198e233964f18a691b3e2b543aa8ce498e3206c4e48fab18e20f3c8728d6d1d0d43964f18a6903b636745674c719ada31c2689c5630fb933968268ad298e3206c4e48fab13c629a44ba865b1d0e0f34407880d0be62f2c6a28d9d15a62b546898ace92eb0bc41e880c90635196e4e58eab13920bc44a28a2713c627845348a671b3a367c5678ad503a6426c439887721521f7431d86390cb6215456980c3207e175c2c1405d9502339402e897517212e4e00b8015007925d65c98ad9171a25d4302860306da1f944d18bcf05e2439440c8c70a0b30c6c0b183a898e32d1c59a8ad9171a0db463890590eca3c82872cb4715b22e341b687e51346323c5e08b0b1b52434e2e18abca0b32e0c32587e1061226cc27984ad20d9140e36b85030db925d63028b470c0e18243018ad9171a0db43f289a51a3242e468b8a151536296c1788b7121be0f444ba90991e4131c65858c71068525d65a389a3191e2a6c52d881d0816217c49389751e432efc5bd4b93966a2b645c68b9316e22cd456c836d0fca268c647881f0816103440d89a51a3242e44d6895b1356331c47e8a9b14b60bc48728f2106320c6c0e780bf21ce434c5c1864b21d22edc6a9876116f641645c450e9913e233412f83ad21c302940a150d3966a434c2f790e10b1d439e40f840b081a206c54d8a5b02be05bc0b1816921a60eb4319825f1a4223345db4f219fc62c2c40f840b081a0f341e88f20a1cb1d4456c8a9d142e073418e80bf21ca2e0c3258a250dfa1bd427587310cea01ac2f7858ea1cb1d4454d8a5b1c0a1d943b48b8916f621fc351864911aa1a6c16990e383e2088a790c81b1e42354c3b0876916f62e245c190dd8c92416639290589e432cd450a8a9b14b62edc5f084fb1e4243742c390e189322cd286eca9d142e17bc2c2806b21a62e0c86bc64b0e6219f2790c4fb166a162c3a88a9d142e17bc03590d31706192c39886f5051209945148a9d0b9213c427989b306123c82869ca9d142e38143b28b8916f61d1c850c64920b31a8c33c4b93971a0db43f289a3191e3f8c585881b0ea2269468c8d17142a2a6c52d82f103b20c7482c80bf1706417c5bd864f0fc20c244d984f30de61bfc726866480bb017450d8aa115b62cdc5c785ed06da203c1e690df1b3a2dca02ec05d17262cca84dc7150aaa1e9284cc1d90c6e38dc3b790a0a0bb06cc3194f21802a365c05e4b93958e0db44f98a7921a6180c3f28f1f134a2fb468b83f91b3a203459586ff0e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x50c004800b115a354c49d88bf1d4922b603c88ad0d071a0c11141c79142228c45d88791aa6088c0e38206a2672f8443d885d1172235c5db89811146354c3b0814305a61c8400481d91d4944c6178908b0636217405288a3028542fe4e488ff1cc6177c1e987fb1f2e102c20682f10c52206c44090bf075a09ec43d885d11a6097c882c009001a15b285fc40b0812103405681431142228c45d888510f221740068d5303aa422c140820711ce331c11147f180ba1fc45b38adb217e43ce1b6836b220a2e3a85fc5db1cc626ec7d582f107a616f418d8b8f018e44123f8c05d21e61fc456686cf2262450417883d3217e207c4e489c71f5632bc18d857f1cc542fe17883d303260ea447f8fab217e0c6a898c6cf159a44cc8a08a8313fa0bc41e98e952262207274ac2f107a61d8c3b5876f055a2d845af8b5d074e193c35588ff12023eac4e08e87149a1fec0e68e9516b544ce3678acd150627f4521913322830dac85e513f85e226ec4da8fab0fba23ec1d483a703921b4c12f805103aa050c89ec0c3063d44ce17883d3223233bc898c9c9138e3eac65788fd12ea422c73183a90bc644cc44e8872a2330bc41e9887910fe228c88c8e630ff6178c2f2887318f7422c13d8c7b11c1446617889bb136a3eac47d913307511b3e56682f107a62d8c1b690df16b630644d289a3195e23f464787fb074e207437f86cf04a21d4488c86f516bd1fc617883d30bb6398c4dd89b51f5623ec64783a9074e207440f8d33055a180c3048607152216fc8988a67144e2b2443c88a30b4e44cc25a835d15a21fc43ad86c315a944c64dd83d3227a0d7c898513d855a3eac1788e8721160c6c89981cf0aea228c3ee88d122771b4c12f513981920c7a548c6070c12180c5488e458bb6398c4dd8fab0ade0f4c5cb85bd0b7e295c54b8abb176e227c899835f1c8944ce17889750636030c0a150f380ba1024879913318e62bfa89bcc0f127944ce204913318e62b0a899d13306d644d62049130a267176c73189bb1f56102417883d30636031c898d04118e62a9a879d0f315222b32879c40b081a43cc52189fd15062d8c1b687e5225f0db417883d3134a268c6578d1911fa398c3fd90b91d0e25d418d850f039e030c2bc887310ee215448a889d119619140a1912d84be0eb2879c40908060e7c895835d06da0dac58490f3157544ae2ed8e6313763eac204840305e20f4c1cf831b018e16f45848a8195760dfc879405d873e2a0402e8a6d15e643248678ae0a1932b9c88f90c915e144a631c8aeca24f2bbc3ad8aeaa24b2bb43aa8aeea247203c406874317d944866398adca23f16f4573511d8d5a34aa88dc4df12562eda32dc63d0c76214202eca81073e01745b28a850cb6433c594465b96ce196c56651198c92192c5ae90c18eca2d7a32dca8513fe36745ad81d90cb6366482686ff16be18e432f896d11d6430232dca8513fe36745ad81d905e22d8c1b690df079a1f944d289ab134634646638c8f063a031c558865b103a2a144ff8d9f209a443e5b0875516bd196e2b7840308122bfc1bf84530596088c0f8835902062e5a02ec05d0cb6443c2df8abca22f15942b38850a223192c33c510f8b7a41045c650a391de271c1a190a3103d44362d88b468cb7017432d8a80a20f16fc55f50f98086089a32dc65b15b616f45c790f906d644168208abea1ff158c5a450f995b616f45c782f11542286c6ce9103208236645b98abf0dfe2f2c0ec80c7170a0c7431c8db698e30c244d0465b8cb62a44638835d0cb615bc1cf835f06da0dac5848a9915762e5c8798103083e10842d485ab0c2212b487c50fba1ee16bc3088b92a1f300544d450f7897a2e4a879ca130ade3ba45cb4c718cb62a442de8c70a13b010c84e50ed812202541154c718ade0e7c5098c71080610245848b970b7e2aec1bf8ee982060d542d58309095a3d22752c207044531c67528ee90ade0bc45cb85b10b7e2aec879881f103a180c30486070b52169c081849f096a2c245bc8c710c6e0f441e78c59152e295c50885a721da12d44778b791a2e4262879c9c9138e3eac715831d0aea24fc31b8b79096a16ac075810306862c22876cb45152e295c06180c71576397c72250db854e0ac4111503d855a2f8a774c1d90b7a3a92773c465127d3a965098a991b3a2dba638c2f114ae2a5c63888e1179e23ec1a18e5f01520ea2638c2f112ea0c6c0618a57152e397c63888ee9cbf0d0c7c9903d01ed39166d48b0898e323f41d490d9074d2a462de8ad68cb72a4432d835f18e231cc5384c7185e2196c638836b06be43e488190f11b3e2f2c773875520822ae2638c36b06be0d746388e450c06181472f90fb03b23ba44b28c8f103a100c8788f1f10122fb414a84529cbf29c45328e5f14f939161af836b18e21bfc1ae881b1392272c4308fab1d56391440783cd1d4a0c7c05f90db21d7026404d813b14c93a961af81d904421e9c87d8a891d4a2a52722c81b13963aac4e48e2710c20d7c63888631c8a436e87d8ee98dfe440c32f863921e62f2c582910d1db53b9e8208ab69c8b218c88181d921d931c6406880b07f2218c87b4a918cb60e7c87591111522180c30486070c0a206486d8c7110c6391454a8ee90b9e3b9c3f04c7185e20e7c638880f079a3a1c47088fb222d31c663890f5a08216fc4ef4c71a206) (ReplayFast.packedGroup 6 0xe9c65782f107a6398c7cb87fb0bae177c13d87ed14222a5c43b889117422dbc0ec916d863e029406651618c2a184420f8ee0a0d31fb445fcb09117e2aea003c63105e20f4c7e3893b20b226ec4da8fab11f6323c63a8e8721160c6c52683a9074e34cc40e881f039e0294156860902862284451889111a2033412f87650da61f74442800722c62a1c6368a8aa0b30bc41e98e630bae45ac834881e800b18241e987fb18f6398c2ef8fc705e2458442e8005006628bc4518343028623bc47e83a89f8f0bc41e9905892770bc41e9893b137626d47d588fb191e31d4743908b06360ea41d38d33103a207c0e780a5055a18240a188a11146224446880cd04be1b4c3ee8885000e458c2e18a9692770bc41e98e630ff6175c2ef8c7b127645ac40f89c9138e3eac47e8c75063629341d4885d017e029444980cd0b863f1a8b5c6291cc518c68af916b06be18c28b5c2f107a631cc57c916920b33e5c4dd89b51f5623ec82c516994ee27c417883d322d2207c4e489c71f5638ac65788fd0686398c1d4818f0bbe44c28b4ca3714ee27c4178860522c22c948b3ccaf214545967cb8d411f19458e303860905e20f4c8b089bb136a3eac47d8c8f06360ea41d3881d018243628b0c6070c120bc41e98e630ff6177c63d8be110f62edc4c09161103a27244e38fab11fa44c41d4516185e20f4c3b582ad0ec60e9c39088ff1f56293263dc2f118f5415682a80cca2bf29dc4f88b3306da1f948aec2f107a626944d18caf1a3223f46478e631f2e0ea440f85df0c1244c208dc40902362b0c8968c7315ad456e30186051b522b22896c4091586100c2e189e3073e2a8c1bf85b71dd22b2208dc7f100ba046c1ae87ed2259455605f831ea2a31adc63e512d80ba0e7c3f8811b06d60db42058409081a0bc41e98b331422284c54c8a57152e2c2455d88bf225a26ec4de89b5137e21847d58eab11f6323c4ad881b228e175c2f585ef22aa01ac029915110be247c49c915903b20c7c0b486330ab21c4c795515996662dbc7e38499017e0c7c0e690d717021d543b28b8716f21ae46d051578c9619f28aac5d706d60db455d840916122ccc205840d073e45548ab51479742451c5b75157917e2a5c52b8a99142628442f585ef00d609cc5f09151176d455627d805506da2ccc2048b0906d62aec45f881b1f562a5c52b8a991426102c206840305e20e7c2f7806b22a221e466288a9063e06cc0ec86330a1245528a8c81b0ed21d845c08b870e564542662c879198a224c00480cca2ab0db41ae8b6f1f8e02fc18f822122aa18cc3d781b1170e0b9c22c5155952e295c54c8a131422154480d8b870e8e1ae417387d4a2a71d945bc512d966610245848abb117e2a5c52b8a110816103417883d3073e398c7cb87fb0bae177c37f8ba116de402c0ec8ddb0e3e1c4c5f0885d10e62e1c5db8893119645444e489c71f5623f418f80cd0012029489651519036354c3a88b790d5a193c8a7c7cd0d361bd415b82e704d5451e0ec904b063d44d60ea831e91d3040c1aa85ab06b20c242c3846f007922fe30186051b522d1208dc409038e046c6398a6e8237071c2058409081a0bc41e9811b1f5631d4743908b063629340e780bf226a3e3408e80c1229e162c2eb8e63137a26d44df897f11f6323c4ad868309b618cc40d8d2120362edc8a8876521d11a0e517914d148d18c66398af8823723fc4dd89c9117e398c47388e111d2175c3148631198e226c8a3811b0d0600cc0188a372096047a08dc021003e046c08f4683903610243415147a28e10248a4881b0d071a0c6a9876122a331cc5838d271605136e205840d05e20f4c303881911062edc42a8be121d2136c38786450da9453e57c8b2b229b0e04763514b8da2097a341c40b081a21e45db88a30d0545268208a22a28f41044ee46839cc6177c1e987fb1f2e102c20682f117c222040ea827b0e3e0a041d68143015a002400589150d06191a8a2caf922872aac8a0cda9164922fe4dd8e630bae0f4c1788c75063622fc05f858b146d44ce3f28a96838f0f4c17881c713763eac18d80bf149a340c3f28fc6a17f126433f4fc796662dbc752c4990b1933c60818136998b21e45db889321d2033405380a50fba1b4c1d641c785e20f4c73185d71276071c7d58d03063602fc3f28c818b162cca49dc3d3152e29dc86f8ba1150d071e0e38cf1038e24ec2e18a569277071c4e483d31cc63e5c205840d073e04542ef85d70ff6170c3148f5f1666206c5d0875116de3f1c805871f170e2f845db8d5316f2193c88e48bf939223fc73185df1f2e102c20682f107a63a1c8459131039e2f8443d83ad176e234c303825f1102206a0e3ce630bae0f4c45f81c715762aac86f8ba1156522fe45f85b7142122fe2c98e630bbe175c1e987fb1f2e102c1cf8b970b6e2e845b78fc703b2293438f88e717c2331c43688d72139071e73185d707a6071c5a290df17462cf20e3ce630bae102420183d3073e22fc0e38a57146e28bc86f837f0206291c1aa83091f76161a45fca1113e227a486f837f020628041aa8c81115b124c2c341c7939223fc73185df07a61fec7cb840b081a0bc485f8629103622040e383ad04f62f8443d8bb711a626043b0825f0e4207246628a4c838f206c2058409081a0bc41e9913111ce238466389152266075438f8281038e)) (q (ReplayFast.packedGroup 6 0x2f42840c10902ea038a5e8c6050c06191c8408ad9157a2d1c1b68da9177e2c2c5bd840903f61f945e89026a103180c178839f21022b2c86c91999b02465a840c36d0fca180c178839f134a268c68c8bcf232e40a45578da9177e2bf48408b4ea32f17b476485870b16173c2e680bf02ea02cc0ab84710a260c6c044807b079a13dc5e5881294ab0bc452a5191960e36a45a14647800e191c5b28b63165246447f1881f1036100c4238b610eb6170457f8b5d150a27fc1cf8ab106fe2e6c5408b4aa3232ca42e09191000d46563538d2aa32710246d48afea3232ac43018b29173636a457f8bc1108e2d843ad8bbf16b9462e396881294ab0f447c54647800e0e7c52a86471fc640348a1c5bd15f1191e8a1918b0c0a181c30482f123222cd453b8a3716662be41b6840917821f944d289a31a322f3c72f8343204e3e4c42380090016028c05581fb176e2cc418e893f0eaa076432351918c0a180c2de8b8d16122d145e0918f908e2e1c3ad8bbf16f129568c58a54a31b1cb433e518b8b7e170c5994dcd85e20f446e6514395ae431e2de8ac6a11326ac607868a94ab001c52a881b21122cd4555884716621d6c5969035172d422640f87f188060e7c3f84a8182060d541ac8309041e3d2487d84bb1949295630186052286180c3fbc5bd172e36a455d47f18b7a2a0202ecabd108e2ae2003c00700ba2b9226ec54923010176003805d15ea29ac51589e515ce2b043f88a551392271c7158caf11fa25ec84485df0bc231cc56e82f7081246245f08873113a232c86383650686409c07780ed22f207cc0fb83a9075e21345db87f704be19143b484dd0da946261ea87fb04f60e9a8c2c40d08162eda844ccaf211144861c08adca1131fa43f6835d07022b74204902703f62bac69386a51ece2bba52ac00700ba2bd43f88ae714aa18a48904a5595ce29544dd8e2b211244867f19120a2ff1c7c51050898c06181457185a90fda03ac1ae838115ba31f617b907894ab29ac51589e50ffa1fe41ea83d714aa3f8c40f881b21122b74206840b18fa45fc7b38be115de2edc3558d5315d5295652a8bc122411fc60038ae715e21fc44e48d03230a461e2e18aa4a30b2bc41cf87e51eb20d748168ee91b52107c210861123011fc60038af100ba2bd457385c315e22b9c1cf8aa50fe226ec68191851fc6207c56e840306fe3ba64f38ee91eb14616301860515c643266d4902e8fe32a948648ae113ce2b9c3f885d70c523f8c40f8add08060dfc4748f588fe32a945788a6d13ce2b9c3fe83cd230a3f8c40f8add08061fc47ac5185954a2b04301860515c636a456e902d05ee10245df8aeb230707ec5e9cbd30fc929563fe87f907aa0f5c52a4c7d98fa1adc3529126a30329b400a801713392956573860515c6181c30486ff14d628ac4f2875123022edc5f0871d0e321c3c5748aef15da1adc52a51818ea21dbc3b5876315d62bb4577864f0d5634aa8bfc71d0e322ba48a88aeea2fb409c56e47f182060dfc22a845306b206dc15b90fb0425001e00387f116b145762db8b488fe3001c3f88acaa15f359c73147f18fe20db41af8007215d42ae081835906aa0c248558f4893f7176c59347f1800e2b2c0038b4b000e01744fd89f914fe45743f28b5514fe28fc4fc8fc70fe241045579163103e271c657905893f727ec20490ac93f727ec3f8517b9d4a44665598b01167a40d45b449fb96aa33dc2048afd13f6100c73185d70b6e170c59c8aaf214b0dfc47447f185e20f4c3f889f9147e29fc59385db1cc626d447d8c8f074e207440f8cef055a182488c47f18fe2429459350f3965a1d6c59850a585e20f4c2ed8e6313763eac63a8e8712ea422c18d8a4d039e031c06185db1cc626d447d89bd12fe28fc53f84db21491fc659385bd16a9001e0038adb21e61fc28bcc18f0152050a8bbc31b017e45c67318c7b8bae162a3f8c7f1000e2b6c178805d07a631ec4dd8fab063629345b980bf1d4a2cda63dcb3715b641845c783d31cc631ec4738bf922e22cda8bac2a5045145c62eb858708fa2e848288b731c1e2df263dc5d718f545be0c89130a0c32cdc17883d321be2dcc83089bb1f5642f618d80bf1d4941861e990df16e62cdc7318e958bae2e8263dc2f120c1001e3f8805d000e2b348b790bd10a72a0c4fe8a4305e20f4c08d8b6318f626ec4da8fab11f6323c18d83a9103a207c6778163014a3a540c9885298f70bc41e98e630ff6143c63d894d02ce05bc1d4831b1f5623fa8b7d16f217b0db41b590bd16c545be2048aff023631cc5b1494d8bce21744a6411b99ee0f4c54189fd05e2398c3fd811b207b05bc4a7cd810635046e28785e7129e015c6c0908a800f1fc402e811b000e40f41ae9171103e271c6578e630bae45bc8b9c35d158e278c534902d06de2a8c2db8ac91b5223a430a8611083e005c00a8960a2e30d7486c916f8fda2b5a86cd02d06de456c551503d93c2299c17883d31f8e40f440f89c9138e3eac65788fd1d0e0c6c73183a9074e09dc0df80a50bbe21dc43d885d1166234c45181df0286376c834c07304bd40f67e38a2714ce0bc41e986090c0e45ac4dd89b51f5623ec647831b07520e9c40e80a521b118c617889a51346346447e8c8f1d0e0e9c40e82852079001e17883d30c62001c1ae835f06da0dac834881f1392271c7d588fd0752) (q (ReplayFast.packedGroup 6 0x2b5c02e80070fea071c1af8b6306d622fc2b7835d152e295c42587a107a60bc440f881b081a102c3188e63137626d44df8fab11f6256c8a385eb0bde3f2c139915903b20c7c323887f198a24d402981690ab218ca323c2e710361d4440f84031532284c6908d530ed218cc5bc8b810362193c7d08451051a1bd2318c11b15ae01740e3835f16c60dac45f881f16120f4c17885d70bbe178431889bb1f56451a318cba116de2a5c52b8a110ff6402c38f8be1230a354c5bc864f22f5071e5b18ad707a60bc431881c71666176c73189b511f6323c1d483a7103a24ec40f463196c6191c56b411b80ba18c452189fd15062b341b6811b16523064367840d081644ba08dc56f06da046a318c63106da1fdc863493b855a2a423fbc63106da001c02e87f510962b2c2b7836d0fee271c6578e630bae45ca3fbc36d21b20dbc55189e314d240b41ae881f1036100c3a885b7159232c40818da911d22b441aa85ef0b8a1d943ef900915a518c667f805d0fee289c4f08a67225a207c67786090fca3f1c1e989a5195e398c3fd85df0c611fde02e85bd0fee457c0e3d12b038d1fde02e86478ade071c7e3856f038e24ea02ec05d1392340c323906f1599191e02e80070c8e383c56b8b8d0fee0d741af836b1612211c5c38abb1392389c7f68b790eb62e5c8558b54a10319f451286fa9fdb2d5455d839f172e2a6450990f722c22a023fbc64700ba383c5aa805d1392191c0038e0f16662b5c5c68e2b05e242043018605168a16fc55d87f716123fb4204919d068143de081837f1532284c8cb8a810b5e3b341ab841f21ed465e08183090b5e12ec4d4508195ae2ccc4238b871392389c8408b7921061d6c58485bf15762e5c855c37f16f2040c85586350c7e18dc5c08b6f0e5a1f8418489a917b628948c7c48d0cf942ae54c86850d0e127c0f885af06ae0d6430a86110612107c76050819666272471582f10b7e2aec7f68b969d83005c4d44e0f9392340c83190c699fb0c243f0464780ba27247d582f1073e33f4301864715ae2e345aa908123420dac8cb464780ba27246818ec100ba272467e86031f560bc41cf864721b2465c5654cfd99fa383c5aa50a5893e2eaa842c6a30c921cdc33c4fed98ba40d47f65079970218e45b74fed81d641e45844ec1a0c62b62707ccfd0c8e2b2a658ccb10b6e421456446478c8e017267ec05d1392340c67e8ad920c62e3267ec05d13923eac17885ed19fa2b5c7078b0906be3b02707c05d19fa2b5c8558abb0bda27244308fed16f2161c5d0847d1c1e2dba760c58b174202fc7608b6e9fdb290454c85ed1d923fb42c585870b9a4294069848b010a2fa27f6cec90b1645ec0698fec8bd3143c2f450ab80ba33f456b89c91c56271c178836b231e42ac584840921060d0c5bc80eb18b942ae56b836b0bda0bc4855518f822a3d7a855d17b174218d48488b6e99fb170c3238aa30b6e2b246588a418bda162c06985871d92040c2d5846f007d191e4e48d0320c50176178864700ba2d945668b6306da290430190ab1562463c8148da915fe464c2d480eb19fa0d0a8c7c603159a0db48c78b64a14b17b42e690a509d61b848cd50ab8c062d2c08a85ed201b173c5e8d1a50b15290654289ff000e0e7c7f1881f10362bfc2018751108e2d84702875b16be2d745208ab106fe44645a54a4196ba2a144ff839f022a29048528b4a80bb191c003839f17a2207c40d84030ea201745c68a13153240344238b871c0a1d6c5c08b7921562aec1bf911916a945ee3f085870612122c4d4400b819a002c05184a90b45446632785ed150242943f083092232337a855c39f201a206c0038847170e1d6c5bc8e0517022a645098751022a29045aa90a58c9e17b43f085cd061213cc66f4a418c9e290430f87e10612429466f4a418c9e17b43f0830919be13cc2e991a5148101765e88fe30c8e001c02e884b1616170c55e837f215636a485cc5b7168d42ae55e8fe31616285c40f8403073e42ac55e8fe316162a7450b881b0ea2207c201839f0b6e2d1c08188e915020d542f785c516f61f7c8048765170501765e8881b0ea2207c2018fe30c8e001c1cf805d1586211c56a8e050eb62b4c568864f0b862a8c1bf90b913c645ec855d0ab0c3d45ee32789e314d217b454087e10612258488cd00709e6189c86fc1a70ba542e656585ed0b9a173c3f084f301762582852d0070976189463bc1ab0b5501763238bd1103e100c40d8fe3073e0db48cc85c300ba1d843ad87e5134a26b468c895b18ee42e488c861f0b26469c78190df07a2429453191a314dd4296205840d080621e4454905d15fa2abc2eb90a4a1bf0db47f182f121be0c6c05f917aa0bb406c82e51a793a6288c51791a386fe42aa88cc36d0fca269468c881b0eb63f8c17885ed0b6e162c05f831d03b22e8488c405d800e191c2e1805d2346469a8d5c1b310f222a28d1c5ed1d9216dc2c3858b2346122c0698ffca3332f4432380072332170c8d3881b0eb63f8c2db8b39177e2c0c8d4cda91569469e4238b52a34b05d405980e2a347211c5a1519986da463e178839f23312f4632380070c0618145e88b8d168a42048c7881ca3432d543028b450c0622fc1af9197233f3464851519d83f62de2840c60316aa17b42e78605168a102445f8b09022a16a4840858aa33732744094bd18b86) (ReplayFast.packedGroup 6 0xc6c62d908b0182073c34188190816182480d84db1f6f02543d64c19a30a419c49d88e7859e1c6c4738eab0f55260606081cf09b51fc6178836b22ca0454302860314a628345498b4322c6169c2d48409160e0e043f8411d823601740038981023a30647988fc9138e32bc7638fb69f93260451f8c1910361d6c3b0881f1c0a017408d8981000e04747988fc89fdb025c04986329f970e7c7318f971f7a177c38d89f914fe419a798c399155d3066003805d130221245a9411d90920f4c178836b18323cc41b582f122ca207c08e881a98330f4c17883811e6240aa4c0c05d000e212408d83d318323f2c4e489c713963eac7138caf11fa3aac7318f970ff6175c2ef89810e2642ac7f68ba1148d3fb61e987fb0e361c0c37f8e630bbe175c7cb82f11fda41641d3858b017e0c7c11090d90eb6437a86cc5d70b1602fc18f81cf0046436486fc62f0f59436612887510ec6097c469887b151e444c5454fed87a61fec38d87031cc6175c7cb840b081a0f4c178858b017e0c6c18f80230442406c7f687aca037025c80d50ab86ba4404204905893030bc45068a9315720e642c580bf079e0c6c18f887b043a07644c08b6d0e4237a43f786a516ed3f2e4248fe3103644047e5908394a61d6c5188a4a82d30144178816902c20c7c837c3ad039e097a82fcf030bae177c2c5900b017e0f3c5f0500b93d227d447489dc9f973f8c88088491f96207c702881b1fdb1d843ad8fc9881610342b783d305e228c45028a8b230a21fc763891916d207643898fc9137626d44308fab11f63cac32f831f00aa014c31e90e89f97206c3a8881f08063f8c1cf8a95141e2c1c55c8fcb168636a4474810315020d545bb87df0eca1ffc5bf4fcb9526283440f840b081a15bc1788a311d8e2ddc5b68d5303b218dc8c2887f12323f244dd88610fba38dc33085690e3a12127e4c3d31cc63e5c3fd85df0e3e21ca60cc11b07a60bc41b58c191e6327244e38fab195e45da75cc0bf18f5306602e811b000e21242dc881b0ea23f8c1b58eb91eaa1d6c60c8ff715f62c04581864b1521306640d836b103e0bc48b28c189e431a943f74eb990363f8c40f82f106d645945838c19870204765188ec71832294c08e4c199eaa1d6c5b4411d87a60bc45068a9316ee2db46a98ed5230a1c7438f8be082370174003811b108a2b6208dc05d000e0474422811b1669285e1c387ee823721245c48a171392389c60c86030c0a2d1c4248b890b4e127c25a8b7b0eb634fc3458b7103f6046c7634c19938e27242df8abd07320bc460c8e4516f6420c5858ec716e23ae431b849f127e158c5d58b469c8b0e645184c199c4e100c2048b0b14622dec7228c19168d3916763810316e20d64658c1f11a7130662b187dd0c6e391250bc8491712285c3018605168e16fc55e8c191616169c5e0875b096a2dea548c6b11a55285e4248b89103e3f8c40d8e0508062c2c08d87510eb62e0c5bd864f153a285c35886990d3612bc259820f136617a65c98309020a0d52254c923094d11ae23584a88bb32edc43c85d91152417208ec11d0bd22d5a49dc36b1b9a422c5f046cf8a7a158208ec05d05e2001c08e85e90d9e27244e389cb10c238ac7138eab10923cc455e839912762c2c1af834103f62a4249dcb8905e230647908cb11276285452d856f14623b1c5bd8b710c6e3ae484d8d39127e198422f821f03ea12143d689170aa63cbc426856b094d32c66588b889e430bc47904f3185e20dac7988b0b06860d0407580f103f62d1c62e8b7a9e630e041b58f2194623b1c5bd905f16e11b3e6998b47103e180c40e86cf10922e22367c75b1e4117a602e8845000d047602e8007081a102420586cf1392272c4e688611f563aac4ad811d06ba0dac4228b0b157a21245c48cb10bd230663018605183117a649d835d05e217a41e8831f017e163423e8a311d8e2dec707cc8516e124ee1ae8f308bd30d747078a151536296c2f4893a9c1f0b3c3d387171c8924ee1b58a151536296c1ae905d114e2f8484d8e448bd315bc2eb85e90b1602fc1e7c2f1079e44d208ec00700ba1b3c4e6895b13963aac4e388fd13923eac20488451616212408d8b89023a180c3028b47127633166d48abc823b2a6c52d840b081a100c2b7811d1962331470783d11d0e3cc60ec8e459d8e2dc2707d08b05e231d480d905d21ce1eb431988a7059606c45f084510e0a0f3418d8e87039e43a2662d08b05e231d452a85e98bd2439a08eca9b14b6422c1788c7508161034201856f1b9a406c65887ad21ce0b2c2f486330362047422883cd063532c63ad8a9194622dea367c409073e2a4436786030c0a21145858abd183336a45a34a9188120e7c36786030c0a24ee08a884502362c2c5a387f78b52169c3f8c7ef021240342f780e309821632367c81b0ea21b3c2f588630bde17b450b8b0b00d621245c48e050eb62e0c5bd864f0fc228a418484f313651b3e40d8751109221145c48b0b1c0a1d6c5c18b7b0c9e1f8418489b30c633f242798f31038f437c2e6411b87022114585405d80ba046c56b81c706d60d7c584863116662d8c2ed8e63136a323c47d83d305e21b3c40f881d07520e9c67786030c120ab472246cf8fe22d8a318c11b0c622d52323c7250ced18c608d805d15ae18c44e38caf1cc6175c1e989c91f560bc48a346318236)))) (q (q (ReplayFast.packedGroup 6 0x3eac005c11d2199001602e8007023600140058ac70bb6398c4da8c8f0bb234cc40e8ac90c621d443aa875b15a62b443278a908bb31024561884915aa17643018605159236a42df8aa28bb3206c70287510eb62b4c568864f152216c4564400b800a046c02e800700161764318c84915a917662ec881f1a6620743018ac90eaa1d6c2d385a915a62b4425d864f0fc202e44b045d993c2299c1e982f11392271c7d58caf11fa398c7cb87fb07520e9c8c485d70bbe1c0c389887710ba21ec45988a311a617640a18009014a077c18f45d980e6097c2c581bf22a9002e02e800502360f4c003840915860e044248ad50bb22a8c8ad800a8bb3001402e8007109210245618381023604542ec86030c0a2b2c3fb8ac88bb32b542048ac307020f4c005c00b1cc626d4647881b0eb628c4568400b95aa1024561840b081a100c51389e114ce1fd41cf85d70bbe1784565800b138e272c6578eab0ff61c6c833901b10f61d84129c8dd05a21eb2005cad513c6206c70287510eb62b4c568864f0fc20c243188f48800b046c02e8007000a002c42483d305e2094c2ec86030c12181c30287a30bb6398c4dd89b5195e38ac647881d114e1fc453d88d106be428a453c033006a288c51d83491b5228ba3f8c2f1136a23ec1d382ad075226ec7d5902b00f221e45db88d3114644fc2b391170286073c89c47a384a617643028603228a0d7c7e391688bb30f4c178881f1392271c4e68fab195e23f44ad902b1cc63e5c3fd83a923123f442ef85db0dfe21dc59888910e061c4c5978b2b0c96136c0e6916c89b71af433c425387a60bc426d881f04a6176c0b4852f9a82398a129c36b04a60bc48b289f1146e458a26dc36b04a60bc48b283d31392271c7d58caf11fa40ac0b48c5b2116398c3fd83a9074e2cc40e785df0e0621ec89888d320d105a61b58dbe80171024424800b0c0618140b491010a5e45144688fc90812180c30287f105e20f4c73189bb1f5626d447d89bd12fe3aac40c85d90f46136c38d82cf0c5a1eaa26dc2f11cc626d447d83d3081a03243039185113e030c0a183ad13763eac81589bd12fe136c0e485750fb91e8e18f822103b218b43d68f308bb30bc41e9902b18b60c6c8458975039e030c26d452f8bb645120b4c3d305e20dac1298169146e176c0638e63079f350418d42538b7e29da0b4c2f106d645941e981691cc626ec4de89b51f5625fc47d902b18b60c6c845898082d30bc41b591651032181c2ef85db0c5627c460c8b308017102449d9101196e26d4647881b210632dc4df895b1fa226d4647881b11f626ec4a48fab118a102c204840d07a60bc40b4805100aa07541e7852f0016030c2d885d9230a217c44191ab113e24e443788bb0c66050c0218559075a1d6c1678253040e08922ecc7610eda2c1c55c8b43206a2dda005c40b08121034201839f14f227cc57c8b311556002c593452f881610242068403073e176c4fd8a7913e62be45988aab00171d843ad918510be2cb4447892715020334592856b001505a665b89bf12b63f444da8c8f10360bc41e989bb1f5640ac47d88611ca605a4297805301920c7c0e781d90bb23f2c8c245d9928a246488b87dd2162160a297c81b05e20f4c7d5902b081610342ec81d9063e030c2ba87dd0cb6229c8c281b30a5e18ca2eccfcb0bb23cc20b4c81b05e240ac205840d166238143b0918510f2233448c88a920ba014c0b486330f463b1c59581d91e55394e2f08e529fa329dc2ed8fec9f971d84798cec716d9394e2ef85db20ce1d845984cb787a6398c3fd85db16621c4c7638b2a9277102c20683d305e20dac8b2893b137626d47d588fb191e316c18d908b1036073c0638a77146e2cc4702876121d2461249dc2f106d6459420583d31cc61fec2ef85db13e229dc51b8b310e061c6c833887b0ec2234c40d89c9138e3eac47e8c5b22de41ba473c3870d071b0c3f7411d9ca60c7a002c05d02360f4c3fa82f1000e212408e8603000a40a45a986831e622abc3f78da91fa22bf405f840906be467c18d468394fe28fc4fc86070c120bc41b5916522c620647e59185137626f47d58eab1276422c38c90e6800b1814304884907a60bc434188e7000a417c1af916b1f8e26ec4da8fab1c5623ec18d83430752029407b8cb722f1417e30286070c12180c1e982f111a23f243148e63137626d47d588fb191e0ea41d3881d0ec61d5403c887911a6228c52c814300a2058c12f81cf063d296600480a5079e097a002c6050c060bc45068a9315722d0c3f88da906be459c00248e78c0a180c1cf8403081244043f88fc911ce398c4dd886121561bfc381871314b2417c7638b00a0bf16a4081905e94b32bec5a08b3d0c961f8418489d11f7629645ed50ab8c0a180c82f90ab1b5228c47638b031c6e2c02855ca311d8e2cfc71b8b3ca0bf2ab42d38a311d8e127c55a895915654166167871b0f4d40ae0108023063d402e38c87a49f93288c5178da91475239e20484030c0a3c0c2eb900b0c5617842ef860311a22064303918520ce239c82f48d194c629bc6d48a7a8fe3464455c46838c1221241e982f106d645943f8868322d626ec4da8fab11f60c6c62d908b07520e9c06081cf0286228c4688c8f103a1d8c3aa825e8d070dac7aa82f122ca0f4c20486291cc626ec4de89b51f563aac4bf88fb18ea) (ReplayFast.packedGroup 6 0x19248ca4007800e137442485e891531aac3f745e989ba046c57a8ae715822bbc2f486030c0a22a45714cb7939a2a0443985df0e321fe2540c5e114b30f5c3fe48a98b4e16a424f84b5095a2bac3ad88a9103a27247138d3f0d162ba40fd91211d8d22a62048a8115b917a6454811b15de137457a8ae70bd22b024e6c3d5131b1c6c3fd45e98bd2207c4e489cb10c238ac7138eab14b232dc56e8d4115d607ec60c898d1399350617b8a3106ba0e641a18aa501d603c462e8ae2996f17a440f89c91c5629644e58eab1c4e21841c08a3115d6273460ccd390e2637b46284a598ea21d543ad8aed15d6193c358869b03e228c44c6c35d070245f22f4ca6b14562794201840d08122b741c085e91036271c4e58caf1d5641644c685e121ce1c4c4e6cec715d126367638f668bd329b44f387510eaa1d6c5768aeb0c9e1ac434d8699041e12bc25985e90079137645487f502362bd45738007109626344e686030c0a2b8c5788ac1073e13744d18bcf14b22b74816902703f62efc5754a598b4e16a42568a80939b26341cf881f1392340c26ecaf109ba2b024c6caf115ce2b041cf840308122b744c6860515ca2b8c52c89ab181e27348c34a91850a1fea540c109133926362048add08062b041cf8a591346323c4c6881a94b32bc452c87e4931b102456e840315e20e7c4c68a5986ba0dc47748aa4931b102456e840b081a100c3d08af114d628ac57387e5134a26ac6578cc70b862a941bf898d0eda21fc43588d500862964114822704fa0b4a52ccaa515ba07c41ac81031eb12636552840915ba102c20687a114d628ac4f28aeb14b221fc441886b11aa22ec021908705a6014402a898c94b31ab43a88a6d13ce149c3b48aed0c9e1a6c801820f095e337c5c983091d992636205840d10be419c4c683d50ee21c443fd48a98236001c57988451151294635286789153046c5798ae715e222a4520c5bd15c127363018a6d13ce0e7c201840910322b741bf8103150216bc1ac8aeb093e35724c0c1fb204d252632181f50d0d22a608d8af115820e7c45484dd8fca0d7426e48a98236001c4238aef15ce2bd44d18c8f11522a944a486030c0a2b945718bbf14822bac8598adc92932a9457a8a6d13ce0e7c7f1881f1036381456e84030ea21d6c576837f15d6446457248a9823622a457844dda05a0dc45528f591dd236a40818421083e13742d548d18b9e46942c748a98b862b9a318c6a720b5046e00382f1000a286452f8a9f15b6046c1e988a9171e23441b58849171625245b981d90e261fec4dd89bd10c223147d58eab1c6e433432f831f16fa11f431a863b0c7a02fc2c68b37090618c406480c310da2154358804310ee416416787511aea08924a4cadb11522e3c468835d1d8d234656d88a9171e23445b98f5510922e2a468cb6711a223ac4e08e630bae176c5d08b3691a32b6c4548b8f07a60bc44688b3702d22afc49dc3991d8d23461e982f1217922a65b3836d0b7a418208dc005000e2e44422811a914f17b42c3411b800a2d9c5c7811b10a716f459b47f78aaa14343d247f1817e163a3d1c0a301ed046e002811b171d176631b8b7c83930734600411b800a2b6c1b687e5134a2e44178811b16e601745ac411b9a32076418e80bf21962d6202ec5ed1741002e06e858a800b001c02e8849000a001c02e884516ca0f4c5668a8314860bc45b0800b02362ca40e4881f19de20742ec89b511f60ea40c987f08bb31d545af875b16ba193c3a883d30ff61bfc3898b5b0dea42ec52841c996520f4c54189fd05e227244e38fab195e23f473187fb07520e9c8c485e30bca1bfc381871310ba21ec5af8b5b1146234c32584db039a0c7c061857902861f74039811d8392452a08dc3d3150627f452182f10236180c3d1835d06d60d7c5588aff023a36a43f79029167618342ec89bb136a21847d588fb191e0ea41d3881d0ec61d5485d8bb716b623340ec871314b2196c32f45d987a60e7c73187fb0bae17642c5842101a603740ab85ce8f4715bc429411b8ade0f4c54189fd05e2207c4e38caf11fa398c3fd918907521c640b3894c8017001c02e8005108a2d845b28acd08122bfc1c0800b1652046c30187a31562229c4dd811d23263eac59d8a4313fa2a0c594918507a60bc43fb411d8c060472453c60308122bfc1e98a8313fa290c73187fb0bc6179438d9067023b36a43058b3a82370014594805d000e21145b283d3159a2a0c4fe8a4305e2046c08e89bb136a323c40d8e050ea21d843ad8b5f230a2d7432788a715222cea453cb2913fa290c3fbc5630fba3b1c5ad863183b244f432d411d87a61fec389863082370f4c47088eb191e270440d8e630ff61d842f185e50e36419a005c00700ba0014422840915fe0e045b08b6507a62b34178811b023a398c4dd88611f563b1c5ad81d90e26002a3d1c36b1eaa18c67638b5a823b206420183d305e20e7c2eb811d1562162c05f85d90ff63cf44dd8fab0636088418f45d98e061c4c5af85d916b504762eb860316960454806411b80ba15bc0038005108a102457f838108062d845b283d3159a2a0c4fe839f023627244e38fab195e398c3fd85d70e321c6c381871316be2d6c08e8ab10bb3192c2c585870fc2034c7dd411d85e20dac7c6894c82370f4c56682f110361fbc85d8b5b03b21c4c3fd89bb10c2)) (q (ReplayFast.packedGroup 6 0xf0a8fbc3f70665188e4fb835d06c6188c4f351e9997247a28fac38d066146e6009801105ee47d420e895e93c7282c0098011003601840168063005620ec413874b23ea19fc8f386c113c52e564f58a0b0c7e004c008801b00c200b4031802b172a20ec4d9874b23e219fc61889bb1c4e46e43434b9580be00445ca4da5883a20c24cbc08d0022151c2a6805f132e284c41f8b959062369420e8156932f02343c68a0b002600443c1801b14061c043c889eb042e151c2a68751172a265a8fac9f70026004417b82ef12be279c8f9c3e10785265e0138013002200ac418883b136647c467d87f906ba0d9c4de89e31d56265c12251f1802600442eb91ef8b9a254a5cac08d00c601842a3854d13b6017c20e8b951b4b004c0088da4a3db0b2c8f5c35d048947a64b091e78ea618fc65551e585760baa7c7c40d1f1d4786009801123c1478e3b08607103547868dc86a71bd226228efc5bd13fd47761da826aa3b720ec406519ba33627428ecc20b05ba0b228ebc209083e0d628dcc01300221a9c36091b91311475637483c693ef27dc4ff51d3881e3e4c40e49f7802600444fb51d193b2004c00e80110ea21dd440e881b1312103c85e8d3ca39f09a437a51cd802600442eb85db23973b244e249f793ee26a48e4c5bd1e05471e7c089a8a38b33bc69851bba37620c28e1c77522392546013802b12a146860ec8dff9bfe1f9287ec1ad034e0f1a781cf0313892546174824e8c1f21e44a885b30c1d36962ea895293ef43f44fb89cf143527de4fb89e7060627bc008801321fa36941fb89b3079a3c0c4f989ff0bb61ff44da88fb191e018c02f8601060227ac7f18f250c0604f48d051b38d321a743c08210a1fb27dc4f3801300220e4c87e899898b316fc4ff49f7802600444fb89b3108a31628cec63b0c7a213287ec9ff1e0616fc4f94c598fd2004400989f713661af436486b10fda280c4b0898903b231644b68e370dfe20341c0919c98b30d7478189f305da23ac87e831c93ef3c0c4f982ed0026004462c89f70d7a1b2435886c3140625844c4801b03b225643898c51143625b4475831d107e43f28d6cd930b553c3e3ad8f3c93ef0d7462c89f7002600443f68f0f13be33c44f5835f13c643a442486bf0d66286c8d9801a9e1f0dac78789e30d7e280a678c029004e33c2787c01300220dac4f1883f10921acc50d91ad003531666b487df1e1e280c4fb8f0313e600b401380130022134c3f7849f096a262462c80c70732277a62cc6371e0627cc176801300220e5c4b081d9063a31647d589b913760c1c4f78e630bb627fa8e0c6b1140d46fe35991b3940646b64ac898893ef46b44fb51af805a009c03186cf89a61b3c26b51ada35e004400991b3136646f48d689fea37b17b44a951bb8c32254a8dcc1fb12c146de30b8952a36b151c2ea51b3a35e017c03187f51e0618028d8c41d1b8d46be4ff89f71d9246b62d889f2a3571c4c00d51a7890612045eb51a3922a26d28d0c5cf12a5467e2a285d2a33b00441fb83e70619466e3098952a333076c6fe51978e621cbc035519583f619041a280f310a9464e06f832ea323128c2528bb8a2fb0ff41ff806a98a7203440583fd07fe314a6bbc80d101619e40c28d76a2f7433c2f6880f10160fbc1f8852100d545de0a685d2a2e716d455f516f88de12fa8b6c9bb10c219728b5c9710d0d45a65b385b1166d459e14783c8a2cb0f1414683caa2c70bbc31b8e3703f6259462a8bcf0d0e0d141a08195121d45863d2915f99121f928adc2a9038609728accce907920afc7cc515583ca19e28a8d0690cb9452e68b89909fdb18e47f68ea0a28f21847d5865f228b1f6418c513f86f60de47af513d885a0f0a89cc4ff090944d67f6865ca25f2a1400a89b097ab074c5ea512d83e23ac2862c64f218944661ec871f0ff5306631e82f3127d256638986370eb6306440d91190d0a35844ac89711c4e00942858d17195e264c62887fb1f6e1e940b8828300ae348431589390aad44663ad8c19103618dc38985352232264c4c88861195e19743fc845f225a248c2cb84a6a25b142c48c857d090944861bd8352a17b00dc85e51198eb6306440d8535006e207488c81990c6e1c4c7db87a510fe217c49a8927224219745fc89bd0ff244ae283862b0aad448629a845f0a0a129c302855698331d6c31b87131392271c4e588611c4e32bc7558c510cba352469c8c190ff21fec7db87a70506142c1518171133542f65f090bca2331d6c38982af054a34e4880ce1b0f4d43de1c58d54a1d320fc82050df8346043286cc651133d42f629a90bb83322eda858c0c105ea0c6a855c84922a1332e2c5858d030a332a626d0171899422e02284d297bb18fc5ee50878ce219cc29250058fbe4012841c017007541be3ba869aa0d311f42c34e9f89363a7a830c2e70fa1412e825831c84ef06fc13b825e9fa33f444de41c18382077a82fc29305d5270638987a4920324044e0505d8fca2d52750c1d91d41416e40d8e050eb62dd2815cdd7201b35447024fed97f224f27e8ceab0f493f2e0188035148e3f260ec82269f6f025c7db4fc788163eee3b1881c997f1d0465f4f49a1da07645434f3190fe3ba643580429ca721b446b8ded808636fe115822705460b4a6bac63f127d35762ab80571271350617883d1227117a61b68d7e89bb) (q (ReplayFast.packedGroup 6 0x21143f550f18c82190c42a4f038b9a386e2a686f2831b1e3430b88348317062c0c6881e9b6f20d43dc883098b30dfc50dc10319a9284e1618212941f386c3d64a0b87023262503c2f5127d27de42089f6940706646af49f7884620ba4f9c64b231927ae17d8567127d279e2ed8e6293c709a41e549d38b4a133a4d7c8b303bd046e29a868480c722ec102402d84d210bc1e5402b8eaa2072014c19d0225009e8e2881e803b046c0088013004e26cc00e8a13108a3b0c0158db5133a27ac0168029208226642c683610dfe0bbc4fb8013002227cc06387ed0fd21f841cb86670c6a258450181d91b6e0c72013c01100263c0c00e8a1300c6286c0098011004e280c4d78c591331009e016802700561af44e9867e93b307ec8b549d389ae1fa43e191ae935f0e6400980110d06006c8d78959238105061e787fa803b046c4fb8029005600744f383e1066502363aa8c4280bf0844350401d823627ac0318a1b0026004402f8961011a280c0a0801d136524263b4887e803b00b4015801d140e1a9c6d0401d86c61f944d18bcf191e26ac60789a5195e0bbc4ec802d00260074008802b03f60d046f4840f133e192c33e86ff0e4a1fe43fd801b07b60f643ad916110361a2c28390bc82830bbc1b1801300222584046814114061f944d289ab1346303c64789090dfe274a484c97b14060f9c48489d312f626ba4e9c02d005619fc33e864b23c2282a4d7ca03002600443969109100a282c36a881b09b2180c8f74909940627dc635880d1416442436b881d04a2213a0a0ca03005a004c008802b0c6a1f5c33e867b0e6e1cb400d8a0b23ce1a9c503408d873e004c008808d13660f9c0a0890303b20d8c17787e5134a26ac68b8d19198e0c7418c816d07be015413f828704564684866863b122e21ac02180c7090905060088013136607641b182ef13a600743f289a51a320c7418c8141234218f431d884d0186278a0a0c16d0022004c4d989d9003a1bfc14383df121221ec38a8a0f015f211c406408d83b20d8c177839f13b200743f289a5134626bc68b8caf1a32323c5e79119063a0c641ed858910e621dc44e8f5d12a2023406380c1028202bc3eb8b958cc227be231848492a310441a18197103d162638e90cd055b142c3fc408d83b202341b187e5134a32bc88c801d05de346418c83db13b21fe438e88771122268c64789ab181e33ec507801300221c244cf91d10dfe0f3418e8bcf13ee00b401489ff0b7a271406680a7014624fc1a1863512a6100c37983c50b921622046c36303b20bbc3f289a51a320ab418e405f80be254404640af85de274c00e893f183218ec42680ed018202ba4c6c3d9131925468e689fe811b017c4f589ff011a170c4ef86c712a102361b1802d00260044015801b19f6280c3f289a5195e30c43fc899f0dfe455a02fc013002226cc02f8999011a17044f9408d8026004404649e3938a02364a9802d005217b42c7406187be2174483405f93d60d8c3f283950052009c09b89a3179e0e544ff811b07ce27ac1b182ef13ee018402f8027002200ac0758343068a100c0f883c5078609140d182b502260564136808d0c2213c42e685ed13c5046e08d8013002226a48ef89da92a30e544a849db8022004c781411b8022004c08d89b313fe21144ed8953219e43d44f949978bc61fe2156c0130022175c2bf91ca8237018c50d89ef13d6102417b89d913a6004c00889ff172a26741e9811b239a398c6d889bb136a3eac7158c8f11f63e4467783a9074e0ab45db889f132e284c1cb913106c243c442487ef1ef246fc00d513186360d0c0b19178972b27dc0148013002200ac5ca83311d9326a41c5818f8b862662031c0130022063c89880628ddf0cc421c83328c47118426f4063831e0044009919b136627ac03191b71352188c8f489ff1082006c377899d0fca26946578ec912be1f944d28caf13ee004c00891cd1862267c6ad8a030e26200c4a983cd0c32185c1e18269011947a6031882ea3933bc41a251b7907e20ba8cdc18f00c60044009883b105e44c62128427236e02320c7c06313d6063c4164997802600448e4418f8022004c4cb899d107e26a431187e5134a268c6578d1911fa2f3c0c788349d9327fc00980110b7a398c4e285d71d91063e0098011107626cc4ff82ef13b2009c00e802b08061074220844306820d0c4f781f107a6398c54082450752177c4b0818f2261265e4fb802900560cc419986ef087220ca031c99700c6004c008919b13523e044f384270c3a1bbc41851bb90ba241c1ee46ef93ee00a40158331088e0cca031c9eb002600444cb919b1352109c04483632376274430e89ff106220ec42089b300361f944d28caf00c6254c4fb801300224734731895f02a61bbc2ea40638026018c50584f723e230c28ddc997002600448cd89a90b263e028dcc6190b991bbe37783caa337109c0098011107e46ea5cac9f7005200ac8fa49e38b7a27ca4cbc75113d6265c045878505821e3c3c991fb13c6004c008898900c613dc5ca80130022466c78149e39416004c008898913c646e400980111312006c8f4863f0c4647f63f28915134547a68f48a12a3f7265c3c980130f1e19544fb87e0a337004c0088563233533360fd8367199a1f924cbc7510026004404687830a9a151c3c8878d13122e544cb51f987ce) (ReplayFast.packedGroup 6 0x47c635491f0a46b0fec5e552338e021b52530c7db14c148c657b8b231d9e2c6a917c35714260d52916c01901c948a6198832d030248a2915c303065a0fae1f483eb00d548a614d806aa44f0c2c4dc522584d20f0c16386f49f770a947dd52238ff21ff438c83d710e548861c88393008d487e291818500d5487625a8c5d0d3e3f5407e803ca4370fbc4065219901e202c1f88d44a42f2f2c1ff880ea42b082c34d52139092484c22a81b500d5484e42482e708a5242e1e983d90826242c4395211895e1a72907c61d241b109c418520b907648263c99207884a20ba902ca71002a005c4dc52038c9a26e2900c3051d9147fe182864f19be0c0418190050a2e11c423a86990d42084475191f18d5e1d3a8f7c02500461992390c05713061c828dec7e5183a375a8cfd19f0b9d465e5328017002a2662629cc5306820d0c0fd80f11569314e59f8981162100460088c52a2f700448bd4c4d802231328bec01122f9420e0089082997f004465f51638022465a7cec0111f39413e008904e9aef00446bb4ccb8022332a78fc0111e3d448e008912291d30044474504d802241326ccc0111b312e4e0088b92a1f7004487d503f802240fa041c01101053f760088fdca013004480447ff80221ffa040c011010100ee008803a810b0044042403d802200f201fc011007d337e0088cde9a2b004468a4f1980223c623a3c0110e8d3cde0088f369f4300447d04f1380223c4a6a2c0111a8936760088d9c993b004464e4d9f8022367a5f6c01117d930ce0088c32988f0044623406b802201aa5f3c01117cd2f2e0088bca9fff06140bc83c69ffb0d7c8b14953995e24fc3fc8f9708c6177c2ed8f6e929700447ff91bd12a6252c7fe8d45179647c4407884519e13ff600891bd1ffa27442c580dd0302266440785bb108a26a27ffc011237a254c042872d0e8213dc8f78011010a254c396874109ee252c65f91bd1ffa162c0ba85d31ffd47d628b84f6a3e30a6c68387489d9300447fe4953a37a3b244a951e98a2613d28eec28d23b93b26008808110263b2440591e1106e33c28f0c011010202147fe862699e333c44d44ec98b9e309c489c17702ad213e008803d00763b24427830106ad213e0088913107621144d489b107ee020404191e1086e213c8fa4e59830639642fd51df851609aa85dc01123bd38761718244909f3b24489883b134221144d483f723d20cb40088ec9122620ec4d08845135242ec1fb8083129638748f48299065e213c4b181e5197e0bac0bd8450a3c3004476489131076268442289a9136242ec1fb894b06060cbc8f888131c3a45640ba8cbf23c147d640991f192a617b42de89c49d93244c4d888451d91244e00890bb07ee020c48991f107120bac14a880ca3e3004448990bb07ee020c4a58867101a387414a852305d601ac3a4818303ca0cd28f0c84f12c5244e1fb880f00220fdc489845b129647d47ce90bb0102203465f85230e920a6419a81bb01be346c7fe8b96922700441fb894b23ea3e744cf91f1080642ec00d802f1286244c1ae838d07120e2c1ba89a912c226644dc880d0dfe32fc8f08963134210744af82f70c721f944d289ab1346345c49f8eab179e197c32e8463204e0d0c10d81d103ee03bc05587a710aa1d5c44151fb87ee05fc40751f187ee114c22b838b23e247d68818952a3e3004404081baa3db05ec22b51eb82fe06ea88dc17902b142ee008894b1b3e254a60dc36305de306c3f24f578a5a42ea427c01b133e1d5437f802f1286195c31c87451eae381440e8199109e1f948b089a51a42345c4bd865d0daa310c28284610556446a427c011133e1d5440e8403007a00ec1ae8359137210241b1895f133a0c0c1f3884e9eaf004401f80391392272c4308eab0cba1e9423e8f56a3d300448f08e1d01021f7c181830112be26e420491e902ae47ac28b85d312a547a600891e107fe203c181895f060226e420487df102e38744cf86ff007a020c01c8085108e006c3cd8f230eaa337c40e89891392272c31f8ccd1a063aac4b087e50f4e07948f651e19c3a148c8f487df06060c044af89b9081247848f5c011102e267c01e8083007202144a58cbf1a8a01ac4b1801b0f360a6414a86390eaa337c40e898913923334681896123d61f928f4c0111012148c70e899f0dfe252c017894323c232fc6a2806b12c6006c14c86390eaa0cb41ae87e522c226944d18d1712f6323c7f38c430daa381440e8d210a0a0aac2308199223547862f98952a39727142de89b09c3b00444a58bcb07fe472c407883b1c39477e3a8875b19be26228e5c01112961cd48e551d1865e0ccc1c881eaa39b158426751cb97da254a70ec01107fe020401e803b010633c44d48c5f071a2114407817f030611541978303086d33c60088ffd1f012f5e32786a0909f00440418f99109e20725eac1c304092886241848117a9277e6288a2113bd27fe0fc90db0d0d277e0e88bd6923b0df420b891c93b7004401e803b05da0bbc17889b91c3a257a00ec1d305e60c72009c37d06b10046009801113b600748ef89a8803b276c4ff801d002600442df85b113be27441c38cf08a5f14bc62d51c58c9e1e2c8e751c18f0e20ba8dfc1a3021d46be4ac801aa337115422887c9109533b6676831aa31b1d9440e513189621342678ccf10039442641f87eaa1eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46623cbc3091f711e5602c817500d517f63ca808b0f2d17e62fc80670bf9242e1ed890aa3af086400351c9902e001a510c0231441464601b9190a37f0c3c0034ddf8046377a002c8170009388601a8e2089c3138491d51a186da46827b8c4731ee1427e502909ea27b18e49194e9f8e723a7a803c54d200d37ce31f8df29eaf025c7ab51398f0e2f5a886c37d23ad11862309138a1bf0c1c89e411d84f60472836c64d20d9436615e826a9d5b02dc86f4e998c9e4362741c4d30a7a135a694c059002a005c4c44c4198822a6262bc0b7237d2a6602c8015002e337a544cad7041a2de2542c0d3017929f602c8d2894f3443459a408f870e3b1a02cc0591512023c54c8ead14f22a1462b808f153201647638a88811f2a147418a7d011e3a62875c4990b1d023e2c9808f00b22e845444f358812409a748c3931d8d3a2e1e68c1a9d0b21144054e3d907e346a712c0c10639372e7dd927c9b8b20dc3f44dc38c0a38126e0c307085a0d4a692c30102060de41ab4ced82060dfc9374ca1860249849174aa18032055a54ec7511d092a5635b8c6694eb0f4c0a04a718d7e1282534c6071aa529962eb858693af0f4c3fd49c387120cb2250c39b0fdd027e1838d5a813b07c4650409b8d160bbc04cd1c912ed01fe424907c80b301fc04c8aa100b2027c532883f1ac501fe04c8aa100b2027c532807f106e410203fc05901322a8441f8059013e299404c8aa1073233b202cc0991542270c41d805880fb21ac021822880f73494267405b90aa128434240599532027c5328a8500fa01ec03f8a9d13ae1c4c54a918100b20d741ca837f14d229c40ec82ef00b626947488d171a3233ec866831d0bb6370202cc9d7153a1c4c04c8aa1013a026c02c841d08a20f3402d89a5195e1fea02dc07f00fa01ec54a8e3d2301016603f807d00f62a548c089d7153a1c4c54c80991542027404d805b00b229d420083d308a21fec21189bb14e2340c79a4a959532027c6e18a6493af2a5404c8aa11082270e54c809f14ca270c4eb8dc3950a16f4748924114f1370653c87f188fa1fc26c6cbf91b19275e04c8aa100fe01f403d91811b862a7404f8a6519da0e5453489d71afd33b604e809b00b60164924845a93af34646578e8b01322a845268dc50ff5270e54c807f00fa01ec4e1918119da29a40ec8a8513ae027c532880f079a306c2db8a711c4a29f2676c099154201fc03e807b138646046e189d7013e29946e0838314e20bbc3f289a51a3233b492b858b14f133b604c8aa100fe01f403d91811b86275c05f8cec9b830264550807f00fa01ec4e191811b86275c6e590eb0132370455050eb817e01fc03e807b230229c417787e5134a34646764dcb813e43aa4e1c0991542275c75e4863871e037c7d8409f813e02645508a850b862a6443185bf138629e453e85870fd213046e585a69d17026455087131d162a527fec7131ff9491e3bb8841209710744174fb58c6e454204fca8501322a8441f809e9b8b29d41e68dc49e970e447a54ebd9076219a75ac48b0b0d39fe17783449cef176c6de4e6b8c7a06f432f4e65884636aa04fc5c31531026604f8a99150a02647354e3987ce204a536c76f103a0abc94640999cca268c5e789a51a3201fc03e807b1c72460404f8a99150a026c04c85bd0b6e3a4453c8a7d1c463ad453882ef14da0e5453481d9209529b604e809b013204e409d80eb14da39dc1a14e6580fe01f403d8e392302027c71eca99150a16f43f285b714f23ad453e4e39813e2a6471c8a79150a026c04c85c31cc938e604f92809c67345c32e4deb85de3ed2601d0411a36038a546c01901c5027e04f8a7910c6300c5468c61152a25643ad8a9d108a37ac6398a711c661fa42c585870fda39fc26085aa9c672a345428a7d1d7a18147198e29104131864248d0c98072a1471e8a3114fa0e64601409f950a027c5468e3d24fd315e1cc8e38813f01f403d807f013e491c54e8c6123024a4c1ae8381072e0e645388a6914ca07ec17781d918ad4a4e40b9247153a3184422809d0136116c1f38a750fd64a463648006a48f027c542807d00f601fc4ac85db152a2124948835d071a0e041cb8399230229c45348a6505de07649238c579c6a315c9465291813a026c22c845b08060f34723ce711039027e04f809d0ea21d6c54a88491c8d4a3e2ed87f8a51b18dc343528b86024482944c7090c72376c32f83cd039a0cb2943c6b10d353c9e0fd8f26a50b35cc12752838e4e202a940d257153149fe2d88a7ca4fb1d8c3d64a6d817e0c6c06f8a6ca4f70c0c3f04f7189263dc293cc26b24ef1e7437a5275931a2f8a939c5e50ff949c61c98a30a4df084c1ac526d8d4a1faa935c763081e2072934c37d1e51499e3b7881ca4cb0394199452d8a5a14e43d2526389e617325d4c6a91751498619880b11e2511de23b84bea4bf3074330525d82aa0f2292dc7090cbd49663ef837d06a9495e2de8a849b7b1c4c6de52559376389c34252538bb630c2928c4730939493e0aa85d2a49b38a440e4e8b813e027437f87091d15371604e809b1b89492e1af8ed4a493116420e8400a48f027404c81f103f629a41cb86c50499491620787631041490e09d81390162044a920c0df0b1548fe33087d9063948f626a916f09ad48ee39784910de6152c23d523986ea0cba91bc2e90f99) (ReplayFast.packedGroup 6 0x2e4a9b4c64926d14f9632486a7260d4f8e4d289ab195e3aac7cb898d21cd4f860d3830707963e8c146826ca7bf0f4c4eb8901075146a62e191a8a7b74f6c1e553dd82060dfc1ac53db857a0d6a9ecc3d31f0d4f5e2198435002d4f562c68a3d01c54f4e1048358a7a31ad42578bc2a79f1ad49a9c79126a54f3621a80ff06b14f2e25d803ea793495c34e4ba98c922ea29e3c10b08420d6a9e2cfaf13494f0e25d86a0a783105c1e253bf98ba4ef60849396a7774a0493453b9835a153416393b7802a005c4d053b5821216ba9d9c541099d4ec62108a7d06020dd420f908306ad4ebe9cb86a0a75b1e2c3c49082a7571dfc3c09082a75322cc43b53a789e64c5a9d2c30106ee3ca29d1c4bb097a4e8600a803ea73f005c00a89d0a73b0c041bb937ea7370c041bb929ea733126c2c353978ca200ea789cf1301ca01940f553958d36083c620539385220baa9c8c6b50d3d421e198832f146a421c9bc522983ce48a433e538f885a20d24aac9550c654e3618289a0a7170adc17553898a4621149c4845708a605fc1cc806b051e30841e353898a460a540358fff056a0bac393826ca70f0e5c229845505c605fc03549098ed624229c2c37f19a94e0e782882f0f06420a9c0c0db065d4dfe1068356a6fb16f45ad537b8f921efc14e537987ea0fcc03553778b16161c0c0852100d54dd62e785cd029a13ac0354c179c561f743208c169f370fbc7cd536f9b664dbc406880b0bea45f29b9c43325f939263b28e491bd14dc6422904ea6df1cf48be43a39392271c4bd87dd07461b5a8fec63f23f94db63c9882ea6d70f941f1806aa6d31a9c620536787e20fbc0355365901e202c1f88cbea6c7105c1a94db9903a33bc6dc536191fa3c929afc3bf261d4d761ae833120594d6e3bc877b00294d669ac865312c14d6637986fb05821de4996523581a6162a02cc0592469484e02c9212a43f016490f522180b24882914c059245148ae02c922aa433016490c401180b200428bdc05922f5313602c8c4ca2fb01648be4cbf80b232fa8b1c05922c53e7602c8f9ca09f01648274d7780b235da665c05919953c7e02c8f1ea2470164891504d80b241326ccc0591b3143ee02c90faa19f0164867503f80b240fa804c0592011005602c8014802f016400b4f1980b23c623a3c0590e8d3cde02c8f369f4301647d04ecb80b23b2a6d9c0591b65351602c8d44a12701648494d9d80b236726d3c0591b4d327602c8c9c9b3f01646cf4bed80b22fb2622c059188930ce02c8c32988f0164623404780b2011a61cc059187101ae02c806a97cf01645f34bcb80b22f2a88dc3c90786069488d4c0d8aca159c606535783b631441438318a6ab1ab43bf935389661a7a9a8c0591726005400b803f0d3d387e1c18e1ea69f01642f785eb00d54d361bc9336827f21dc09f8882a4b718e492d534b852e35ca9a4c38321194d1e32689a8a68b01648be880d26870a641994ec180b23b02770c0590c2e18647705341905e495c1ad533f80b23c643a5533d80b207948aa867b0a4248a299dc7d906894ce657f81fb16b90fae02c83eaa66f01646269192a66b0a6c14c8334a667036c1c58fd2a6631ac4266532f80b22f2c37a532d80b2005c4b0528180b20d5c34e92810d354cae2a393298baa321c2e6932782f24ad2992caff0b7a2c22991c0b102193e8e0d68fa29a3f0d7c0fd863703b219844b2896d18aa2f3c19f88eb251a1a241a0834513fe088c18c831d0a6e065413f816d10fe347a990c7df0d3a3f5498fc2c504214c76410931b9c524a3298cc5eb0ba54c5e37d86f3058209aa98ac059002a005c4af5313a61e1be2986c3f726194c463bb86f9105e4c3e15f826aa61b016490b930b1f3a2d2c2fb8b270b7a2d543f6839321694c2e02c85f10be645f47ce521780b2485c405530980b22114826530780b212645d086770cf628f4291829900d521d61cb8874a60b13bc1364c658d6a3192981c10906b54c06185899ca5ff006408752fd8f2620d295ac1a325694bee3818aeca5f306b497452f7829a0f2297ad02b15d94bce3b28aeca5e31b1c93e52ef808a490a976c5730cc14bae1b48adca5d306942e752e784b640ca972c78310594b8e0838080a5c306a405e52df938e2f0296ec40905ee0d2296dc0f901014b660038adea5af256457752d5841236aa969c2510dad4b463a892cca59f24fc4e38822a59b39b470a52cb852e0f0a964c38106a53fa631c8fe8a58f2b7c17b8adca58b145427b52c38ac64b068d187f8a57f2c7458b8ac5163229cc57b8a331ff94af658b81d915893f067e08ac2a57717542e6817902ad4ae60328600a56f2c743898b16a56b02dc0ab52b380b220c4940882c9f873f0c5a9508380b2005484152b18c6e19724fdc9fb16954abe07e80e702754ab60e681f10596091a955d2a90baa17340bc851b0c014aa629d85110ac14a9e5d785d50b9a4a960bc92a38a3e1802950c1010b5144de89b8e56a53f08241a9529d88664a6294dc61b0f1a20b294cc78f105d4a5e1638798a52b016400b801513654a4e26984d50a321272940c1a9187149fe022824ea4fb01141265257858a2e4a924c5bf15592e4e02c8b92a047016430e9023002a481401e803b06b548ee4fd87f8a4670c3c8eb519984324722002c30f0009138632984e09fd71b347f54fb98e1a)) (q (ReplayFast.packedGroup 6 0x31caa89c6112a1b005c00a8ec8aa1316a42d39083021212dc01f54fd8b1653d4a0154f997061d945bd54cd96362c5c58f91bd163910ee21d9403034a50bea7a858a887710ec5d794cd285d53ce0f6829ca967174c0aa91e0a85f52cc21d840329e653f4a84942f2a1a53e2a88c6b300bd53e6301847d29f1543e00a801aaa1b53f418394f10d62542e32a8edeaa1310eca5986c329f9541e1de87e0a9fb53cc5d794b1080611f420b94fd08fa50bc301943f002a3b049028f090d8e0d9c99654fd8b9a180ca1f93b7002e00544cf89632056006aa79cbaf2962130423e842d178e481400b801521064a544e2899f12c6321c384939f1fce259462a85b31d821b0c35886c900364cb469494ed83f62f72a59c43b175e174c0aa83bd29e2020aa3ecb67210f16f45c74f09a966537440f89c91a061f94a3e443b975e52c4264847d29da421ca7984372a1253d478485cd0c0618442a6843b2a0e506c7428dd5880650dc6ea86b529f9506e1808d8e9bab100c6ea80070fae1f6458d8b1728362c72a83c4410872205221dc84729fe10ec40a54f3975e52c45e38f0929e61742843cbaf2962132423e9507086e5424a7a8f090b9a1844a1f83810d861ac4364945329560c048435509975e174aa83cbaf178e541678485d2aa0727144e885b1225d54062de8b149e13005c00a8f090939514e5b88b830c72514aa7fc8470fa153ee4898812a9db021c5d785d329da1734a79808b098253eaa7ecedb1bab53f440f89c910c250c42d98b6f170237545c354fd969216cc5c754fb8c4e16ac95a8177102553ce414880aa9db2ebc2e985cd0c06100c23e94ed084a107ca7994f98d621b24a6854f3810e180c16182c701161304201847d286e53cc31354f7971e536457a54f5816652a2a79c60328723f3c9d78edb28ea504c40f89c910c219749be53af8b5602dc9d754f188e61f82a77c56323cd53b604384cb05720b1c04584c909821f44414841f087e111431385ab29d702dc75694a9027553a65b88b831baa2e22a73cfcf0ff553964ac8b86a9c72cd4a70c5bd16c9537e2d98b46a9bb3fbc5c854db883e530aa6ccb73170a2e2c58694d786c646f2a6acb6729a7170c55f54cf9f9e533c5b854d19db6530ca64881f1392218432e8fcf299f2e0c3808b88a99b204c1d985d2a9972dcc5c28b8f0c7252d2a64cacf16d22dac58094c7a31a53167148ecea9872b6c5c88b7d170a2e2c5868fef03f6259462a8bdca983001c8178b1ea97f207c40e94590eb65172a5ec2c7057e1bd2a5dd4b9103e2724681902f15ae466458f54b995b62e3c57a836d15b62df45c79183161952de3098b96a96b180c3308965191e207ca365475a8ea2e3aa59c96517f2323c4d5881f0fca2e3aa58c1ad034a1742a57c00516422b1458b9479163552b6a5394ab800e2c8c58b8b1912b22c72a54c17502ad529e0038b20a94b001c58f54a396e2528c5c44d1d85e23472a51cdd71705528609b813902f6039aa4fc63f0d0d52762b18b3b0b7a2d12a4dcb310ac62d0aa4ccb2f0c7e2cb2a4bcb8d17122e0c56c8b0b16f652563a994938c7e3332a48d3391599523e64e8812a91b4de4a45c375065952265cb94878982169aa42cb91170639245bd50d3a1a62d92a1ed43d1655520e409843d1015520676d947f8cc23fac57681d915a551f65c08b6f1fd22e3221fc441087e1f42a3dc38b232551e638491a0a8ef2e0c8c68b7aa8eb2e045b78b79171a46346a88feaa8e751c440e5153a2a62e02a38cb6b0eca2da2a37cb8f28db504c59b546b968e51a62db8b64a8cb51945c854678b7a2cb2a32cb8f15b62dcc7fc91a115e9518e0fd8e48a8c32dc452d8a9b16f62b645858af31a3f0bbc68f531d83f64c72a2fcb91168e18145b25441a8822cf2a2ecb5d0c0a2cfaa2dca9f14be2b6c5b98b7d15ea3ff4586545997162d0c3028b60a8af2e2c5bb8e4916fd51565b58e4916d1514e5c48b91168e2e0c5b88b650e021974a28cd511b853b6e76d8b6b0c7e2da28b4d169169151165c58b4316c21814a22544f968a18145b1544d96fe2b545b68b8715de512e31c91a0a8930b8c14e5447973e2dba8aecb6722ba2e3aa22cb8b16fe2db431c9443903e354432e54418c0a2d6aa1fc611172d50f62ed8b5aa87716c45b0543997122e445c1902b16e150de5958b37165e40ac598543596b62d7c8de8b62a8673a845635431967a2d0c6eb8b40a85f2ebc2e64f4da85e50c47a68aaaa86316c42da8ab0a85f2cec9248b24a85b0bbc8c150bba1761d6c3aa8e99131150ae1ae836306ae4812a14c3032349509e0a681810791509637f87f8a847170c8cb51afa52a46bc4b1542180d613ac80452f787d64bdaa0fc1a3016e044aa0ec5ef0b15506e38086392269506603380690801505e9468c8b99161f92a0ac6b91a8d504e2de8b66a82310142038bb6a81f07941c48334a81b07e43b38686a26f18fc89b540b85ba107c22c540985d21abc126540797da0fe42f989d5082e054ca02c45308ae0dfc0dd5403a33e2fa42e95401a33e174c5f4858ea7ff1de43bd9082a7fb1224268851108f54fee035937927014fe628f9378a7ef0bfc48a53f58fc20c1401f53f38fbe0cc29f8c1e106694fbe0809082a7db1924354869aa72312d49c853eb975e13429f3c61d27cd4876356921ca7d303f405e53e78c36) (q (ReplayFast.packedGroup 6 0x52bc7ac93d72b03375421b53d78a3e4de49eb94ff247155be0d4819f026704cc7af48238766022c5f4956f07660d3426484c129d2169c9a785ed0bae100c23e84cb2b021b0c36486b1083e56148208d1b104556160438403088a110492188231472020a411d4ab16ca2d1c5c886051045560616182c7010e107caaf9580ab0751ec7af5581a9fa418421f844524863d7aabfc08b086d55e62d692b50ba953a61d9834d0bda175c23e94e9035a20ac30b84c114fa1324aaf9579084a005c00a929512c61b0cabecdbd003555e630b8613105620a40d695792af7559c770557985721f44a7e555f8c6a1a8476d54e9869a37541d9934f0bda17bc23e84c1099210949eb94e90d6220fc41685470baa390c0ab54ff86120212a74c5a70bae108ca7494fd0c6a3b6c3c886b500bd53f6a678d6f173e19745fc89bd0ff251aaa17d4cf285d53a6420878320c14f5e6ea8be9002a55b26eac089034a2fa42ea4d6f96de2e346de8b86869b0ecc28f847d175e13042648da324a2006421d8d6f0baa06b49eb8dd5069a189c0458a0b086d0d362d587e1069a364ca65c845208137569eb81ad0c062fb4a658017086e153430894e91dc63752a74c2e729fd532e5f682c7057253fc3019437058e0b0c3508edb05720afc2018c9d053a0734a65881f13922184330937d16dd536e3f0834d0b554f5e00c88290c2e4f5c4068ebba2fa3aea6b7c3b30a3e132c9288da309822ebc2eb840308fa53f4abc81ad1ade005ca1f86110d861ac4a2994cf28e535be30185d7080652d436186c90d62536c76d955f171253a46b78b7aaabf533caaf54b58c06100cabd8b7117062e445c694390c721ab43638b7b15b23924784821d296955ee16182c70c06175c20186a10c02060c0bf947328ea3c247e7835d0d8e04ec20f9014aaf30eccabbcbaf1b4655be00c956d88761752aafc40328e73b6c3fc89bb136a218464794dd0cba51caa7ec019087617540d68617084a005aa17cd17195e1fe4a74443b82f206940ab43b38766126421d52e98f3a55b221dc43b076619a4a5e942f25d206b4a9786bd091a557ca7e52e988764ba41d9556d8dea0eec6ad532387d60cca1d9d56f2ada4be4a1783b3264654bc24580850c4e557ea978ec8a6470eccab692f9285e10ec045842f0852557c26092350b164c8c2d58626aae7516c5c543b3a5f250bc21d926317fa4dd42e7808312c6021401d803f04ce0ecc40992950b5a55bc4d095730dea193c694895900361b0cabad5671d8155ce01f803b0b5a020c042956b2ae33e04760556f883a50baab6d42f08762ebca58924f0b9a557cab4882b0a9a005c4e280852ad63b042de912eaad71b0c358879caad31be41df85d2aabf0b1c5d88082a85f50bc24c955eaac3271c40e555f887650bc33494bd2abe401c35e81ad002a005ca8994fcaabf10eca1792e98cd252f493184c10d7a4ba4a41803b0b5a53f2a41c8e5002950bea4195610876557c97c95632ad20054a17919eaad3558421d955f25f255a424595131fb955a6ab0843b25f22f2494a843b2abe4be4ab08bc9002e00544b1803f2106321c98a95631052559c4d486c30d921fb400d896106ba3d541c69180aacf005cab2c0151f01558ea1785ceaac310ecaaf92f901160b1c5d880830982162ca7a80b10b9e16ac2128626a9cb2dbc5c78b8d29ca2de2aafcbaf2962510ca8285cd200e15349288069262554165d79504a8870b1c8129312887710eca2186692a0e500aaaec9b91342267c00d89611312556ea7695599c5246328e5d1cb1351555e5fe95270b9954be00a8545249d53f64d489c50b662742a21d52f29fa510a9eccb1f17022e345c393d915e155565c795190fc9554e9bc8e4f860a393a626c30106ea3134196544388761af4a21554397062c2c5bd8ecf15b154a63fe85db165e3e1c59853df85e24f7aa78c9a5134632bc647881f29772c8caa18b90a887510ca94843b080653c430195532aaa1b04a5d55558c061aa4a52902f1346001c647881f164552eea5d80071dda2b7aaa9c43b288654a4a78952f086e022c31386730982123476485ab060a02c43775551866a53d42e95231963248c456254b996462c3417b94b8aa5310ec35e9528aa9f4e7c2d989c4aa9b1e6c54c5529aa5254bca908b96aa7354e45905125a24a2bd2aa5cb1f17022e1c57882f10e064f7aaa4d2b50ba1551ea4683750a265494a7a85d0aa8b26944d18caf191e20745919543970a2e2c9ec8af4a88754bc21d94fd084a19a4a21554196c22d745af8aff29da2b32a9fd3790665510ea9794432a7b185c3099503802e0054a81553b963e2bc417883a8aa7300145795537962200145715535a9c62e32a99cb850e062e2aa98c9c5136216c44e8552f81122fa4a58552d82660d2c09d552b800e2c8aa94c43b29e319a4a21c7e10b9e173405d95268877100c23e92f90876500c0aa83b3077a204ca9385cd08321074a2194f11fb9510e3018611276e005ca21552797d211c404252f5a5ea2ba2a92c3010661548e95e8adeaa43107ca89551f9db651d48ae94bf13922184a748fcf0cba2e7aa8ecb1b162e2c4458a8b1d0c0a40aaa8dc35d06ea001ca6652f3a5e62baa411cb8316162bcc5a38b7b157a1d946f58e2d10455466586836315e9510e94a8963133e18e43849442aa2f0dd451a55159092) (ReplayFast.packedGroup 6 0x11c4239943528ef541c2ea54458a9e005aa1ac111002211c423784c9286a0ecc28f84cb08e611f40d69445297a2ec43bc8016a88b06b4a1f94b5002d50d62178431002e185c3c1854e8023004424c83b30022562c2f6851f286a1b1c425934f0b0a0444201847d0982132c35a841b082e0f8c17194452a3e099c974829d0fbe08fc1e4845b283e04dc8f55445a69e0f8c20b85ed0bae100cad1944504ce4ba43ef925d1d915116a678edb29ee50bca3989c728ed39ce5b98b8b1ce62e42a1ac0110932562c0888417076600449a783e308361064ad385ed0bae100c23e86cb2b5e50d44b99588a86b533ca8e915d29fa5114ad89079286340b48179435134a181468b9430ab630c0cac155af977e317430890829bab06b46ea55ad8fc20c2c764510ba2162cf2ad5c6690fc156a63048b5cab4f004424c83b3002217b4ac5934f0b0a044428f840308fa1304356841707c60b9cad383032b46560aad3c39f28c2569ca79c26729e5569e76d947528ca40bca6489a52b4b345ca4055a3a69e0f8c181932328f60a2c1e485c72b433ab42d6559f88565676a8985a6ab37184ca9b8c391059562e20e8110aadf185c3c68beaaa6f184c2d3532386064c8a008c3b30222368c33486730d4e1b0435c8def00214ba6a5e82670dea1bec278879c8023368c0089537297a565c97484f11813302437d52e9a97a4ba2a9bcedf080654dcaadcb8f17022b5c5bc8b872ab62c22a9bd02f1356268c6078c8f2a8216f4ab754db960a1c0c58340118a3e0c0ca92922b0c02110400854b997da0fbc8914def972e184ca4341118766044433494db297a52e435e8deea97353c480381ad002d37be1d98def29b6044433494bd2972562c0d687ff0a9a544c31354b9876637bca6d81110cd252f420184c10d4e1b0435c95972b3610dc0d485ad2b0e52e441494a50b6654daacdc5a71dc620a4a5285b32b3354dc5a455978b8a1bcc2a6879c9bdf536c0888669076637bc2e2882b0de5565658f8e6315e1564e00a91970b6a2712ac8c32d066a0c14072558b82221264a44556d861a3b946608014aa430d9c8c154f1803213ccab654db82221234a6d4d9d908a3672a74c1ad0c2229f400b82c70d41536e088849929d206b41d981110ce619a428f84db09821a9c36086b9296e53c45f6952129b62e5aa90c4371b3a327422182bf053953c60d686030806562ca788829294a53042d9946d2a4254daac5c4030fc20c04182955cab0b18049009524aadf2cbcab78b36aaff398cabecaef18622bb2abbc333065a0de4072556fa31a2cb2a92c183030a0ccaa74c1111bdf12646f7548d811255faa07c3772a49490e6188b1aa15f4de4a074def822219cc33484db2911336e180948c90532c3c59b800515c1208e41d8d9c869b0de4a92434b860a1bba088c3b3069a04440d685c528860d2c5d8843f8a9a005a1a5c34d076604442e29443035a10fc9a785ed0b0a171c411851f08fa132c264882919b6189c21b8fdd12e61534a7f86f9017a477c144834b06a2554c12294ac99b717b40d685d71056185c3ff8015252a18d4abe8962905306b436188290c4e10dc7ee94ff017a03ec7af4829905220ac830443f8a3e368c9289007002d0446411834d0766147c260847d09961324abb85ef0b0a17b424594e9087e336c6f786c90d6204440d481a5010202f418294ac822304441cc9041088a490a6f7d56f0bda175c2018437297a18d43ef864f02221b2c1ca93371ade51ac6f78b171b7a2c726f7d15d1eb242bca5f4cdbab0a336c36486b11bde0b1cab584f129fe0e0450985d5256a0d5a6f7cbeb083e4a549d894aa99b7336c16391c7002a25cc27886cb0baa0df495a81371ebd336e20f958a887f4d3c20186c30d5a1b1c6f7843f0ef610dc0d285d50dd6561c00394b929822c4458a89a30c0a336a21fd34f20c210fc222813b1ebd044608884369bdf37bc3bd877908424c54003958f8602545a6f7cbeb2b0a107c830843f262a10f46f78006ab0b06a40d280812b030c2405e54e987660d34abb848b0bda132441184c10bae11f4a748427084a563435895850f1a5602ac6d58b0f1a5622ac5cbeb2b1300548e34111a97a510c04181110fbe172405e55879d4e0202ac2cbeb2b034a5400a8d290036258ca8dc6371b7953a61d9834d0992147c3bb8bb1093a4d3c4209060a7af460c56249819c56340c3f28b1f15ae2de44c08b0890470d341d984c1290e06b42e286112886420c2d5434d8766175c201847d069a16142f694e9104606b4a8d95810c4e022c21b838118e610f424586c90d6253fc19793d6ab03546c1d994e9069a17b42c2851f0bae100c23e848b0d921ac49eb9201071a54b69bc832eaa37208c0d6860329d20ecc1a685ed269e16142eb840308fa5474a8d8627011614fc2a68f5f086e132c83084452a595476a6794390ff226ec4da8861191e207ca6e551b90460ecc1a685ed29d2180c2eb840308fa1ab4784835d09161b1c9eb8a391d91208ea7483b3069a17b42c2851f0bae100c23e882309161b0c36486b127ae0e349bc8a39065e0c04aae53d7800e2c6c58b8b210e1251ca411c8230766147c260834d29d2169c2f68585080611f48ae93d72a3e547435a800726f25604a8d8deea7af0d3424594e9076613042d3847d0bda4574411858508061ab43638edb28ea)))) (q (q (ReplayFast.packedGroup 6 0x55b2ac3d5872b19579638989d6abc74a9cae4d5c90b15547602f8029002211f436584c129fe547489cd13911d95476365864f2a3a578a89cc64f12e6470430c882522721bd415e8a98abc7529c00394a5162e2b14a918adf256e19941b68d8ca9ff193c4b985a718ba185484193ad0dea1a8413290d8a85f193c24e8baf00d24c5a7a9cbb313ad1a3e41a8f090b99017e014847d00be1a3ca7f85d72b82130435a8edb087e53f4a1789c71ea553fe9ae94feabc307841964fe9960225645834d519aa23fa2aedc2dd08a557361ae900f05ba1162aafc9d715cd53fe24e8baf00ce1ad42e685d328e7390c7f8468f88fa1a3c2eb84c12a6e1ad476d94fc8d1f57346f741338cba50f202fc029002211f4260805f0d1e4d742eb8133000e529c58b8b1b163a18e46de41339ade5704a3985a70b563b24301810901fa04caa39d4fd238e18d4753535da9fe500ca60858a9e13151c5f44c71851a0cca347c6cb08fa368c24e8baf00ce01a42e685d32ba2071c30192b51dca1a3c0f5946f1e124d746384133a02a31c202fc0290982132c365801108fa54dc6f795cd0bae17bc2c2934f29fa18d43f0805f0f261e44acf8be90baa4ad4772819b0265017ea7e86350fc251cc417955f00be337c15e82b7060a02e40f6829d089604caae6d4ff2806162c30c94f4ab07034c7af535b93022722014c47d2b9a4d6c28f8da30b0a1b1c3568c1d005230749bc95d701020c1405e947b2a0b041c7af40298a3e4de43568da3269e0b9c3638029002254143dc845708a60e2c8f555058a3e4de46d1934f0b0a541427885c52bb61bd43ef94872b05576e9bc8265051600549db8d29262a54fc19a8cdb13522584176835d2bba26e2a82d0250df240148ef953ea6b74d6c0e386ad0d8e2ebcae6847d0b16307406c8080983b001c58f8b17158a548c56f8b1906da30729adc6c726b54ffe1e983aca6b7573401480112bb61d443bd935b0ef2495c9ff93b712c226a4a8295630c0634141ae836706b24812aedc02909825734aed95630b16574427886272bbf16ac0588ec8abbb10248c155db893a2ebc03380690b9a174c37c8ff1016e09ac2d5808b0c4d5766ae8858aabaf05440404c1d8fca307464255d58b56574e084803aaba31734a6085d2ab9b00a43bb80112b97210441755c98b9e558c0598080a58f49047af4eed9dda4b1aae1c03b06a956de2048af8805300a4ad395b32b4612745d785d300ce3fc43568e42a95f52bcad1d403219653060d394f4a95f569c24e8baf00ce174c95a85ab172d51d605990ca8d1f1f84347835a9e132c7c5b78b81171a2c243848fe31aa23f92638cf090fca56e44d28d171fd100a601486032b46004423e84cb09821ab43638edb18e2571ca5795b728ea570ca6087e501be0d7451c803b026d56deae085d72b9152be23e86032b8e3b6c6d1849d175e572403385d328ea570c7f892b50fca02cc1ae813698e33b6c30195cb18e256dca578b1f06ea001aa57cedb295e5732adbcc712b9e56dc51c8fdcab9f1e5c76455cd86ba1f944d18c8f10360dd49794c7188fa457463895c128ca18442d585d706ea405c5f492b50ba5572e76d8da3093a2ebc2e98067256a069c2d586270116084c1ac83752b6e4572ae4cb8f28ca4904a3655c7ab8e53545c755c7a8ea570c80a87e4ab8b2d8c55d85bf1665570e4d289a31a2e323cade8fe9103d56fe2048b08ab732c842048b0a9fd356e42048fe88053568c35686c71db6132c23e92a72b7e53fc2eb85852b82521cadb8f5f071604ec51c8029026d57065b98b85172253745d98e14ab7f4a9c24a84c10b4e4574a3995b726f20dd4a7f8585065d56f65908b7b17062c2c3b28bc09fd33fa458b55b9ab722c02addc2f708123c945e08c7d12a2462467783d71f2600cc5f14fe99fd22c6aadccb0520223f92adbcf59000e52bc58f55b581b200eaad9c5cd29fe2ebaad8c7df2a3951d658f8b09081251d2ad7c1d915e5569e2f68da2ab4713242609537002221046db959f0f0a0b843e8559f8c2e1864abd558b802a055aac4cc2108ad547675391c6a9ff1734ab1947781122fa2a39d4ff061226a404180812acd33d659785bd16bd004667a848d002110fe21f875b0eaa2dd221fcb770eca2dfa1d9c6030ba904461c6832e8023044467a843f1baa11cc2388011076611f436186c90d6251dc2eb84031dbe3b0ca6194cf1db651cca1789712a8533d600895892a3a0ecc28f80110d8604441cf85d7080611f4260849d0bda4d3c36486b104ce107497487df19ea13c42e285c90b4e0f241e683eb2b1610ac21491afa76e34a400a91aeab175184ab98e71297d33d637c82c72ad6153467a8084aa3b0044a8e95898cd219cc26d551d8766147c00886c30222175c23e84c1093a17b436486b12b121074a8e5589860637daa8ecedb299e0e7c201942f138e5474214959f297e51cc5c8551da8e65182a1ac30303d90046008848d286953a615f82b9053951dea8e9476a86b0444008843f091650d221fc47308e21beca5e8bb1077e17540d6843ea86b1324a1a801108e611bc23881111baa53a4a8f85fd172e106400b86110a9d547ea9b8b96a9d32e5ca7485a69adf2dbc5c086391add54762178617002d50d6008848b2869541e580836315d153de13386faa86b367ca1a54b58b7a2b32a1ac1110022) (ReplayFast.packedGroup 6 0x2936aa485a889b700a426d86b11499136e0148837219e202c4068da317da0a5c33484da949b0044014847d283255bc36184c10d9254dc4e7883f21d20d741c68381106220bc30c86172c12175c5268b65168e16e455e4a4d949a4afe95f8ade949b29345bb8b6915a23d545754a4d949a2db456a8aef03b214ba526cf67137621847d58e271f822934a408b6b29da2b3a526c78f002a46044b18a4d12c15826417935d0b165824ae8964b8dd61f82b24c30106f628d2b04c58b016a0c32a0cc011005255bc24e806700d21b0c364883f1a3620c441794190c3247942298457073206eab00cb15161e56162d88b10aadf1af4014459b8b362cb27c4d601168d26065c485db16c1166eab78b7a8693174c0e38ee4805300a433486731f12260426086a70d821ae4b049585294a2e1c5c78b790eb62b5c58f8bed0a3e0ff466d8b092b7e07ec20482f71782589c4e495971c56389c1a4868b01d6166c2d68b44ab0b17b4ac29501aa0220a2ac2c5f317da17b428f83fd172e4804ac2832d06ba0e2c07280b10b5a184430a85c5002a55b4b23c6032c7651b24c0c0290d4e00a435c8980ab0b4804a9f4981ac123e2428f80292b0a2de45c78b870eb62c7c33986c115ae52949bc8cdb161207ec2048bc1139238ac713898125ba1a2c1ae859b065a48045a25585ac123e240148673098212643608b972b0a169c30180072a562b1458c8b1d15be1d6cb22c36d1a09561628f9584ac870c144d4564181fe420a7c4c0291f12204c24b8c9c9f1300a435c8f88ab7b550c71495bcac7f03c463e563d9d9e38a45e055dd96362b4caee8b04ac3b0c048468ca0ab9f0d4c092835aaaa32cb42de8b5c9f1358747c496090052573caa8561b93ae2baab0cc7030f4d270e9bc89c2ac1f3fdcb0c8b1aaaa319cc35386c12c6610fcadf960f2c36521c30186111a0a2fa41ae9551205956fe58f95bf2ab558ce5c58b8f170a2df456d94951619573e7c4960900520044b1986730d4e1b0424b94872b9e180c1ae8cdb294a54acb1dc43f1a0958e658e800515dd58de58d800515d958d605b803aa5f74bec5775633ac1e00a2b18cb21162a176c587561d9f125872b16c1ab2c5958bea278b8eac5b068c2e850ffa1fe2cdab15d5f7103558760448be9038d54060039500ac33381458e4f8980521ae401486a71f1149e600292788487466c1218456a4f32f0456e4f89805219a47c48f0389e23c0a7c4c011005219a4b04961d2c321b044258f89098249e431387e10b56364cb14c0fd0075589e132962585b20a72aeec2f706ce577293cc0292c1219a42e787e101763b9403292789f13022404395d70f3a3e2422b81a10b9d588e01d803d0025386e2788e1aac432c543028b10ac3f0c041bb832cac3300a426084992c3156ee58a95bb15fd5876b0480292c371264360849726f220a4003950129495866aea8b96ac2f495c1ac56158b9e174c30b8be8ac270e9cb08c1910285583e24c8b9685031eb414087a4ac1b0eb41d482ab04bd582e58896011cc5582601484991bdd08d611a8450ac0f3b943f05605a9da2b1ab01cb5f17ba2d728f6c18123d93a365968af91d1a2b1ab00cb3b0bb62c92affc45308ae0e5461054ffa752077202fc2f7161100a602f95a7005202240e38be9295f13aca47542f81e64642014d4af00be569c014942f098253fc24a948eabfb02c401d54ffab4e2ebc2e694b72be950bea57805f2b4e00444b9942f2ac61304a7f91390c4d52be02f95a72b661304a5755fba56a16aaafccdd716bd57ae5808b0520562c1aab7c5db16b955b637982c10df554761b1836f154d39ce58b8bc11601017e02f80292a3a1ad4260956d2ade57d473980870c2a06ac0d38fdd2bd61f7c5428f5eabd7565cac1d5830b1539ce014805f2a3a1ad4260956d2ade57d423e8e731fc2189c04584f10de61be431a87df23be09ac7ee828d2bd61614ae855eba9ca51ac301858b0666175c2e380bd22ba3d7ca238f5901f636f4af58b1d160e271c7f14e738052017ca8e86b52ada55bca72884b1ce557deae6875b160e3f8c58e55cd96323f8c5814e738d6a18448d784c12bea180c008847d2bbe162c2f7934f0b8a171c13290250df6020c3a886350fbe02f407e95cd0fca34144d28d171ce517665b985d91ce549e60419278abeb368c24e8baf00ce01a42e981c7256a16ac7f086272be71be4045826aaadf11f4014951d0d6a1304a9b8b972ade2c7c5b78b8d16f22e1ca8d86370e26175c32e858b13522fe406c89bd2bd3275c578556f80be55b426084c92ade54dc5cb86192bd24d3c2e295652be31e3c81255e9898254dcae4cb971ebe48d47c055b1960e2bbc1b1831a9cb7005494a8d2912c6396c00d556d8052017ca8e86b52ada4a9c26084cb002211f4ae485d70bde16149a785a72be256c4af455f1a9ca51ac4258f5f288e3d64af589a50fca0d741b181371f624ad40ce82e30baa114c27882972106091410495ef95fe16dc57d55ed872a04daaf1c0870f3955b602f951d254e132426080112a6e578c2f7956cabd7345c65795871cc61c4c9588b18abd30784198838f1ebd561e58e8e6315dd55b6ab788350f1e55b437585d52bae562aab6c8350f1e55bc3f095872ada020405c80bb035e579e0db8f5eaa372dbc5c68b792a362e1aac6c309010155b684192570026)) (q (ReplayFast.packedGroup 6 0x1b0c00d8e5b29ce1c0c5d98fe69d3b276c5d18029031e0044409955708fa434492785d3029a380c30b899f136626c4361801b1cb6258c31c8dbd0bb6271487480e30b15396e04186a50f3246da701c6c321a2493c301899f1c061ac4b274e03a49e268433486a50d7e26244b08edf28c626e24edcba30052004470189db17fa17342e79665184e0ee472d964b1069396e36184f1010655ac37a866926b1276e7018ba30052276c1f883ef101601ac41b85132965276e0148e5b1c060f345d1818f08fa3a7489c86132cfa262400d899d13661af44ed953112c618dc389865d12da23ac364858b12c202fc0ec831e9d3b00a474e90bb249e5a049acc64f2c9d42ee00880291746151477586b1076a1f8274ec029174619a43528f03076a356a701cba3005200444098e0317fa4dd4041808504ce33e48d8956a9c07396c00880291746063c74e91392cfa262400d899d13661af485d85d31c061f7c1e186ed236d43561e086faa177258c4a1802f073e172c1e28d350d92489c7fe89609d3b396c008802917463a7485d924f0ba6593c3278e039c061bea85dc5cb078a1ac4185964e9d3b396c0088029174619a43528f031cf2172c1e2830b1d9202043134e5b8d862e8e74e90bb0052063c008847d174659cc9ac84c12b965874775924f0ba6071c4d4899d010602141dc90d50fca1be44d2879d1a2e20944058e5aac3b5a0428993672cfe59f4b2d55cba17659cc9ac84c1002200a474e8ba32b963bac409924f2cb5572e85d967326b213040148e9d17463c0cae5924f292a1bcc41288152cb5572e85d967326b2130400880291746172c40983c50616596a9acc6c726b200440148e9d174659cc0c783cd2b961f7c775924f1352267401e803b12c2258c1ad81d9183626e2775c7df0b963baaae5d6810a2658743bb95cb0de95876b4085cb0c0635f41e595cb84ce0f9403553598d8e3a74014801126b21f7c1e183c504ce05540a68ec92cd14d66b3984c117463a74014818f00224d643bb95caa6b3180c9ac85cb175e0f142c5830b2c3959ce3609672acff5a042e58f030c060ed41e5826704d201ac0c092772cfe54ba93bc9a9133a262400d89a121aa1d6c68243b586160ed40419276acdf180ca4a85cb078a0c2c98089a90036268486a966ea6b3493c0e386f326b226a44ce89a10ea25912b39c6b92ce535f61858307076a26a44d0902d1afa1bd2754cea900d55a062e983b90df559ce3348ba3031e00a424c94b72ce559fe0d580bcacfb18641858155005a54ba5d1ce9d217600a40c7801108fa2ff42e685cf26ea5994278815304ce2e8cb3e86c707c60f0c98089a9010643546c68e5aacfb2e8c74e802926ea099c85d80110d960f8c1e18cf9286a1eec14e4ba380522ff401f89a9007616bc5d1567b95a21d9456956798ac641dab3bc43f103559d65e78e7eacd301ac24a8b96ab3f17342e78513029a01aa74ed0bb0052063c00895570c06434492789a9133a26244cf90d52b3e3a744d050d5807600f41ae836306b226e285dc6ad2cd244e43278029031e4354b3286030d6a42eab32c0292cca4dd286ac6b52cd244e435380290c9e063c23e90d52ce7180c85dd0bb2ce30c2c3f050bb9352267400d89a112c242ecb2250d597fa26a44ce801b12c2258c4d9836d21aa1f9289cc011098244e2b37d0bb1a0959a635686a700520044a0181552cd2599ab36ce050eaa35c2b35c5490a9a1a82b33c47d2aae180cb3356698d1e567e30980832b3d599e4b1801b133e40ac4d0566587de204ab2ac43f1cd9382e3818e0b1f0d594e11982c8a85726a44ce803d0076020c4b180850102006c4cf942b237956bead78ad8a1ab1c4c86a89a4a8e72dc456c8af328962e0a742c083010a0204aa6498193022cc24b3c97b0dad063e014801106063a140c7851f0b0a4d3c1f589672645063e0c786b11d0a162c014801101c2594c181849507d601ac1e187e104ce19528e5c30307c251ea0c7ce852482162c06c89a9031e26c2742c02900223a1428f8da307d61a9c35e86b919d20554a394e8580520044742924f18de595426091cb0d861ac4b2795372a61598e2ed8b2eacc34df459551cb80520044742924f2395597e7f58bb31bb5597667a8b80acb726a401d8083010a0204b278c872ac959665368be2acaf2cb42d98b3ea4cb0c0c1f090f724c9595601496538cd249eaad3c085292b1bccab6879ca8e719cc18186c1092e0fac99183c319d205343ca957704ce26a44b0899f1312006ca4a89b89d0b0c0c2898baf07d619cc1e18ce9264605543ca82672a4d00a6014956f28e6569c74256518b622cfaa39c0290d6200a436194729fbf022c7ef55f38b9a174c0e38fe11fe2189caf98e42a8e755bc26d80290d9252b4a3980290d9255bc26d838d1472593e0418085010246bab16c959162d5876aef8fdcabeb083c1a94bf797ee3ebc4775547abfa48baa39c0292ade1ac4361849d00ce13045d78da309b617342e995f528e553265808409299139de5b98b9116fa2e2c59b8b670c6e39daa6ec38d175e11f46648301224258b40f881eb2a8e587419686031fc20f34379945328ae539c4dd89b510c2323c82d94dcac9b00145778aeb15822a9456e81fb0eb60d94b04c4091c5e2f02aa4cac11c622b72a40d5d128062fa4a0cc08929e939e6ab68f031cf1) (q (ReplayFast.packedGroup 6 0x308c01782430a3e004473b8bed0be63c1426084c9091a0ed42fe92c9091a21a4a4390569cef308c01782430a3e004473b806b029a06147ff83c506161754a9384f309e209a47649056a593153c2e48cf0a0af0204aa78ec09cef308c121851f2571371e56381fb15f1308e611802f1cee00446e34e779cee122c0144e77805e090c98092c90bda4d3c008905719e2122c73b5057a69e415c1338bdaa6031af461152c98d86308a8e3d32306060a2ca1f4c23848617b49a7802f0a3e004424c84c11846122c01491c7259233c28e3c5ed269e471c3ef916525930554b2d4c23984600440178db6a38f4d3c13394f70b9204ca611c2430bda00bc2eb801108fa308c24c84c1091600a482b8edb0b4e53f282bc5ed269e0ed43ef91651cef0554b2743b5a9ee099c2e484f122ca0ed41e34c23805e521c6114d7d84c651126a8c03f007616b2678c5d522ca0c2ca934c238916126412185ef0a3e004401486c726d6308c1e28155238d308ea1a830b1e0a02140409570831f099c0f6818e93b74d3c37d85c922ca0f1c1858d7d13a226c430289a0831f0b9c9b5829c805f063c12185c70b8a180c28f801108fa276c01786130c22185467884c10d7a1b2435885ab24a2420ca4a8c23183a180473b8065030606146a894ad06f63f4a611d05718462fb282bc60102fe06147ff82b51fe13aee56a8b77160e07eca2b4cf1805e184c12185c700224d3c245802922ca0c2c8f044db95aa2e245b68b1d15de2ae40ec836b0a5d04ce9b583c6805f063c121851f026600bc5f685ed106e20341f784db003211cc75d90571e9900be0998011031e276c121851f005e1804032817f030a5342017c18f0d62276c0998cf104864d3c0c780110b8e00bc24584da805f0e7c8b28303060e0c2c24586c9260226e4017894312c2006c4d989631ffa2622099c18f026630764228d988267276c0c782430c06147c0088cf11fbe307424e92510c021b2435880651fc2565c1368fff02653076121934f091630727f8c4570fce114260ec2430b8e004460e4cf18d7a063a60ec02922ca0c2c7ee49db8d86063e7f88cf10c26063c60e89db08fa12343019437259252cc5c752c98c0616f4a368b5b16c240ac5af527785824d6260ecd9f1839308e1f78c22983b276c7f8818f0486180c2eb847d183a2e5c309848d286e533c6b794392b821fe44da8c8f0b7a443c40d4c1d8486147c4ed8601030a05fc0c18ff1031e11bc00c85c70c06175c008847d19e2184c30a92772b82132c35686c7183a175c1cf8ce9078a16ac183810d28c204ec1ae92c917022de45b7876525994b268178d05134a5694a385277891a063a7f8c18f08e6090c2e2956d2b8e33c65cb89db8916063e12180110052063c28f860313b61274ad586b90d4e0c2ca5b927693b7171c9a79165061633c2121c9db003211c42398ff1048617327f8c8130ba6071c3f083b71225090e96489db08e211cc5d18243003200449bd94532c2a18647f8891300ca05cca68c6c9107e115c8f2882ea8a74dec964860313b611c42398ba3048611bc00c801108fa514c045808726ba189c24686c90d6216ac73b8d51020652b4180838129ba01940728a349aa35344ade8d512ced514e30194c326ba571c364813388fa1234a2981330d62084c94594aaab8f184430a8016a98715343cd537b93b611c42e9814d038e090c00894c30c2e20fc00b95310d924dec0f69624a987276c23885d3029a071c96484731746090cae394c30d924dec23987e1286a58962448f04ac3b2bfc2ed8af8ab97598c5af54c38c06005c2a686c908e63b7c099c47308de11f4a8881330d7a530a099c47d2cee27244e388611c4e32bcaa1848d299e3b6c09987f8ab8f122c4ed553186060f841c694fb87860ad4229537b8ce61244782d36b1e0a01aa964c6c30485380e18392c8980747b4601424393b611c412185cc85b70ba41be84508487276c238801905b6090c2e981c729f5374e57c8dd31555090e121937b13b5090e4ed84710ba60b6c0e38011091a54c400c8ff102e60194489847308de090c70186ca8487212c12155318022276c16d847108e62e8c24685d300323fc40b981c7122611f460ec60323361ab43638c1d06ea0e2cae34e039096115c8f2938b0d410b6e16d89db08e611c42e98e03102552ce5c08b6f170e1c04a9842db93b60b6c9bdc61322713c0eae5937a85b7276c23885d3038e0b6c781543f87d60f0a781c4731c060534781848b287e005c00894b32bff122403554b3a966098c78295cba86a0f0aa98cb8116de2e1c8068fe4a9670b8c42595fe9e0719cc249849100d63c0ca31c3e31e0b098cb1242db93b611c40e385d31e0a0b6a9acc2bd0d413c160a68f0509124daa8dbc20905913c160088f0506060f0c244806b04c6005c308913989162e5a782c6c71e0942ee2ed8e6e9fcf098cb29829c9e0b12340f68489091601ac9bd82631e0750fc00b4e9d83b22b5a701c3b70fc10b6e4ed84710ba6071c0a6801105b60c0c244806b07d60f0c13182890fa2005a16dc9db08e2174c0e3848d029a132424486c700d64dac0f68e03002e098c16d829c9c07153483047d18a7e15343e84ba3838e3c0cab6801693b700a44ed9557174600a476180291d3a276c1e68ba30022380a72dc83d1e09380e868924f08fa267c04289b31c06) (ReplayFast.packedGroup 6 0xf8c14a828f133a04cc0a98bbd042a4dec1648ec0a4bb0d8c68252038a4617328abc307278140c69a785ce9d1754bc5fe479da6b22f1a27ec61725c90ed61de84ed0ba908fe008823f09fa192c33e879d1d1640c47fa83b517da462c1f8806b09d6493cad343b58c960a5c97483b5231540c632586bb0f72289437a4e8ba972202a27ec6c11d1613f432689a102aa1ae411f89d52c653a2e27e8b8f047e004433e81cd0f3a2bd481881e317da3b7c4098e8b161940c627e823f002219f43ce86b9144a58cc1838e3917da0a5c20b83c289fb1ae411f84fd0fbe40c49a386c102aa38e45f6944522c940c636084fd0cd619343ef86b9047e38e45f683ef224640c44278d5502aa11048b25031887e40c48ab519b991e20728abc7df2592480a27ec23f002219f48cd9157047e004433e879d0d7217f45128e3917da0a5c4ce84fd1351455e11f80110cfa455c8cdc1e32335455e11f80110d72455a8cdcbed1c71455e33e879d144a10fc2fe81e9052e267427e899f1312258431f8ccd1dbe26e227eca2503d20a5c4ce8bbd09fa106c20c8016933b0c2c92e479d98de079c5f644fd83d20a5c1488a250786276c1838153296508fe00886b909fa192c8ab823f1fea268418581550f3a386ca4a84eb133a52f40d693b6a2af455c70d949509d6172c27989a90616466c4cec99d07d60f128cdd4bd035a3b028abcff50f3a26a211fc4fd1d5e13f432586b9047e386ca4a85c509e62674a5e81ad1a5254bc00d875b0d8250fa4cece1b292a13cc2e284eb2cfe59ba11fc23f0d721f9427e864b00223fd43ce899d06da1b044b0423f80221ae427e91571346323c325823f0f3b0c2c0aa954f17fa175497494bd09d613c40359439002908fe0088ff5010a020cad3898900361e74275875b0dea20741338a2508064dd4035823f030a05fc8cd4ff589e611ec379854b292913f635c839f09fa2e3c5c895ab15ea0c0cb25864d0cd626847fa89a50fca0d74a3680d906613fd65be8b850c7e54cc5c58caf12f630c47fa85d709b2493ab25c39f171e56ac57a80110cfa079476f9632ab572e145be8b8b0ea618fca998a19153e382c657897b18623e1c4c68ff50dae05c4280887b11a623748ad8bdd181e389c4d589930fca1e9c1b682a105a1382e4d287e506da1b0456d44fd8d7210fc705964b0c6a56ac30196771392271c4e58e2712f63aacb298a1114ae2de45c38b8d17024d1c0178e490e06028436a86d70f4a14a427e846709be070c81956538c0619ac21f965b1a0956ae181843f2ca656aa6b5cd6b1039594e33583032ca6596e1ae8d54aca710fc36087e51346323c40e84032a9e480ab25d27b1c15591624f8e27005d58969a7858eac2b2d7c2db8b40ab8312b423d4e0b8d82382aad5cb87171a2e049a3954f17fa100c2eb8f7d103956962e785cd029a139c035557796f655d65c18e57171155be2eb94d189b21732705c6b9087e53bca6886350fbe480c0aa954f079645941e2860304a209b41e69677057a2724681956f170e2e347058b80aadf3414817835d06a5480e9019346aa9f05545fe9165078a17549a781850a2a1802901c64d0fbe18d41218989007a25841ad8ccd240553f612883c2a9a31ae4a77801129a2054c4ed867ca9df10fc8189444a9a3522400886b929a207a2a6ed34f0b0d5346512843f0bfa01a4148829726f6511409983c302aa0c1c4d48bbd296708541648016a6f740c41e1830b060e085481782c91356303c5de8017265a34a49bd9204977b2ef40425489802219f2a29ccaf1f0d511620184172ab540c6201881d082e40c24edca2513b607a29fdc38b27f550fe3018015230259144b05439835250e2760c0151d8150e60c180bca86f3ffc3005431860e489a8e7c77b239d4b2e96581e8a76b13c43bc86f29fcf0c0c0aa8bfd01b23f9c2f581e7264544e69da9138a85b45949a7542b90fe2354169537b9d9e267a43ec1cf05e607d443e535989da0212980c4ed002d4b260aa83c4a57301a495c5251959a2d7c7678afea273090c2d74fe78baa14541f58f0399d20f2415f826c9d2741840354d7d84861f82678c99d137226244d4896106ce50b24edc297078d090e326803a805f2de46f98b8080530e3451a40118cd21ac40088669005e276c47688351e121e4434892fd048633c40149329227133c628f88690b4e17540a995749847005c0a985d493b7090c4ed85ed005e52224edc02f1846276c014848b254d276e121851f098219a401780111afa16149a785a7238e3a4c23885c922ca33c435a87df13b53a4e6be8669005e090c28f8c230982169c008934f0b0a471c2eb847d0baa05547818e930fbe11cc327942a9d273b7ca7b95c1299e35bc35a944d205e50c44d28e9328713c0e35686689afb308c96449db84ce276a611c6a70cd34c0460e8c230982547c6118669175e090c01793010be613046be9579172d35f66118669175e090c28f849d005e4c042ea8bed09924944260801107de53dc0a98d7d0d9617f42a7801705ae3f9a6becc230cd22ebc121851f093a00bc98085d502a62fb41f784c909820044363880d0f7235f47815301984619a4964c02f254d19a6334848d2add415e8be95769bdf2b2459f8b4115f607eca4f46698d7a19a46118dee8cd31af43344e7796522b345af94ef15fd19a635c86730cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x324493c8b1f24ca001a648d4ef01ea1134396864b0cfa0fc4648927983c64c5c5f694ae992353bc07a844d0e5a192c33e83f1192249961fb918383ce2fb48c54c918e5a192c51286fb09d6523c2f6950091ff0a5c396864b22fa13ac98b444d8d8223fc07a844d0ce20fc4a5248ff889a03d447f867186020dd41fb832d0ce227a60f38bed102523fe36083f101ea0174a80444d8d720fc422686c12b7d113636088ff0d720fc407a94ef089a32fc338874307fe3b744f4843f24f21f946488e5093d30d744f490149ca310fc5e095dc889b11341fb8812889b17c45f685ed22fa079c891867d0fbe1934a9f832d109e0d7422680b3053a09c404584f72c8e17526e4cb1d17822c1a47fc6b907e21b0421f902f24f2268c647965287e303d411f8cbf0e8219c40a683f1224623fc915844119ad23fe36080f5047e32fc1f885f3029a1ae4396843f0e821bfc47f8b79170218fc6e4830707920f1412884030dae4634705c97f139537265bc8b810c7e2b5c5c38b092ab653b42018971026625ec96948ff93aa40b447f4c6395a62c147188b7491ff10fc6e48d0481eb1b0447f80f524ca1ae45c78c632c4a54aa631cadb17222e2c5be8b852a66318c3a9830106ea382c6578f8718620f342eb8e51065d382e3a989711c16527a728c63f12f61b5426c95d09c1726444d29619043e1f9247fc6c111fd301e60389a498c72bd4a5d8caf1c1523fe93280f516462c3417b86b9171e2e445c58b7d14be286454f8adb06ce1f948c189a5080e101465788ff0eba21fc65b8b66921717942f1887291ff2df40fd836716460bdc3f289a3179e0d144d58c0f230610142038a19153e3d84345849f1ca250bc5a442cd8baa05e48b140f58d8223fc07a9265163e00146318af081eb1b0447f8b0916f21ae45c3875b24ca2c7c5e089c91c4e3d844e58eab138e32bc7158b8d152e295c5088ad703f6416496e86870d1603ac320849f0b562d1425280f501e64644428884d059a24dc65b92230f4e1eb4287855691ff1b044858c6311fd56f607d803aab572e5c5d28f5eaa8f0c0433e83310c9a551a631c3752b5523fe48592650d7253bc3608c6311fe1f9480a8ba52b7a57769928af8ab7b53bc5d287e506ce52d6a5a8ac693d3036c19a48ffab7a268c64788ff16f62e248598b0a91ff268c64789e92bee14e440c88ff160e1d6c58148ff8ea2268c5e78c8f134a23f465782f7231223fc37f91630e621fe40af8edd2bba1d6c3b18ad1165a0d9c2f18951213d577656a952116ed23fe17b89a3179e269447e8d030c963fd433e86f50de623fc0f3825123be13ac1e683af010601ac09e830501aa02f419780eb06ba31f24f4c9a3191e26ac6078eab134a32bc5e0881d10362b0c51789e914de2c1c581840b20b22524aee87fb0ff21e9429683d70a0e419aaeecb03160e29bc4f48a2f0c961bfc38c8ff50cfa079c98b89b909d60284035815f10ee42f442a955d8c821a12631cb19163a2b1457b955d0eb633343f287d91356268c6078c8f179e318aadec43f2b7a49e4aee87e5202a2e94b3989c7195e59f43fd87f92cfe2c145818af90c7e15c41d1567f85ee0d9c5688ad3158e15c46ba567da9b60d9c56a870315a559ce21f967726f62f04205840d160a28bc5378b071606536c57c966f0b7a183ab37c52d0a6a264c7138df2abbb10fc4d289ab134632bc4bd8eab191e59dc9bd8bc1160a28bc4f48a6f160e2c0ca6d863f1f0e14b4aee527996322b1458d949315ed242e93286b912161b04a5380070d8258e4a778b19158a2b7c3ad836d1a0a180c5628adf06da1f944d28caf24f2192cb375279ac723bb4816902f1356268c6078c8f179e318c002912724f1318e5198a7316322b1457b875b199a07ec9358951103619041a2868b0b4214d46314c079a3232bc4eb8c5b0dfe301ab37c7e10612257c9318ff50bae5092485d2650d721b04485566595ce55161b18afea9732b841b18af89217529ca5c8337000e58dcb1c8703087e27b45398b19158a2b7c31f836d0fca458468289a5135655146578c0f03323e1c618940d0a0e242ab12c64b1dc53b76070962491ff23fc4e483a7103a094476e566387a60bc41d351958c864652b2dc36d06e22a928bac1f922e9594e5e08ac324662b72b25cc07063957761ea83d70742140c83355ab86023b8c326866b2a8e4fcaaaecac506ce2bdaa77c66f0cd152e681789ab1346303c647923129722bb45758add1d9e2b02a5cd4b924662b42a5cd5dd0eca2f049198ac2a87f2b44575923316314f061e98db0a4cb08fc333867124ca1cbc8b1943f1dbe4f02a59d36b22ad51162f78b96a87f053418183eb2a4a3eb41e453c1847e49948b1814d02be1cbc35c86ff0d824f045088a57152e2de45c38b8f171a2b5c3ad94390bae1fe47378b63137a1824755905921cd4f060a686ff278250e69b585d30dd213cc099899d080633c29e0c5d70bde40bc4d28caf0ff2538a964c3631615499611f866725923b8c96486b9047e19c433786670d824f043a580670a2e148c927858724c94f061f08303051e4d644ce840308361064aae8bbd002d4dee21f881ca59308fc33786670d721b0476f92c8a6b30f8c14783c2a59317f4b1994ef087e4b243a585170a4617343018ebb2cee27247138d03205e2de45c08ad725d353b458452c980d2) (ReplayFast.packedGroup 6 0x175c2e394e11346323c40f84030c6e26ac60792cd134a345c6a48caf22fe1ff42de83cd078a2c541eb90668f8f268c647881f080618dc4d28d171c8256fc5a386110c2a4a543e38af3294e38dc9b582690dfe33e23e3c6150c224a54170840326f24dbcadc83750602556c8468453008e1f1c2674a0781ea065c3f289a3191e207c2018637134a345c7208d050ea2140cae1806700d21ca4275855f284214943ef86530bae17540f58a071366553c05994a72a2e56e2503c6370fca26944d58c0f259a34143b685b3195e281c3fe85bd079a2b9c4d880b30665570e0cb87e51a0a1db42d9850329c256fe4d18c8f103e100c31b89ab181e4b344d28d171a9232bc156917f140e16f4573936f162a419c52cc5e514b13a4e7d08e92a6df0fac1819183878a0f0c0a6936e832f367c0cb9550a1b7436c40e82a5055e088a0cbd4b50c06065c3f28b9706ce0dc430785bd2281065e8c1819706ce0dc4adf91418c062ca457c8aab0c0a4502adfc6030b7a2e64307caff1b522ac20cbc7a129c652bc4d28d1722fe26ac60794790c6e4b346638603032e2ca430286070c122c9443f886b11aa0b4c2e18043155608a46d48dc6832f26ac60794790c6e4b344d18bcf191e180c2de860f19de065c2d98aff1676281c57395a98b4e556e1ba8301096212b49d887972b8528b63298a2caa87169c2d484ad02123542a57ca770b7a2a0aa3cc1f90ede4a32a29c50f0cb94dbe133806a855b32bc68b871d055a4ac2966c037006a1a22503c637134a345c2d0917f1a9226ac6078caf03b233d43308be110e621dc2408923186a42a450388548c1f18dc4d18c8f1356303c536881903324a3434280350c1d49ce535836d1e91460e07a9660a0e72fb49ba460f8a6a183a67ac3db24e5140e07a8edb2306140c5b58cf520e62b4c3f2835d06ce0dc45828ab706022e94aad9192a0e7269468b8e41174a2adc2e18b5e9c8311f472086689d630a2c0f54c35801a07d425386888b43120c38e865c832f07ec34483470b42065ca3c4503a30603d42818ad116d230d48398eb11b3e2dea839c9a5138e1f9440f835d06ce0dc42018b03156a0c0484695bf2cad3ac65028a4b15160c3c68b8caf24b63fac70a8ddb03ae11f428581711d62272468187e50afa0dc45968ba515693ac642e89071036207c3b4906707b930d65b48cc5134a30d45bd95510bda52bc9b74cc58c061f941b3837116062ad46d4945c986b28145258a8b1a2e32bc4bd925b1fd638546ed82830a1605c402b88731266165c61e95a91211165e29986228a07460c07a876528a6140c4f08a670b2e206c4e48e271be618a46cf8ad88c53206c4e3897b195e272443092cd24b63fac6ed8c3d0a160a0c0b8853120e6188a2cbcd9f0c061d9456c8c9112e237cc24f85970b4e2b22281cedb2bba367c1b3835d1db618a42818a6f1d622a6a314c3710eca206c72489c9043a218492d8661157a11f45d294e28a070d9c3b28edb0c5225c44e38df3231a33144b28bf912f2140a314c3670c060dc468b8caf1a9218a45858abd1b52517a314cfeb22fe38546ed850b0c5215f40b8894c8a0714d42cb9543055630d42818467094e137c4958922aa8714d401b819900f2220c488892508261674253893d08ce0e9436e4cc58c060dc46f48df3043a165c92d8b47198a550a758c3011d624a2668b8caf251157766cf87e51346323c8c689ab181e37cc4d28d171a9232bc3b2941703f63414b1981990a6a25ec0fd81f9006a01e44418911124a104c2ce95dd127d167629a859d2c8f11a4253563394de2a6c18083752511577617f83a51c42119c61a545381ea2b3c3b291831db65984a29836706e22c0455983012b7f51ec5d2955ba6f2148433454538fca34144d58c0f28a651028c1cd9f230552be3df947f8022161a932d15b0db9460e07a918314b62a6c5bd8b7117062b64a7c8af306da1f9468294171356268c0fc81fb181e323ca578df2a30703d476d926523062dac5ba8aed28fe2b4aa7ec91f090951fe0ec836d0fca26ac6078cc713fe269465791a10e3a1c7c5048a8f0f422d7c7cb887b10ee237443782d30456170c02154539a0a49e434251839db6514c8c183370ade3b6c3b294fd0e1251fc4b889c71eee37cc40d859715924684571547f9a2e32bc4bd947f24b6352470a8ddb187a142c141817108c2245c48f892900ae01c43114f778eca3ddaa7ec765150e291c5678ae906da1f9468289ab1346303c6478df3281a52be8c68535033248cc6af5265a4ca33d2a3cc5bd1a6142663b69098a4cb3b6c932945395a22baca3c8b689d6325c44d289c71bd21f948c681f106ba3ac2932d1831db62e5c3b292651eef25c44e38f771be549e624f896ea4cb1d9468b8caf12f6001cb30925b1bb61c24a9183cd0dae0c1c20b94fca30740bc4d28d1723062b445758b692453076492d5183a05e26ac60789a5205a3b6c3b28d050c0632445678e31160132464bd8caf1c2a55bc61e4c0786da301c3f243a3938e0e8ca294671895a00fa226d3b106a90fc60349228847f2c643b28b1a81eb0fc407a94ef0ce2192c396823f0cfa113493c952a8ce31b041f880f5192219c46cf963299230fc464886c12a5532461f880f51b3e08fc65f814d13aa1b04b1948ff81b2163a226c8ff23050fc607a94ef07e21134325872d0cfa)) (q (ReplayFast.packedGroup 6 0x1c2431b8ecf12e2345c65789eb1fd6168470a84810bca277a02dc19700b6529407a805b26be00440c75439a2ca40c29afc19700b600440038b1f26be2e5c91389a924e70554185954f19860f2c30a82690029062e5db8559031618ca61ac30b2a9d016e0cb801100b62e9461a8f5ea49b1db42528684986b489c2c680d91351016e0cb8b8d01ea00445b78b7915ae2ccc5b19273163e49345cb85030c6e1eec2ed830f152e295c5088593244e26a405094391392271c4a28e27195e2a0402b885d10ee21cc4938893186a1db44a4805a986b18dc61a8855215212042df80cb0b0550e640f8fe308062c241ba8796a8430c041ba8352a49b065c5bc80f516de2b5c5c68b330c6e2d8c2819273163e1eec54b8a571422180cb1786050c0e182492683ab00ce13ac2ea92b50b5149363038a9714ae2844201881929c210244dd8b091c4e0c041ba928d03e20d4a1d5c63707561dbc926947887572edc44189250755140e8bf871f0a050eae46686cd17c2057c54083d70c0226ec4da85cf1c4e23ec09e8c3504be0eaa939c30307c24d7c5e283c324e6054c1348653276a005a9afcb631666508427887790b6255a437c8b4525724d7c66154218832106c760527382aa26a23ddc71d0b42140e5d9928e832f03d4281819721321eec56792730dfe1c9c3958fa116e24d3c84e8ae906da1f944d28caf13ae432458b5273802203d43dd81970a0649cc003818f162d4dd69a79374a4e71eec07a819700222e947e252278ca613ccae047bb8a06065c3dd85ed0e4e51fa3ddc503032e42643dd872b1f424d3c84e8007244e432458c5227a13a001c9a786ff0c6e432456f91a1158943260a683e522ae50e284ed34f1b2f03842c547bb81ea140c0cb80110f76365c003818f1631365e5ae8011174a30062e18ab48f7703d4281819700221eec5668c01000e063c5624c01974a170c55147bb81ea140c0cb90990f7600446cb800718021f94817836d2cb63d64662cc5915bd300600387a1213226944d589a31a32331c6479273103e100c600818f2a462b7ca53836d1356303ca3c8637259a269468b8d49198e32bc156917f213a3e5c08a887b198a21da0c7d099031e161a600cae7162a07641b6936b2306063c1768c010b1d365e0088ba51b2e1f94ad5835d202a28e41808fdb1d91365e31b89a51356345c6078d49259a434c4d18c8f103e100c9b78d53134a345c156917f1b2e594c84ed4212a2d365e201936f15062c547f1906715fe057c1ba8c4d00d628e41458bdb1361331646e886f213927860b7832091ff545c58a47bb8a06065c84c860313c203d42818197213223fc5688cc513462f3c64789ab198e26946578b5d0c12181c5bd8a0514962a2c00887bb1632001c5408ba5147a161c55a806b0bae0dc413987f90e3a427c83390db103a07341588c4d204e2c0a3ddc0110c06517484c94a926d61ee43dd87790ef634a46cb85a8a1331ca4275855f092a17ac29248ff8a06065c30188ff13c31cac9a790310f2a162a47fc01101ea140c0cb860311fe2b343028ac913c21f942e18aa3244e43224f0cad9159a18243038a67144e27844d289ab134632bc1568c0f191e29b45db8079110624444929099158a2a045f08a3d04e601aa84ccc8f0c6e0e7ca548751251a207434284130b3a0cf448a48ff802203d40cb860311fe272468187e506da0dc4913902f2cb636a47ac48ff802203d428181970c0623fc3f2835d06da0dc484c92d9244f0d745d28a392b56169c2568998a13300449b594a90ea21ee43dd881d0806114a47fc0110c6e03d428181970c0626944d589a31a2e32bc6078d49259a51e491388ff103225243428e31093e58cc8bf82ad21322a0c30285a714f5426629a819900f2220c488892508261674a7089151a620bfe17f919091ff18dc4d58c0f259a269468b8d49198e32bc40e88ff000e529c9398adf162a45fc7cb8609213123fe4d58c0f28f218dc96689a51a2e35244d18bcf0c062e9447f85d7269e09ccadd94f32caf2a0cb29c5c314c556eea2f858d2c66036433854f399de23f465782ad0ffa56ec558837129e556ee3048bb717c22a04a8bc5c3155153ce3018b1507ae2f845db860d03262cecaa195baa44f180c9b594a90ea22074718840323060c1c74b9226a9534dac3019517031e4dd417394f2831f063c9a748ff8b9e498c47f858f2bae52a2b19c6030b4e517aa8bc3eb0606161c9a782672a2e1be20cbd5511b3e065aaeec007162d570e00a932cab7f14ac34255178b920f22685c4eb0abe14923e3d17d1025065e07a9661296a52bc0cb85030f8e2cd4685835d06ce0db41b88af915c22aac1808b97140f42345038da8a84326944d18d17195e0ab4647917f1502354c833881e9a172ca44f88a370c6e1f9468289a513461d443b68d17195e0ab46478e4122fe207c20194e1161e545c03380690e5213ac2af94210a4a1f7c32985d7138a1ff40aa8d0aaa2f28dc4f88b291a0a1db43f289a5195e0ab468b917f1346323c40f94e1161e100c3a8936b26de2b8471b8f970dfe426467c8411172e170c1348af919da2aaaa70ca8120cd1f1e3e3835d06ce0db41b885bd172e2b9c57f8ab10c1e0c048468a078c224ec23e3c637032e140c3f28d05134a1d443b68d171c8216cc50387c700ce01a427d872909d6157ca1085250fbe) (q (ReplayFast.packedGroup 6 0x44f2985c5c3156d281e1808a068bb34c2c90b425381ea00bca72825316ce534c12980f5005e1b2cb1985d92aaa45746d481030c22185488693b68bb3094c07a802f16e62e2c5c88b7d0c6e2d9cb198af50e26286454f89a51a2e176467381db12a559fe5149374a193055418590c892a732bc3fd831312a558ce5b394e50b7a2cdc82dd4d32d2645721d5d335269d094e01780f529ca0eac5cf80f507562d6c01794e50d96416c57482530fca3f14a8380452d19094e5b88b6d16d21d6c5238a87140208644d289ab134632bc7558c8f131a3e5c40d91e3103a180c304840304a649ac7dd8b012c320df4b48968716d5094e03c901b04a5416e07a83ab16b600bca7285bd1f8a5a4c59543ab805e03d4a7283ab20b657dc4ac94690c5157de5ae85b7167d46a692080df174a59fc9a7505b96c216dc5a143ab805e03d4a7286cb2bee0eacb4e80f5005e1b2ca72884b2bee0eacb19905b15e646a43f28363161636a408186110c2a443494a51a981ea00bc36594e5109657dc1d5963320b62dec3ad89a3191e206a82dc39512b21c4c5ae8aeb20b61f941b18b032352040c3088615221a34a282dc9a51346416c6578c8f0c2218543fd881f1a520f3420195daac67180c6d4968316f62bcc58583630fca26ac6078d3f093e58cab41c95916ba2bac58186070c120d8c3f28cfb134a268c2ef85e1195e323c88c926b213d0eae5b08aef2d322ddc5c4804507565a0c3f28363160e5a366d481031c4606849d3568396ee18dc5c48a53141a2a4c4d289a31a2e32bc1568c8f1c8244647cb9677103e354c833922708065a3458e43ab94a6283454986030c0e18246d48b0706c61f944d289ab134632bc1568c0f191e44641d555f7ad0657dcb4a96932d395a56afb96952aa15a4e5d2969309164802afbcb612d322ddc31b95f713922184b5055f7903616f459891cb2d260c04afb56a19c8216f45d28b30ad075a0cb4d969dad3a5a7e6008b5cad3b2564869569b96c25a662e18ab8ad07180ca3296932d055a5e4ac8b60ad2b2564a715693974a49049fc947aad231e5cb27505b96f62ddc4d289a3195e323c3fc89d720b6207c2eb8b1924c6100cb46568f83de0912b46d2732c9d5a1ea4392269ba30d8c6e85683ad065542b42c5bd16555a0e84c94e312b259ce2de8b6082f705ec0be832ea8cb3db490050999662256459a4629968625645a3402f9b3e1b1c017418f814e0332017c02f171e063c5918b67000e5a1ca37418f81ea00bc56d818f16e62df431b8b8f2d065a1457a946506da468484c87e50dfe4dac4d58011181e18a48ae86110c2a59ca0c7cd9f031d5a2e423881508b606e46a2418f8d8e00bc5b39683031e2c8c5c780072d0f5a1cb44d24129a55a1e0178007269e2d9c5c785c3157e2e9406f838b2cff4cd433453f7a1524fdc426418f805e03d45b98b7d0c6e5a1c0c7967f2d15063eb43802f01ea2dcc5be86372d122cdc9a7818f2d171b1ca32418f87c61cac133818f133a2682b44c02f28f95a1e0178b8f2d065a168e594d4ad0700bca3756818bda214ab3fcbfd24c62682b39d3b7134209a44ce540185de18dc0ec835f1d9e15ec4b842bf857e0f12941c2f112293b2e13183c29b6717b46d99283101635147658177280156ee4bc8964ab471cfc1fc8814a25f005c897457b9a2e34642bd893eaad30e240f08244aa9f568c2c354f39c3259c2a70c37d29531e5cb1153e996220bc45714d31950634c2314c4f30c5205342f785d2a74f4434a89535f860e105c9add36b23054bde0e9960ca5c3379ca70402f8d8e00ba896cfb917664462864c0d327d140262ef871d0ff1016e395805a9eef099c4ce89a89c0f0fa40f083030659379e38f83d50ff5277e04284f6937f1fe44eb9630926f446443947bb8ca64e9a314c65309e611ec70390088ab3194c2798a2887573e5cb2c41978616553c9708014831f194c27993b5239e308a0c5c30325ee01aa02dc3e905ca099c0f0829c805f367c0cb80f516de2de45c6805b005e180c0c7962f290e277a02dc19703162c7c5c680f500b61f043df86ff15ae2dbc5bc8a9714221e843958fa10e52057c1d58b63000e18a40d88559213a2cca2acc637251e176c3dd8503136a26fc5f08c8f12b624dc3198d530ab118a658f83f51bce116c22b8b0906ba100c9ad8fe28757057c58f8ad70756427400343ab8c062c7c5c68637152e295c5088b3316c6181430386090f76140c83383aa8317065c5c680f516de18a40cb805b0f421cac7d0872903164d3c84e90c8831703d45bc8b6f15ae2e347bb815f0dfe18dc54b8a5714222ccc5b1928f0bb61eec28189bb136a26fc5f08e27191e256c49b94791aa6062a7bbc14d02be1bfc31b8a9714ae2844301903116662d8c3038609251e1eec28189bb17c2389ca3c8bb680b7367c02d4a039a3216062c0831c80b7065c07a8b6f171a016c31449df970258bc2c385d71c2a32bc7bb4629805e180c5c08b790eca32447bb944e805f2de45c08765152e2844314881b1c5200ba0c7cb3301ea2dbc5c68b810e122b5c5bc89df163e063c5788f531c6d063e3018a1114ae2a5c5bc8b81031e2c243b28375060232444b889c71bd244b48c649df8c06284452b8a9716f22b5c5c08b33031e1d9431b839f19222e045bc8a9714ae25c44e3802f281a463429a8a02831f) (ReplayFast.packedGroup 6 0x3d4129807b16de2d6c65a80110b7a161c5954cb58bda5a1206ac25301ea00bc76986ca80f7094c01780d500f635245bc8b87157635745c087012d22394465a5037a06e129a9d3c623235b24c446e51878b0e2cca6aecd4916f200bc5c3807b157603541298b631aba1bfc5e585f30b7e32d6599875b0b0e162c26591a5235a32d42e74a218c6e28826aec253002235748a0c5ed0b1e38e4a4784eb2ba128866288a210cb9357603d95c51a93352403d969e9a93094c06a807b228235247a3858b0b0e4694a014d4984a6035403d918722821bfc5e5815f17b24e9c6a487e51f0654747a3858709161304aea4d498eb626944d58d5d1a2e3aac6078d4918a24ac47db87a50fee34fc0ed855300ae117c48f8927090a16c425353a7805e01ecb4d4d5d8eb626944d58d171d56303c6a48c5125623edc3d28d3f03b614142958d5ca30f01ec00891870b0e3d1a8c3c07b04a645062f68f479e8e17042de8ab0a0eb170c2e08b289227173c2d480b712253d8e95485610a821bca5ecd18715cd274e56f836f1551183e133899c80f7094c07a802f0d9601141ca860f16f22e1c3ad89d317021c045ec86032c5e3d8c6d491ad161246345e08403163e0f9c7bb85cd09b24aa489e897d10c2389c03d4f7797da2014171845297b31c04b3b8e492cda27240f882cb17b13d8e7b18011005e183c5c389d317021c045bc875b01ea1b2c02291ad19d6180c2e684d9255244f4267964512f93d8e017860f170e274c5c0870116f203d43658253072a01142f88bed193a0b8c7b1944f2cee39244e481f117b321845ec82449ec70044380875b008a46b47b18ceb039a180c14e82451b52397615e821693a7094c30780d515e22de431b89d31cba2f2c0dc80f5005e1b2c1ca8045027603745cb4e5d805e094c0088b45289e2de45c3875b1cba161c59985631c722c7c6f1d04320e9274e07a802f0d96094c1ca804513a603d4017860f16f21b2c1298395008a03540089141244e2e1c3ad8395008a17b42f88bed193a3ddc4d48b1f01fa04dc09c8c05036e330c00a8561221a133c584849f178232c67148d3e8c1f03d401786cb04a603543078aeb274e57dc5ba843f16ba2ddc1ca8cb11bc61f942de8363165a2c0c2c58587143652026f1c9a5134625ec647913d1c0a13646f153a7abee0e5402293a713a71ccc5e585f3037204ec09c80dd02ea274a9d3cb5d072a0114658914190260f9c64e83fb09d6174cae892b5026d32c62f694668c1f03d401786cb04a60354b3393a72b22183c31b8395008a57ec6588b968c1f18dc1ca8045022a183caf985bd228232c62c384951c821d244b282e3053231546588244ab2300bc07a86cb04a60354b3393a72b220044afd8587172d57ee72e8252ab23004402281150c1e57cc2c39590abe717b4ac8c5bd22831d6c37b8b2f161e1c048d68ceb17824502307c75b16be2b9c3809591235a1f9467583630c06183a9d3c0f5005e094c9d383e7193a0fe41fd80590be213ac0088525098657ccafd85d2a74f03d401786cb04a60e5402293a72d1a1ccc5e581b9027604e406e8175172e274e66185610ba6173c5d789d2ad1b4e9c4098252a74f094c2f685f117da17cc39a8011172e599c07a802f0d96011406a92272d3a1f949d3968d29714e9e1ca8045022a16f44d88ae701fa0d8c09c93250c1e06dc9d3569d934a26ac68b8c0f1a7e01ec24f92a90ac214fc2ea95792ce705540425667805e03d436582532d3a59cc59885ed246a162c2c3848b2cce5202b4ec3952d3a0f9c64e80590be213ac40595d108963ec2b4ecb61072a0114b4e8813179606e409d80dd04815a762f68240ad33389c6f456878be2202a8d6c9c9139621847138eab23590a4e14b8293048956463ad89a51356345c7558c0f235b1e942a8807b8c6e1d6c720807a9ec718dc3ad8c5112ca345c62a89910d0a3d8c3d24fad9796204a1c7cb61048316f4598418b962a16f458740d584a603d401786cb04822de45c386370eb60e3c1fb83892b22204c06a8b811e463eb46aa961f065a2c7c58483492d0e2f0206ac389235a0fdc40986ff0712073432f8965191e0fdc409873517961ccc06a818b28362c7c5e08b08ad2317b45998e518b7e2d8a1c7c24116f200bc5c3875b04a603d4365838f008a0fdc769968310262e047918fad21ee587c1968335163e0d2406f8e512d0f13644e3897b22793eb637f8b790c6e07340f0865f00d6259428b8c8f1bc659da120c25301ea00bc36583f71f5a58ccac888131e463e0c1c482411aaa0cb419a830506920394a93858684830904b43563387ee0e24022968310263c8cb4a963321ee0cb419a83050692037cb48884eac670784b19806aad2b3c8c022838924825a1c87b832d06924804b48d2a9175e11d4267568783c201ac28e85210a2e133c2e985cd095a390c8f0568387120fdc2f88bed03c20b8cab48cdb042e0b0c15e8453100a0a727d6c25307ee03d401786cb1da656444098bcb0e6a42745cb8ed31f5946b61fb80d506693eb6ac8838901aa363ca0d920128ca12b430a91ac81ab0fdc409873317961cd40c580d52ba213cc427418b829a3eb40c5559187120fdc2f68bed0be60784ac84ed387120fdc022968310262f2c06d8ed2ad0717641fb85f117da20140f082e32ad2589c66d8216ac671484ad554d1a9a2)))) (q (q (ReplayFast.packedGroup 6 0x56ac81753d781164f5c41a557f8ff21bfc33e81e7248755fc9219586ab9713c451453d78806110c21e93110ff21bfcb3e94db2b96079cabf8eed27ae2c62988d1632621581e2118834ab97435c138829ca9a35344418556795e62e9455e54d389e22972135c02f04d620c441694d1058e534c2139566a9a71e342a385d50b9a390c21d54d1858e130c2d48c392656420a146c19f035204e2135c28d04d6538a8d6d1ad05a109ae07a95cb0e8a004476d828d04d61b2ca6995510ea2533c955960712fa26ec3fc85d7130250f4a6891ecac0f389c3428e0d1e8d572e135828d005e572c3c78f47172e57ee9f785a8a35700548d58962abe70e24a9655cb81ea09aca69559196ee2da42cd87130ff119a6a4d8669160d2fce2758bf2a9a71b2c0178835084a109ca6990b9a10616a2146c0f5051a1d14008826b005e5644a3f88350f32021c7498b652172566e2f585ef1bf5564607a828d04d61b2c01795910ea21e6404395630e8a0044a678edb0bae17bc2f587f90ac226ec7138dfb2bee3e0c70686849bf716a4a9b92b5095a37eaac8c02f2b22109c41a5591851a09ac01795630bde17ac8a0952f884a20d2a8fc3632bdd521e1be958d06a551fe212842725290a3601780f50d9609aca4394d3051946e61718450851b521c41a878f2ace0a348dc86e128fd0a3641a878f2ace4d3c2f582e30ac23e0c1ca8045036e04ec228858505360a342678bdb097d53662db8b10a9a7109c21192ef8882111497754878b52521c913944f1ed21e3c84181071aa1513e21284c3210538360228e0c84d709ac7bd8b9684d703d4135874500220224365802f289e534c41a85470b9a17542f79606a9a702242118441088a3dec977d2ef1f05513e04580891c32513c41a85470b9a17542f78156a89f38649a0843b0baa4c0432a426b81ea00bc278944f04d6480ca69874e84d703d4a2784f1005e1e3404586f904d6534e95c8bc8a89f13c4017878d011602243658bc90baa4d3ca7a82e3106a108c2208217289e0a6412284cb0b19513e008858c81eb1ae407a4db3907236ca419c785084a20caa22c431285b30d404053b58c964ed29c1c5150ba9374e5968dc71ba54d36180934ca683173c2c781a529e94c4632594bd261f1bd48ef867ca4372fb439f921aa4970c2c8fe49f789e259fa3e0c427084a1f0207ac0f5005e21044fb80f5005e109c2128ec1108213f28d4c2f707a6492a84ecfa1276936de7b48b9693ef36dc77089438f0a20ba3e0c4fd1d8119a617b893e81eb03d401788411db903d601788410f82511c01788410f821b1c4fb80f5134a1f94334902d1b220c1c27e8619261d03d601789f70d8e4c444208db30f8203d476d8d171c8251ac6578d17005e10741cf88410e12496c7f58e151bb647bc2eb850b02e20f3414191a90c2e186484e952f002e4cb44a181d9237546a66488751106527de363802f10821f049a089a50fca3e0c1ae91a9108240bc6c889f709fa18643c29566a68300bc4208db30f8251ac017884101ea3b6c68b8e41195e4c443e08e151bb64d042eb83cd0c2e1864ab3909d805e210421282e1213a114c22b900f025a163a9a0ccaf1c2a175c648875104a63a4a988c0f5005e21043e09614a61f10b49c193408cd33e0cad5924101be19a4290934f05324c8a923c01712c547f62e3942ca3db572c5c15141ab16005c6fd4effa60213da76ecb972a6e184c95985a88f83184c6db959b0987184c77f40f5805e1ddc07a87bf0f823e84923802f04a6130c76e8617288a559c2128b97213b47b42c55061872a116276ec4c3172e17bc2e781472ac53a4e74985ce9da71754a7a858c9d2753d42c74d0b81661632678c5b7273d2e8e32984f3174503d636380f5005e342c3bb884104a63a4c3dd89f709fa20bc201842519e13a4e3bb884104a641842ae89f7105e100c212801719e1342e923802e99e3005467840f581ea342c7d08e518bde365a6aec0651db9342e008802f0eee210426195aa8bb3427403540f5805e1ddc07a87bf172e130e309882c84a7109c30c883281eb00bc00880f51a164de41298f4700ca0e2c06d81b91ca1094e00880f51a1600bc42087771d26130ca8f40f5805e17643bb92b910823574129818502fe328c07a86f50de6171498788329ca321046518fd284a74ae412986009abb107441985c71789176641c85d89a9310c45cfc017002a2712129c4eb262103d63ef81eb2a4901ee6a880fd0b5100be017807b01ea2e3c1298b67173e421c59b85ed1a922bd46ae858b0b0e11f4290948129b21d24183841726b1357603d825316ce421c59b85ed28fd3526129807b01ea00bc3658b67173e2e3cb1994d2973f01ec5b38b8f04a62e7c5e585f30b7a2cdc00594d2996b303c755875f251a0a8c3d34b9f84a600448a0807b28dd183e133860f17b6268206ad5d10b1d01ee07a807b16de3f1407a807b16d22dbc01786cb04a603545b58b9f16b62db465a8d491392389c6818df30fca127c5d595069a932ba45238a8719d646348f186030c1236a4580950705de103c3f291fd10be26ac4938c0f0b3a37ca65ac04507ee5a0cb4a881281ab01ec07a8b6f1f8a01ec07a802f0d96094c5b78b6916da1d6c02280d5196a2f2c0dc8d491392340c3f294471c3e541a6a4cbcb03721cd440d86032882388c8398e72996b) (ReplayFast.packedGroup 6 0x57f2720cc9112e132866d48ca09bf726ec3fd4d99ab6e2c3a6b7cb490eca2d0260fd2f315e9270ea388b72904717b478f42ff8e825a1a135cc1f1d81038e7c1825281730d7c578409985fe1b0407a80b9170e038c5c08823171a1c0c17f94ef16f200bc56b89c31f06026413585a9016e4d1c62684d91fe625f44bf8e27137a4f6477192e8989b173499385d481332b5c5c38b8116f22c7c5a28b971d2617ac9a78d6f174a079c6268abb161203c41b281fb29da0bdc04c4d6f970e2e045c687030ea62c7c31f93d915e226ec17883d31f56389c79e86870436087c18c49c381722b5c07a80e310460bfca77802f13863deca2749c397022de458f8b87168a270cb038b0903f653b417b897112ee32bc77893d9174a2aec5f5c0f106ca0d124e1cb87171a1c0c31f8b33171a2d8cb038e4090474e9c17f40e385fe00bc41180e28bb3389c34540e3817200bc07192631792173c2ec878f13863b022ecc02f01c62f2417f94ef289e58cc5cb40e381720bfca77802f17d617640718b1f171a1e343c78ec1084e2b5c6b78b9681c71e3c3c694ef01c535be2eb934f21ae073414b829103ce2bc4297835d06d611440db8aba97d70bfc32594ef01ea4d045f5864b26822e5a2ecc6c105ff02e45bc80f5005e1b2c17f8d6f01722dbc07a8b8705fe2e043808b1f0bb21d445bc86370d960864017883b12ba433ca688b0916662d1417b8563122a1f7489b893d226a25944c7897d094a32d42418c510f4e3fcc13e8d9885ff00bc996802f017217643c6878f1d820bfc93185cf138705444d442ff81722dbc07a8b87171a1c4c58f85d9005e1e343c78ec103121d445bc86370d962a5c50885d70ff2546c4dd89bd08fa389c8c38af113862ccc0718b451a2632d434282fd05fd270e5bc80f5170e1c4c2eb87f91376218467381cd1c4e062431b85eb1bf6336c4e18b0905da3d84779518781ea2e1c38987f916f226ec4308ce71c4e062431b82f103a637ec779c7130ff226ec71389bd16f218dc54b8a11168a4b0465a86850ad646426fdcef3005d176605c80f50d9600bc2ec8dfb1dbb20ec8678edc9bf72de46b7cb8d16de2e1c5c087010ea62c7c10c8c9113221e9c1658d6f0bae173c2e684d9187a25f44bf8861137a339c9ec8f87039a0e241e6833529ea109c0cd84509adf2e1c5c0875316de1c043d387a5171a35bc6188505137626f4430897f19ce3fcc621827d1bf51766017932d0bb1390658482f71d652fce21284271d81176605c8b6f01ea2e1c5c68713163e2de431b86cb005e2fcc5e485cf0b9a13acb038b0905ee513c5a28e4115e217645998eb316c517669bc83892ac61764213819b23713ace2ed92c29c8302e45b780f5170e2e343898b1f16f218dc4eb89bb10c2344c720918697e702e45b780f5170e2e343898b1f0d962de401785d70ff2546c4dd886119ce0734a4e83891d662fcc52e937909e6590c1964eb38fbe20b475988349a27344c5a2549d971a2dbc5bc80f5170e1c4c2eb87f9137621846738af103a6076c17889b511f626f475586370d96086452b8a11005e2d8c65a87dd08c65a345f994d3289e2d14a4e856b10aa003c46c891f05a212142aa87aead1b1b3452b8a110ca620d44d484030142598c42a88cf04ed5a165f688052d07079c33e55b38a8e13daacdc58f1aba32fc669ccd31025244e0f2940e817302e448993a7904600ba6fdc52904b236669d382d0922703d4acd89131f0637ec2e785cd0a8e3664ab18b969bf7566c48980b9005e17b42f885f3172e09ac6fd4d998b524ad403385a7095a13da489c0f52b3602e40178d992b66161c5cb85cf0b52130c95a89131e46204a6ccc0b9005e17b46cc88051db9366605c802f10763662b3fc4331069130e2618f68acfb022400c84ed02ae1752b05c17700d5566e05c932d005d561e0839082aaff450c57f5453a44e35429ebc5bf154d4cb641d904ca657142ca29532983c2587a988c54b0a8e11ec0424f838112021c3cc4ef38d0a127ca9b426b8a964caa05cc26b01722e5a243c641090d02e605c93290b5202dc7b6803a816f02dc77985d51da714542e7426ba62203d405c93290f320b14043929727ae09aca77802f1d2617ac2b0959b1da613dc326847528d655fc4dd8d032b0e1f947c1835d0b1a133c0918358a6534c44135802f0112152c2a39329172e3b4ea778ed285270a4c22840b9817209ac988802f0f1e1e34a7780e3172d4c5695c85ce81c7489c2d492e3210502e61359311005e1e3c3c6864b29de02e4a35802f04d653bc98886c10f1a1e3c07193150c961f8404080b50b194c56166873121ae301e1458bda81c7192c7499315002a4d3c99690d7180e079c8c040b9a44e16a43f0858d147a480484181010172038aa4bd60b15c50b362799263059a1eea988c26b01ea00bcb0393112cfa1b04a4b567d84d653bcb19931129c558ce3259632a7af1b041355311a62259f49eb8b96acfb00bc9889645172d599e3ef866b06595916258953697d74f5c25892ab17d54c3e325930ea7af513c0175311a7ae09ac01794ef262220d27f9c63f1fe555fe2eb957f269d58ce5d093418bde4d3c8b190d705161bd2988d341084e10942f785eb26224502a27cf69289e16a29ebc02f105a00bc13594ef01123a4c9a785ef0bae03d4b038f7b0d824f5c4dd8d032b0f)) (q (ReplayFast.packedGroup 6 0x271c7138caf18621fe45a086ff0e32192c8aa867910ee2b240f38e3112921eec32089d10142215203fc09900fe56461c687eea8e30e34763538d83ca587a42cc56b10b139860f2933d0cf612349c64c698a3e19da03fc0991cc201fa54ecb2d166e2b8457c8b311b322aac3ad8c691bd5043e3b28d752ac101fe4ec960100fe19a40878b3f1f122d0c57d8ae316921d6c9e0410fab2201fc3349169021e158c2d889fd15062bfc5b08ae70eb6102440e89c711fa32bc4e483d31b6217942f19470821f2ca45708af916620f4c6bd875b021e271c2eb8a9cab2332845964669813250ea03fc0990cd201fc43a9563800e2aa458785bf16291fae4248cb88cd3212441888330fd613f42138399002e19a2a38c98d13ae21cc44e88cb28e1526eab691df0df551fe76383871e9951c671582f71e4a1f741d39179023a080496e543b907e1fa29d9c8e11c694d865b28b5b16ba5a5c5b3532d871a0e5ca565049a09245a284cd09916552a7654e85ce81cb02cc0ba80e4a52f02643f7504d96b62ca45b38ae7159a2d7ca008afe9e3f148c28d87d497ef02643f4410f966a2c3c59b8db115f1026608780990bda162c2e7858702ea00445e594808133026435e80990d922fda6d3ce43264d2fde78f8bf7021e026441b8831179a369c881904d252e151c2a085cd0fda0e6402384cf2cfa368a993c0192b6617528fac5f117da45f414c880c97ef026435e8bf6a1ff04249174dc9a2460bfc8be4bf797ee026408785a9189a169c23a8543183a211482691f497ef02643648bf7021e02643618dc92bba4c2487f4dc99b922dda95fcbed0be617c41c28c1d193a0b8c7bb845b084206ea948c829000e4ba458850ffa5222c8c57a8adb21fe2e141788feca5234b64003963716222b1458a9101a8a23a826e4cbf7021e02643618b1d16da2bbc56a949b0c6e0bc448a89651c6e1bfc60e4bf78132043c53ccc1d108a0e3488183f710ce2fb46b18299266a2fdc1964323887e3722087c0990d7a0c8c04c810f16f63c7c5bb8b192202026471e83229473001457543239472043c5be8b1901322d741918aeb0d920012191c0990d92043c5bd8b691e3e2ddc3898b7d14f20c8c5ba843f0e8a00445d285870b1a011c2eb80d919223f444e385511b86133c3388b3ea2031b245b48aeb15a23d54961835f16052fde05a80e494f3043c5968bf728e229e2650c5b116b92fde0878b1917ee4a4404c4bf79e3e043c5be8b1916ee02645fb8b75087e2dec3818b2d16ba4a3c4dd89b50d7a21846478b6924b62f046e186c9039a2c0c6508b3e97ef026435e810f16322df45fb8b0308123c7c5bd80992b2226d4647932d297d2fde0878bf718a729e45964bf7ac4a51fa53cd65116b9043e04c86bd021d20061af836b154d19a6ac9939e821f026408785a90b4e50ec880410f813219a40878f1f0d9252b44008b2117122dc456c8af32b5e18dc17892c316160d7c53c8faf170625c4a7648019e3e043c04c86c9295a200441f93271b4e43a4418882d0e8a4a5c02380112765200678f810f01321b2433494ad17ee1c4cad492bf2bc63bb431b8099107e43a44e78831105a0d7420193610ea2175c62983d31daa20045618aa3137638ac6f54c539dda2b0456e95491822314a5fbc637163a2d0c56a8aef03b20bc441f92c321d2273c4188b0715720d742018bf6a89f31341ac5361a5f2558a54ec13d26c119a604c9101289e043cad48eed22023c7c04c86c90cd22e245b88b3515b22d1c579856314f23fb45c1466981321b24776866916da2cac5678b01167a158c8f3932716d519a604c86c9257e3bb43348713153a20fc41687510e2618dc36495b72bc72b8c56491a915f556de2b1893f12e21a1c7599490953b2c3c5708ac723522be2334c637163a2a7433455a9a2024b0c04c554786be3d529a0d639171544069a09100aa370b0c10b54d397121d6c5c854d196da1d6c5b951cd8112578a8c3c5230e9d45ce59b9173169144060878f1f295928e635e8098821f026435e80990d92043a21dc081010a020c8a0410f813238f40874327807e02148e6410fa30e026478f83230e8a00442c680d90b0e17ac5d280471aba533c76d810f26f2593cb3e8561099e127c25684750baa308421d8ff105960c9c33391010d09199e21f875317090c9ea2c8eba86473c7c1918011092a122c3a7829b0532393cb2743239e3e2e942c680d90b0e4d3cb2786531fb653c42798ff506460c9c2ea829518421142087d18701320dec180810f29de1afc33383f129b9199e33586672a8d043e04c91871e3e0c041bd94d10e8a00446a78ba5147248bc89095a9021d448618080870842084c89054d18d923bcaa62c1791dc937265bf8ad5160e53146e4549d98be33240f884032ab22f728c3c0990d7a461a650c37b194151fe04c932d8d924cb2a38c099289f16a42d3943b907e4aca9d3d5fd1469461e04c86c9230d4d063648098a30f461c996c0990b4e12b4a3285a92bfa00a27e8cfd10ff144de89b8b22a30f461c4ec4a79907e20c4416878d28fd276653c8b648cd32b54583866913b14c9e41f8831105a1094213878d248f005492352e98b622c528c3d187013238f48b452c3907e36428c3cf1f209144deb168b1ca093412479ec62921322564a1d4f1f8d860262779c37b060259243f0922f0ca6) (q (ReplayFast.packedGroup 6 0x2cc45638b3715f2371c3ad835f05de37c471789c90822103c7158e271cfe2524a17868a982f32848b4852b2b4e4dac60b91830616594432585b116c226c43ad84f31fc21bfc8b1814d0ba617542eb86031cdd305e8b4852b0832106c20196b10ac63a042d894bf15ce27f45218a8315fe2b3489789c905de0d7c2938c169c5f38bca5f56b1872e3b1ab28cd9d2ca13f862798e971fc21bca740c64b060e0e047ed8cfd007633526f1cb3f03f62d0ca5f875b139238ac7138e81068113f627e930f1bc55abe5fe95a5133d5ab617d8854904310fc410559781a203e405e4b9fa25e16c45cf4ff5a6c216c473ace75165939e62798e791fea55b4acb92a6ad571ce479c56a980ce01943a556a780ca079c62343eb87d601ac0a68f02ad4b493c4d056a387265a82ad3c64b0e5e13acab694951cf2565c27085d502aa569ab50c30307d648ac19781e701b601aab4fc67d002219e272dce5b107a13f4987939ead3b00b40c6921b273d5a5e2e483c6ad2b4594136555d860e0d4a251c4a32ab921ae4358873008607541154465894611943425601a8fe2bfaa4bc6b70c8d511631a8edea61f18642188830a2470bbc57f42ffa2460bfc9b34d499cb620f427e8d49173e186441852ad9c3233f284ccf2d1e9900b684c830b02aa00b290dc0870c32484ca2252198d921282909c4f3184542663c782690106194c824c4f30df9411e30b818d09e21e345e385d52572461c1df86f89a9310bc6a4503ba572461a421c843243648627f4c62916793cf67f48b0a9ceb426459b452b8a562e5a4a1c2f720751f0642087c109fa3b845f989428f8321043e0883098a74aa482646478c96191a295cc530a5639d495689d90a5639d4a4b8f3d1c7a4ab4a3890489e7b14ac73a94971e7a212431b838d21ca411a79ece3d0c6e0e3431a807f29322cac39293b50d6e19dc3138497035a4de49094f1196c239dc94c912e9ceb314ca4b960114f238f473a8f3d13b20c0403f8fe114f23f7c1c68603261e5a545a48b3b16863e24314875b167a206c4e38caf251e1ff461886ff079a2d04196864b1e215a56a38930f14f216c49b0530f94f22cdca3890989e7b29e479e89d8a2ab594459a4f3d9c7a01fc73a8fe114f23f7c3018f3d16922d0c7c48afb0c521d6c7378b3d0dfe1c0c5a0930f0022455279ece3d1cea29e4a38936122d23cf484c8b010ac60bdc81c8d7aac4b389c6f7559b87223de2a4bcae325d22b829e9d6251de54ba62d88ae68a5714ac5cb4a9d87064f4a295d59b0a56314c54e96009e23477c37a4a9d9e22185c30c8a9ca55b36749848edaa06f2d0494c939e953b20fc31b8a9d084a20bc3c7907f1db5378e2d8912e953b005400b907f12c514ae629959b0c060c3cb489697153a2c445a489f514762c945a1875b1036378c4e489c71396159c2b288611c4e32bc7559497168e367460e8b3d0dfe34e469f87a51cd614ac81b4a9d953a4ba4b4b8f119e9a0c3c7888006953b5a5cb488603061e2c3c5988b29166e1d6c40d89c7195e4ab4b4a88290c4e3c4454e52ad966e2cc43ad881b1392389c430830f1b3a4c2460e8b2b165e1bfc414865f1a7259b4364839725595a5684c8b3507a6275ca9486ff0c96386a54ecb370c062cc43ad8b0f1036271c65782f1035a06ac0d08a9d1b3a4c2460e884516562cbc37f9695059659b254ecb29161e0c3c59a882907a62a743fe89d7070a54a41aa85d70dfe2e8cac65697a1d23d3294cc42525315a5622c845706ba0e5c1e68ed5158d5a467a6968d87321a0ab43d12f0b624e7ab42c425107a250a788c0450d92408431381ab03423c42b28c5b116c959263a98b2eac8714742b0563385c6078c93f55ed892e01aaacdc07f172d254e38b81db18a1220601189528ed71dac44043a38e060e8a911c9cd2445553e02295eca97f205ca5f50578602415aa98cdc92b3553ee2f6954ea71306b49c4480990123b0a999c3f52665199e3d08666a6ef487c9bb530386124c0a873cfb721cd4d769ae8586832f05540cb4f2ba3de3caa95fc845257d0c9e01c8326a1ff0c2487f4d31948634c27bbd21f1eed50ae04a942aa9d71064a7d4f0386063c0a9f0c1a329d546be00b91aea713021c9f0480990124e229a2c0692689408e30d9022a66701949995159860645628ccc30f23311d7e321875ea357005c8d54dc9ad0a3722a43c421290d520620c9530a38f01a48e3540d8b0a520287dc63f281929d61788a74841f083c87d55a38bde002a503c379140d55a617195688ccf1a04333487d8c8621f29ffc2f127fd53c6a789262a6ef0a6c9bb540b86fa502a99fc523267d47ee22291fa9067211cad14597908220ca27fc4ff0b2d506e1ba941aa60b022c982462389fe188a74fc6491d3d4ee641593b8a3d311c48f4521f8536487a8d1c2f10bb6468c731527f872a49fab16c72d22211d7e3af81fd0d0d578e3028ceaa76b1c949da55dd814a583203fc07f108a2fda94bc5170e9141362a184d48cd32d242d88b6686472e2c1918b76821341345ae409b821235f203fc07f01324a5c1ae8381071a0e5c334943f0fd216a42d3884901d6127c96c93412a56001c3ad8af7158a07ec04d55b79c5a31f2883d107166d56ce0f295a9849e092c16e8216ab27096c6e75107a20e2d9a8aac75b147629ec4fa8b111b622f041ea83d71392) (ReplayFast.packedGroup 6 0x11c3ad962b158a2bdc50389c903f6127c2ec4f8996f62e4456c8b0b16e2534cadc931c84871f7c18282432c9d39e65758af515e64b5c5744e5b818e0c7a1d9c2e1083e0eca6ced1af083e1e5cb278fdb0ca6090e2798e7920760d24086c06700ca1d3a05bc08f016e185430886031cb63674717824318c2043473a93611db6533c793cebb1efa176c7c487f916fa2b6c58689bb0cce3c9a7c4d6550ff13df65bd8ad9161607eca42410d9d8e24ec35e810d0fd20c2c0aa80151eef111c15f40b7811e367472d82430c52169c2d4968d127612c425680b72c9d3c464248f00941328245278a8f17c53a065008a47150e2f8a73bc5230e95396e630808f1b3a38bc73b8e5b0c2a180c121839f23c20434ae38fdb0ca613cc913893b04d255b418186fd08fa39d49b086ff0ea2518485d95729cef169c2d484b1095a3544afe92730832065a72dc6150c2249cc20c80149b3b38bc121808f108a4c246ce87d5208253cc20d810c9c5f0e5c6a64c1786c238d2404c2170499153e044808702a60204611826d0a2a04ca121c4170a9e1f541838381011e4234aae81f10f2e335476f82430b36084c7ed82b7057a0f2c610845910924d8473a95430c0616fc55f8ab71c922ad23eac845101230aa2a7c08f0702335408584170f2e5574183908d182e25a45c9962309da12dc2ea85cd029a4afc300851b0a3e148c2a78a2d0bfa212417486c50fa9386e16f8e03841209326f1c3851ef1377e2469094857f0afc1e44dd38e122bb26b7c10b21050436764810d124135263fe87fb23da1c24a1e4c17870a25a453046298b4e16a431484b1182d32863a38676940f135426985190ac1131e08183870fde131c5034c5f9942317a503ca0702060e1c87f94a0994329f46644c179d5a30262ea92c50b9d2e7e26984732525298630a951292d30c1c214929e91eb55646f947eb96022c143808b068d6f17cc5f68cbf1f5118a62d385a908ea3ab42ea459b807600f41ab40e3ad2e53da047c52b01c62cfc047883f083a396c4188491261e20bc5a186171f122d1cb4e92570f3240dc70182bb18622bec4dd8e2729da2b241cb8f2d07671164229810f82fa06ea047c0e31676023c592968d2491023e071808f167a2d2459f8b250a5618a44229309183a29e41f38c2b16822b8c2f88bed052a501c57d940115920e5c9c38f2d08b6106c8f5408f821e2a54071852b021e36bc1c6830307c20cbc6da81e7169236745a38f89167e2d0c3ad83b316823c0c61880e51376023cb1243b39b5e2b245a48e812b4e2bec9b796a308062ab41b28de2821f038c59d8d9d168e2c947c4852b15c6043c3d090ab07661fac2cd43cf879e1ff22cdcb3f15f62b240fd835f168218fc6b782ef169228ec53d8def1c9225c44bb86090c0e32bc49f833f1de24a3c7cb83410e1e1c446ef840f2856088a1d9c6b70c964ed43928875239e19e49cf8a252d56106c0a98132821f2cec5a48d9d168e2cfc51d8a7b13ea0e7c5a1810f168218fc3818c31137626f44da8e2712fe323c80c8e05297e0aac3048607110601e4492891108260bbc48a8c0d0b3a3422087cd9d168e043c3258b49167e2d0c3ad830b13a213cc7f086ff22c639bc0a683b2821f569c3258b3b16924d6c201841b083252fc9cf89c709e232bc94786ff1c363022084c9691d61038eb48852b01c636d41f0838d021220fc20e91092902114c11d93928213043c0718a791fe9038e087852b073e166c084883f083a20c4071882f0c2e495c701849111ea16c45ae8ae714862a0c5ad8b6116ca2bfc7fe9099159923d61cf8b2d14ee28dc37b8ae116562cc459a8ac71ffa2be2248c41d107e0f9c61585f105f74e1c404410985f6166c087852b108a30741f38c2b22062fb414a9407092204241cb8f7708b6106c79681ba892314ac4228c2b183a2fb414a94070b3616c459686f7165e124459b459b821e14ac984859b107e411c016930f173d166e98482fb9fea043e087838d05f6212487242fb821e38f4087838d0a560c0c1f0832f1b6a079c6d78a611e06039417d8b2d16522cbc59b808f092318146e38e4885f73674295810f1b5e36d40f383e114c23c0c0aa915507d6166c2d889fd14862a0c5b08b67185a2d7c566947f13621c0c99c8aff1cee117432684e70922392417d82f910aa11ec306966f1106127c20788f494c30c0cad393fb1e9913f627885d2821f14ac087884914c23524b4284fc94c3043c855852b182e1fac6508b2d16522b845978ac7166e2be46e382ef2bc60d7c30289c920ee38ac7138a611a11328685585630b622d745738b6716be2bfc1778d7512e2494260bc6b70c96525c392867910ea2894b55848d26d626744d885b11389043e2958c17021e20fc20e80e3197220c4417861724ae380c6508af9165a2b845988b2f158e0bbc1af94ed127625dc7788dd299433284295810f182e20fc071841d105e20c430b92571c0632e42d88ae722463c42701c3811b81043e60b8d9d0a56166c08786f716522cbc59b86051c9207c46e384171c05166e5ae8b7716fa2dd45bd859b1efa370a087cd9d182e16c457389fd14862a0c5b08b6716be2d94b0087030c7e158c177810f20ee1f749608411081e182c4dd85e30bca49d260bc52b182e20fc20e802d261e06345cf4c178a563a0460b8b2d13e229dc37b8b2915c2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a644d8803f010a26644b0d59d0b724e7a05dc82d0a8e4aea05ac83f242a25843f080bb13a20c2c86780b51e161fa4660c58d29de1d1400849d1a532005430b8cc092c348544b08617010a13b48d892ba92c31f84785921521d220fc7ec9045209e4a6400b8d29252a274493a896093a348148749197002e3b244e880f105da0d940fd834511de345ca1d86bd248e46ac71e8e3723013f6690a883f2586108c1c08613105e3f64b0b5045a08a49d61cb89ce9fd30e5c41f84251fd20b74418845902fa403a822c7e105da3c2c90a90e9107e267c8228082a297452c3d25045a1d2122c71e93d4933f570c00b91971a521e64902801b133e53b441781fb06ca25dc2019044a4df108c1c0926ea42b20fc30c920ca1eb1e2c90a50e5841a0e149dd5071a42611d49244f139e2628d27efc4f325753f763c586fc9eef17542e681792cf93d361da8f4d0c3246c27a6c3b500fe20fc20e91b126da54f2745c42f25f9166e28d8560876b01fc1da92750ca2193c2cd8153035a4b5a2cdc07f143a166a094c649096a2e7c2d587ef0252011a2cdc07f24ea193c32887df1d16105c1c095f50b3605548774e8b80fe1ac403f92750c9e19443ef83b51d161844838803f274605543f48f770fdd3a2e03f92750c9e19443ef83b50c4e3f7c7ee85490a9a0554745869f21de08441cb8cbb21ea10f495c8f4ca0e3439453e90710d3d439687293510d3e020c15e88c8a1cb530c16090e4a5af021c040830b21dd39c6738881aa4eb0ed493a807f0c2a268293ac07f076a1ac493e924924ea189a968c5cb09ce04ca93ec5490a9a1a6293ac4bb2b5943beb4a83ca9f330af4160869a9e9b09b44ce4a79a4fa2cc24b1c2670e561bd2421d0ef16e50ed603f83b50d56210c53c864f12c605545fe88690baa4ae404584e31f31258e9e4896290d305544348bfc8d2f1a5c3e74a7980fe0ed435592750efe484c34c85d5097259ca1dac07f14f2022c1da86510c9e02140aa8bfd0baa14547a692b91f331804136818513393d3653c83b500fe194404281550baa2ff428a864f01164d9c4ce8f991d8526867228f4c876b26841da8a78a53f12e423d43b5ace21f841da808494f301fc53c92750c9e4c4496b815510d34e0c4345275934201fc20d8da324a31ac403f4da3a49229f461c869a832f0afc0cb4a7980fe1ac403f8a790c92193c32892d70be2368c93a4a79934229e403f5071858e1e6a80cc7550e0218e4742c6d51c16207253cd67114f21f8476f83bd0baa4c247428475253e0b1c16186a094f34c743f09071077a17cc2ea925108ea4cb24d0c07f20321aac4218c3513424f246c18a78934340644218c3500fe1aac4b18a790112022c3bf8c4092c719443248e99134226c44e2803d13a200fc4d989630bb61814968869e94f3210c61a807f0d5629e498e90712572153c2579248a63b00f401f869ca0e317342e78153249211d401f4a79986a29e43ba8fa119be053464f501980fe4c7461a931120324c848389387280d4cc62599330a80f4c4403f8e85254e2eee25c8bbaa0e3022c95c86a520e239dc33b851f04da50da838c78920e212e466f531180fe19443249310a6434c8403f931d186a3a1435884af26594c8680c807f263a4c8481d86b114f14c8698e86a514f2458c0a68fff0dd2175298ec7d5108a32ea80cc07f17fa4b5c80c931d26de3a1280ccbfd00fe17342e78153280e553474290192802569423a83e3265a4c841e186a5286a1d14a31540797fa01fc931803d007e337c041956b0d3950064228c2aa79319446a853b58b622d029c3c97301c640ea9b7c08b01124c042e6533995d20bbc580531d97fa498c0425311a54e4aac9884a79986a29e48e28017007e4c72996c69d0d320b143cd53218d66082c34e531da792337a988c03f26614b5e03f864f0ca22ff42e69557007e4b169549330a57f12bc990529f8f36544293ec755165d443e8878b66a4eb1584434803f00721342939cbfd0b9a555c01f803925521342071c5f126ce2fb42f98bcb04ce038a613c7e120e6309c39a8812a4a32f2c74b52498d3a495c34c4a2d895e123451652138a8e150c34c51ed8d36152c34e51e18a8e17540aa90ab26214556364839b24f9448e7c48abca20718fc36b50ff8c9a020a872c8c9010542ae326808491930c2c464509983f61d6c6ec5047879a359e40f8d670ff540de14c8d72a0332ff413195a501053fd658b8b1916462c744ac8b209fd30e5caed4fe18c96099c8b186fa9f9b3b4433b851700d53ea67f48b3e9f132ad455c895915653c9e90f83c89da319ec14c86769d6f2c3479e8b0294f350b42ecc0870112484a047c1e7066501fe04780b70c2646c403f44c7a4fe2afa121c045093e281a05bc08f016e01fc30a86110c06090c63085d91db629e473a9361299e1d149968d4d0fde004479384c721fe011cb2784ad099e4aa42b0851b00ce3f3253cc5d9016e090c4228a7918e6302c414952b000e58dc75b943f15be2b14a008af68bb3023c63080b700fe184430185d89d6f532458b4d9d8c9a3b8a121c08f016e01fc30a86110c064c2463085d91cea4d849968d4d1b3a52b47c485db04863f6c3f08a352c9e18d4aef80d1093e3b44b1589c90b7e389c55a8eb715713b465c58b731da237822eccec712761af41c0838d072e4d04a1f952b000e) (ReplayFast.packedGroup 6 0x161c7848e9a843b02d43098293093256ac10e49998d823fcc56b897d1c4e53b210ec0b513322e045f98b1f170e0a4c3098af105e22e842eb934f0bda2e349ec83d313763eac7138f5f09324f942c68b79017e034c3a983cf063e4d1c76886c1293e087456b49998526126430980b52b56184c05a8f5f17e602d44cc85ed0b8a17ac2eb82930932184c9f2858d01a6300c87f93070d8231243f28f5906da407a624c9a5135632bc607924316f655d424f906d0105300e601832697e726642e385eb269e0a4c24c841d026647f4145828f0fbe19f24cccba1052520ae5c48aef07a62c72232c6a726410a4e05a829317022e1c5b78639105611f44cc92c708c926a63e38f230e923b94aa6482ba496119605a829317022dbc5c3863908ca11f441589998bae17b46de8b8c90571194868848b08fa02d41498b6f15e22e045c387010c72184c5a28b6314ae28444158b1f05e226645bc865d226a1d4c6b089651a2e15ac2b484a512f226447f9910321364b9c26f4999816a0a4c5c0846509164344a01882b163e04f45788b6f170e3b843c994fb171a4f6493a89bb136a100c43088fb1d424ffc56b825123b120ae92789a888cb02d41498b6f15e22e045b18b871dc2185c309856f0b0e175c9a785ed171a38544dd89bd136a21847138eab1d422b5c4158b1f08ca2fcc3c986b504160b5c164828b24fe3d7a415c0b5240a3b82232c3d316de2e1c3808639168a295c5088b792cbe197c3a987f708ca12144cc89168527186430b86130526544a15dc4611892188a149c0b50526209496886130f260aec415847d09161254868916f0ba6175c9cd89a50fca0d747af9337060a3e028b7ce43010520ae92582bb816a0a4c3c98edb05760b0441292d1299e1d1430c861724ae20ac30994c30bae17ac2b094c908fa00448b78e18a993175c76d92d1299e53247af94472bee547caaf87e506ba0d642c6812108b1557e4d2955f1a2e32bc24f865f2486133c02295aea993171c2f58132a987184c05a958329914b462f6880b101e530c14d87488527186430b86132a260a4c96885ed0b8e17ac2eb86132aca0c1406c80bd08663fec5d2933708fa0d746bf939ba99e55ca219c4332736563aab2d56b2ac955ce68b8caf0ff2528aab2c293249702d430995aa85274b442f694cf0e8a185c2f585610b8e4d3c2eb86190c2602d41498019002a492cac0847d281a0044ab28f5f288e5674ab99472ab3b0b5c1058045072a0932ac0cf5f01a6547cab9c0fb2b010a4e309829318063e02149d2d10bda185c2f585610b8a4d3c30980b5052655ae2458082aacb3b6c91e916f9ebe511c022944d1b7a4e0a149c5d71ebe533c2c6951f0866020cab28edb288e3d648d0916f05b20dfc0228a9d041204841495565aa2254f2a8fd4cf288e3d64a398045099e135c24f86b52bee557ca8f87e4aabf26944d58caf181e1fe4aba5473a99e40b4a268cfb28e548162179204933318e44cc9282aa9b1f1c8be9342aa8f2e0c31c8b70a2df40748b74f779eee2deaa9ec4af08f54d7626684cf008a1b2a968d35d0c32185c30992d12a27300cab252c7816a184c96355118ca2020a968d2d129e6532675a8082a5a310bc30b92d11a0e13dca6452d1891612bc32886a108f60af496854ef8d6a091aa64d24f0105530e24a88a6a97f486c7604f7796ee2bac58c95e516d131c604584f11eee021437c900501b2477c63854a1a4c6575c2e750d783ce435aa4bc1510ba952063258ed0a8ff19e44a681cd02de0c7aa30c859127d50f643f8cb6a86f20ec8275435ac220eb2a17c2e503c2093aa16ce4f0875501e20e884110610ee61dc8c3310254f361838f1721bd208e41d8822a793037c19a5387989a16a29c1cb7115e6468456c537382a230229b6c9d715d12a663c388ed0c9e4d3cae59301084e2a62990c64924262fa433b96a91f993b260448ec8845f0b8c228822f05394c4632880808cdf19bc0085301884a4bf2961cb6f171a2b5c58f8b092a8e2bc294ad55f162949d6aa58b8c977719445dd8016a49710bc9258082a48f0f6c4a65205a69e17ac2e3826302654606324849323021f828d5c6490cee3b443f0933f2b4a4606185931c9daf06dc76b517b97022dbc3848b8ca2df2d8c57391a11599433e4349045a08a122c01c803f140d41162c385eb064e158425784cc9fd3500c2c34fd9989a13dc604806725693cee181932307d20a2c1e44ec9906a069460485d508ea3f5261bc77d186d1a4e9b98693106a10d495d930113bd1a4e9b987910d264f348a04e19a2de281a694c5870b1a17ac3ff80d30ca60c9a660cc5706b532e63ef847a9807185c30c801697ef16e45a149f78b722d024e8c6170f1a13c44fb85d50ca659ca4d8c015002e00e24cfc7531e7526660e9885892c3192c983495f81a616321d5d24101be0e4c1d58393174a00443f74491a73e16e489740bba2f6229a05ac83f016a02ec30b8d2c817720fc05a9209242a43a48cb912f002a005c01f8960816b20fc05a861723622fda05ac0bb016a485441f8015253241fc70c40bba42a20fc2488617236202ea248c999016a1244785921521d220fc7ec895f084a3fa4418882f008e184c15d8477140e300c6604491907e1244867495f907e005c3cc92050caa20bc65c841d133e0bdc4af4999816a4854874883f0ca6)) (q (ReplayFast.packedGroup 6 0x17342e78e432a4d0c9e193960706023c243f085cd0bde1192193c499092a0c9c980874500225034245868f0bde1a5495485c91e122fa4349883526a6549c26a834b0462084234ac5d52bae1754ac58ee526a657cc108468f8b9a1a3c7848be9105a1e749bc8441060a0cba193d40d0bda173c2e694771351055e186801b043a229c193815688cb581c98087910ca21a546048fd906b60694ac54327864e02646ae8465269e17ac0f38ed10cfe193490f942c88cb173c4c48e92864f119435386492a7a3a9c98e4157864e161c2f580b500360c346ae821d08763e0c6d392bb02ae1a4c2d395aa887720d42128427228259f404286551d4d0c9e05a830d043a0c9a186c01b016a0c3423e849908762e045c38b6f0c721c044ef916d27b110ee186849908fa006c10e89df17e6175c21d8edb1332581c9568f831e124aea4ccd39b134a1f94a678e0d2a0e45b4921443b97e617bc18684950916006c10e9301133210ecb034999843a4c041868bf30bde006c24a848b133210ee3c891411812054421d4999816a0c3424c8bf30bae277c10e8bbf13321d140088ec9106a4bbc4164bf3843a17341868be91ef602d4ac1879c93bf0c3400d899da81a432a186c21d061a161c2f5934f0036110c04c8ed10bde193421d8d0b133926e610b82469367078c12344438d4e1924768430d803602d42b785870bae17b4a67830d17022e1c5b78af1171a2c7c9ec83d3137a25fc2218b790ea63fcc4cf85291891110e05a830d16de2bc45c08b870b0e17b400d93d9137621847508ad7137a25fc31c94cf043a1a0498084432c0e2a243a887910daa3b0426c8435189a004a221c0b5061a08745df8b4516de2bc45c08b870b0e17b400d93d9137621847508ad70d6a26d447d89bd1d5618e458f8b8d16c6533c9a7827316124a0c2b58569088604f44cec5d50d264aa42664443963e2bc45c38b81152e295c508954b27fe100c202840704b620d442a875111b2220c16885530f550c362c3801b043a0c3404c84432552172426686938a8611d46044443843a1754685801b043a31342ea80b5061a161c2f685d725763e0c261819b2c0e266441193d4861b08744ce85d525522efc05a85870bda4c0400d87450bd64d3c2eb8271061a006499384f7105a581c41a85431332110c21e93cf0d6a3ecc14e430d843a26742ea92a90036161c2f585ef13be59f432884af0fc20c342c68fd727aa41140978692933b342c2c385c9043a006c95d93110fc254f4ac6830c933351cca2349899f06069441a4823872a313a149c06709ce02040ab401b843a02d41498c3509323f9c4118d5d187626744c485cd003613645c08b87268e2de45c68b090e0626647e6498989320c0c9a785eb07d22fcc5da89b31779006e10e8c35052612646ae8c3b133a208c7f383030b9a173c2c78153003601a41f48bb513663bfa00dc1530f2a138cad296af1372020c4c4801b24e618fc3a986c1199a570a61dc5ed197e31ba61ac2930606087405a8f75186a2e1c5b78c3b08fa322c5c68c530bae36f2645c0b50bda17349208d6117d130ee05a8c3517022dbc5c3870116c608742b788a7171a30ec5bc8753192226443d2855314ca312261ac293043a30d4245849518a64d3c2c28f3b02aa35447c04c53892a122c2e684f70a8e3a6a61ac2930606161c9a783e9176a2fcc05a821d174a30d47bd95aa986b508c8974bb5885e3b2a193cbbf2b550a4e10e80b5052612642c385d7269e17b4411899d064e2e045c38b8d16f22c243818c310c7e1d4c4dd89bd1c4e25fca7686d515ae136436085d51da205549a3499d90461264b038307085a1f848f08799186a43fa193c21d052612642c683271366055406985d52552150c26684cf0d82011a193c2930932163405f821d0b0e26742f58869176a1bfca6d92fb06c60bbc629864d064d314e33e81cd19352ef600b8326976b087443482930932161c4ce85eb269e175c193864d1da21b045da902e936712648558bbc933b208c2f6934f09322e0c5c48b7b0c7e1d4c4ce8ad9199a2c2c183842d0fc230d432689b2933b078c3608ed10cfe193490f828f133a26ca411c4990d4e46aa149c21d016a15bc1498b81170e2d8c5b786390e02208c5c68c3b16f21d4c64889910f4a154c62485d70b9a136461e897d10c24542624c639186236f44de897f057630f261dc0b5171a2e1c7458e9b0ea21e4476081530b9e17542eb84d9186230ec61e4bf38862054c8b24293852617b43a2821d016a2fcc24580111892542c6298e89191635867bd8f5e98a702d410e82930bda2fcc3a2801118923b6c2c2848b08fa533c2eb8e0d1d1235847bd8f05008a553ca0f8c530ba93c16a26902f134a345c657865d18622daa744c08b10d2020a706cb8317122dc457994d71615312674d8791219d2fce5f98c4929e64f52624c21d016a2efc7af4bf3852608742c68bf3189202d410e8d611d36152c2a0935c9ac30874645c7991d35312610e829317e610bc6249607060e0b14ae74c498526175c2f785eb0bda022c2b08edb299e1d146248e8910c2340c3f295071ac2197a624caf3161631241b18c8a9ac307347824c499db6533c9c18b7b1c1a55d25f9c5eb269e3a6c3c8856117e610c40a985d5181211d47eb813326d606dc097828908a12fce7458c451362133a149c21d0b9a) (ReplayFast.packedGroup 6 0xc34132802d1d82153c7b484310f821e62218c4b5061909ae76e80e38dda00b413280e304d62324a5f426b8dda1f04071830d04ca3a6c2a582651d3600b4218879881c71bb4186802d04ca038c41c826a81c7169c0718a850962185a542c4bd09763b044efc1531811242e39d87ce91931e3474d48698c921a8c34c454b8a96169a376c6ed2c8a0c32376c265005a0c3485c801b25423d1a375d2b9230e1eea2a7c1a9034a1bac6434431861a0994016886908623da400d86ed02a6173c95c854e886310c400b8d508ddb420c6228c868bb327344859222887707ec11440e38dda3b042ec843101c610ea376c78d13be20b2071c0e301021bb446440e381c6309a4efc4f1178e41cc40282670df1274657d836315c526a6583836315dd26660a183ac8d270a2c136426ba61e09aa30bc79908763b022e5c14d197d0c9e10693ec859f1c1c16787a6805b006c2e58265133200b45b18b45064e2e343e08b87084a20d43c78b8125fa2de400d8b3324a626ec713863f0ea23bda217c5d50d26169a193c265084a3092016c265064e00b40458265061a54dc2d484ad1fb100b600d842f005a1e146db402d885e021c045826500362e5c7b4883124ae0b049e6861704ca10bc00d802d13522e5c7b487511d1616f4a4c8af90dee333456346179352099430b801b1d1600b44cc829f165227f45418b3b16ca2d8457f8b5f185a18fc6668acd13a236bc57383630fca26944d58caf1d5630c467a898d2c32178c4cd49d196ca2d6c64889711dea395a4d4c26500363a2caa8461784ca185a4ccc01b1d1d257e02295b291db2d745bb8b7b24a62dd230ccc4703c601aa30bc42f1849184e95493ea84cb006c30986170c320994a8147ff8d4a1924924479d8c9e1acc87a474d8e5a5224b164265803609942e5c07f107e48220bec45308b24dac9bc829b02fa1002186c01b172d099600d94b684a73cbc25340b596be2d6c5738ea11599006e00d82530eee02d407a82650bde4d3c7d0884108c909961298bc9016a099418694a11d82520c931912f210600fc6438cf088cb0b9c3e6412d88ae04b42294253861a02d400d80f51b66094c24c84950b2e210423285cb0b9a17542f7934f05ce3654ac58dd51061172e4208f0917d215746ca87cb05ce1d32129c30d016a006c07a82650b96210412987830b0e17bc2f5920d2281094e00d884104a63a4c2f7934f0bd60b9c6ca91408dd71a4c2ea45cb861a1196a03801a887710c441a4249808a092207ac6ad01e910ce15e83c2861b186430b8613016a55ec132c01b0f0a2104903421d8706011470d415194d63d24533410785be46da00dc01b016a087424c8495020e0994186830501b250dc23284330876172c0a895972a0a02f22e5c01529061e34638934e8877006c1328326886710ec3a7430d843a122c040821d04ca55ac05a801b091627448418ec1007e321c7c04265820e087424a84990036184c30b861904ca0c1406c80150f1e10cc18692351ff602f42e5814b00d6409421dc29b0532393a186d34f0b8a1e7481242658c26087424580b5135255ac10e410784ca0c3400d843b1ef616a40838327002910ee132830d003623b421d960719fa1e343759497002910ee47680b5043a09943ff847d0932266400d830d08ca257c04c89df0ea21e3400a81510b9e175c70c843b008a3d7a21dd02f134a26ac68b8caf181e10ec7bb49df91da266405a8265061a3d7c00d846501a620d441684270882111400a813509e23132476c01b0f1e0994a974465805a11923ffc01b153223b4327878717924be43ff499984ca0c342f694750b9d1ffe53e8da309821a82132c613016a3d7c05a821d0932266400d8617061a186400a878f005a184c24a847d2b4648d403585c70b8a1ffc13295f10c6a1f7c32786ff052a2a144af80eb01f63bb421282c903e2277c5d395070cba2fe44de8f5913ae4b225d3c7e5134a268c68b8bcf0cba0d1458049dfa9b22c524ccc0b50c260c342f69582861b006c4cc830d13a32744347430d843a122c040830c92bf2e1c5b78b8d0e262e9a21dc43b0c6e552433081d92a4656bc7b38ad4861b266410e848b1aa2087405a8999061a122c00d89df0132257a4efc02d2ae10c36245830d0035266600d821d09160c3430b861312be087405a801b08fa1264245830d1332277c30980110dfe3e045d3caf1163e2dbc5c68b791ea64ac24efc613005a26a67c08ee0933302d4309821d1ebe006c245830d0c2e184cad18bcb0022257e01c8e18861b193c3c38cde843b0c345d3821c8f3b487c9a1421d843a006ca29830d016a56aa34ac7130c6e49543fc434b96e234f45bd430d843a0d2c18686951ef6561c2d44695816a0c344af8f5e88cb274490d8014861b0c349ea443b96da2c5c7b38b70861b08742c3834b00362a642f685eb269e02d42c6843b01322584347856108ca4a84186468f811213c495d44658132158491e84cd02460114097849f097e11dc27994f1042628a41ac875108ca40bc4d595f7288e303c69e4465a5862e1a21dc01b13a2486c5de434b80360c9e3c7952e861b02642c684cd09ae034c0918fdf0b5212fa10ec587043a02d43098f5e843b17ac00d858d01a6300c3c78d2882af54749758aa480370c3400d821d02ae0c9c24c8495069617bc21d8f091f06369c95d434b8932))) (q (q (ReplayFast.packedGroup 6 0x18cc5b04ba7872a2e9c7d881b911912e9e1ca80db02422e9a4d8c11301fa0e544d8812103722324244803a93630e547d880db174e1224afe495f8b7a4d82431c61b0b4d044e089830112be037c2c695f30a3e4902089c95f10c6037c0db858d2482044c28f89b0805f006c017495f91c60d461ca8351036e3ec406d8863020203e407f80452b66022491e81a92b520784195806b1112146c28e881310732e5c8848e7526c216c441e435181f20e5402283511f62257c0dc8c971072420c25884ab0a7a00ec26b80fb2b520784b34483992be03e41ca804505ba09341048839177b03f425685a51aa10d4607c8395008a034406d81212bfa0d4426984ab095a420c0898b9f85ba380a1a8d5fd09124de403582e306a103e61ca80450d6a2a6407c90830966257c26a84d301be0344afe8541091a2e7c69b8d2b022503e635a8395008a03e40d481b701023ec425780db09aa134c28c8ba7a6f246e40354a9984160b741264a858966156c26849fb93f61ff253cc9fb16ad26c618295f286a3265c126845106a2085a4cbc08b010e0b741268a7d08a1257e1ca80451f62135426981b90a3223269bc93f100d520e610b808b010e20e241ecfa9169120e625f80190225209e07c81b71d891ffe1b782f51c491fa668b8fb9195e18e470a8ddb2656491a3e0c6490d4e19da3ddc3f7108a20323c8c39717ca01fa1c8c6c907223982376c303065e48ac070829900d51a567a68b588d2301fc589468f80362c4a336cb1f14ea2bc2261cc070f75090e12189c909862b6c5be863f0cce3332261c43f17822c64a498ac48487519c71385bd2c09088609185ac82eb088426181751666006c5c78b870c062e0470289c91c4e2d8c5848b970b7e184455d8691005e2de4a768df304862b5a0bacb8d0bda229c86594fb280638e40ba8cbe8987130c5b08241098608845c4801b17162c1c301866d15de0d8c2f687e51346323cb078e39197e05347f444c389860884abf860300361a3c2a58b970d2200bcb1d907506ba0d9c34a85bd1556257c56346959562257c56646918c921a9c309468f8c06006c2a5868f0b7a52e453c8d048d1f443c92e8ae68c27006c30944c38442180c2618b831616006c5c887551a0a0d8c1b484992acd19b62f683f70d1e204c326866d1c9e213a347c5ed07ee54c4409849b092619d4aa9884e89870174110c2211702006c5c78b8716de180c70289c70c722c2452b8a1116c6130c59989eb0eaa38144e3897b188644f44e58eab1392218438086390f4a40ac32f85530902188c0df903289872dbc5c0801b171e2e1c301856f16c61d5470289c712f644f44e58eab0e021e942a982bb20550886301801b09862e445c18b8904422dc2261c68f09860e3c26196610d2a130e301801b0bda130c5c58b07087e1e4468244c38bda180c00d8691098649047e246918d2210fc76d860304422c145ba8ccd15a61f0418783890dd91f0692e8aec8d1f1a3c1c796610d2b152c301965d04431d54702902b0c721c0468289c9138e272cb36886112f63aac32f913d18861e94110827d0a52188c15091ac8d1f1a3c5b68b61160e17b430185b71686185430884310d2a1f943c8c36906c62ae49208aee8d2b0a7c5bf863900362e2c5b08b0714a62a4c2f689a51346345c4bd8c8f2c1e3fdc40d8f911c7210643b486ff0f222edc32f8fe515de23344958fb903a6188c12e86da8d1f180c34886950d1e57aa34ac6030d221a541ae83630ddb17b430188a7219653ec23e94031c7214843ca82991aaa4bd234ac6950fca268c647960f1c0a2d7c376930a8f230c0c66b87e102aa5442376d0c91d32229c24595ac8d2b57bc2f6869506c63d7c9208f588d2b1f944d18c8f1c0a5852348c5ed00362c345c28b730d2254641b49241157d1a468de868f88fa229a30bcd0528d9184e30884b52659153e32486a92491152e00d946c89872dbc5b988432a0e341221ac1e70cf110c600b950e861b1e3cb3f429391a60972135c9910f5d09960f18c46831b1c644cb40e38aae0b4446f8938805b06dc830401b80360994071807f1c120994071801b00fe30dc0c68f4d005a1a9432493210fc217342ea94c50036038c03f818d005a1a94990864904ca17342ea92b91cee051c634806a805b038c90a826b01c6006c7a6807f005a09946968017052509ae135818d01c6006c03f802d04ca20f441386b126a24a9c95593308527005460492bb002a0a4c27b426b81c6006c7a6807f005a09944188835107a1e446228015136209aa0c6c26501c620dc418830d034a063400d807f179a1e1c75f8dd5258a1752186c18d0036038c03f8265106e34b475f8f4d005a00544d887ff04d71ac430992ba831b006c071807f04ca2f3441b86910fd1038e186826504d6152c071818d0862169a0c6c01b031a1e342788cc317921a3c0a592b90c02480c98944318dda2d8c00d8b3304d62e342ed80e3163e0c3401682651d8210c408584351a862bc41e982f125422aec06384ad079e56341ae8354886300b43768ec11612185c3e08431093e1bb45b1801b166609ac5c685db061a130c3a8854e8c2f1bb40718b1f05ee00b4760854b16c6006c599826b171a176c18682652542192c55d84ad27ea2bc41e98361018e0f3a2a7cb8716f21a545b7454b84ca0c342d3830d09620c3413285a70dda) (ReplayFast.packedGroup 6 0x5206ad34f01a9386601980351cfe28ba706c81b0566207a704c6b3000933661ca8cd89c0f1b046a34d778c961cb440586770a3e35da701d649166137ee1c68c98810721140414dbd969616c45934db78b0e162c2908794810b19343f0408387da203c0418085003617b41da408387da2034407852318d60c0c0418f9d00d64564059934481070194041408587da2034407852318d60c0c88d828f00d6020e0c191d0810302140418081002936ce25a86b1177e369e8108a0698d70fb4406880f18d632fc3a181791e0536565be801b169d354641f92992536483c6a84d7387fa20326b0c71107b21fea143c70f0ff1018618e831902da0a1c0304d5d86ce07ec79a45359aa61db429a868a9a871f6417982f510aa3884441876f0d0d271620b943106b512463ed87d71c622064a904431994e001a05dc72d0c96420201fc9a3179e07ec1b389ab181e1a1c3ec834506820654320868b1292331c07880f32322213477491748073180c7f1401788460d6200ac491232e0054218968d1a8500563d08d43002e005401f8039017627143f38a069aa3006c77e49c59a86005c00a9083007e16ac9cf912f0b7241048cb40bb8f42350c4e28a311d8e273c8d7884501763bf2248c017002a00fc84185ab0921271600a8017138a5434b434d439d82005c00a803f210616ac7c04d3f80ca099c99749b7908e26da61dcc3b0b1934de59b85db172134a6180933c9a1716940d5924898ef49f463b924899e34c7c34e4cdf975212ec10686a90c924c0c98e40af87ee1cdc0574c8b8a3e0ccca9285850bf5321e249858f18e3487c33e4c698712381a629cba32d49313e53f801b153d31363028c49961a311600d8afc9877147c2c54c37a28e37ea61ac01b179130b603285fe984f193c93d4c25903e2d62058ca3501623c4a604d61d1615301e328846f2365300e3558c6697e740445854bcd9ff22e425e4cb4d16ae1c245a84bc7841239925d3c8451815231e9b388c707892e4e58e8b171a7e2c624fdd5e100d520e655f836105de0cdc1878fab10c22b6c1ce81d91c6a0c7459b80bf18c22e2c41c884517221c4c72690cc907320e48288b7c93631bfc958499f83ce01aa471c20d18c9231e185894a90c707643899146909f0bbc4b2896d179e0cfc4758e7f044e045c18e483983b23a8467390531721209e22f84a6901321847da47c398a21e9c735827d043653fa34bd68916cd19c624a85908c4f193c35990e48a9f06ac1a84519ac6657b2146c045072a2a6426a828d095e4e82264c24d04960b8c6b9422f8c9234dc5d48421187100f60358cbf1e7100b6022839515320ba4a04927f172606dc016829905160a5c146822e805b011407c82e9072a502493f84c9036e01ac6b98519007a12bc24684d10a9e00b422d81a9030204c22a7c7c30f8114661ca80cf104d132603380690abe35cc24b87470d2e13420d8c0d1109d044e1ca8045101103e607c8395008a04dc26480df01a206c4313867102261464089862701f2208c0db8045072a04dc06f86b50a9e2a6400b92928a33238c91e84d3140e1464a17806a822703e40228395026e03440d8867101be238c07c8823008a0e5409b80d10992037c08981b10c4e06dc338803f095e005c886923d2b5256cc0f0806b0abe20e2338c5ad095a3542313c1b101f2361431384c9008a1ad425984d50ab601ac0f082e324fd189e04580f910460e5402286270d92353c796844f1011189e07c8045072a04dc06f8b968363044c07c8045072a04dc06f81b120421b0436386b50d9200bc313861b172d189e5ac832b96ae2d3c5a6895916a506c607c8823036e01141ca813701a20d4433880f9104606dc2d58350822703e441181b7008a0e5409b80d101be13241fb884f03621884089806b03c20b8c93f90570d6a1b24431802f06561892310c4ad09560d46310801b0c4d06c60d880f9008a0e5409b80d101be213c41181b70956005c16e84ad06a229f48aa8b9686a301141ca80f9026e034406f884f095a208c0db84ab002e0b741fb812d108a2e5a0d8c045072a03e409b80d101be132442783f70b5a044c03581e105c6238c93f41138912134c26786c70ab6590c28d881281f3044c07e803b095a169c07c83510d9200bc0899693099206c407e803b095a0cac0808103008a1894431c08b0a7e085c26795692bfd0cae1fb883b1d7a08ce40685230bf506c60d8832b0226040407e80f906a21b2401784c902b2040c0228863118e0b0cab4806b0076122427484ad046611ea463d083086e12c41f083030792099c035803b0912231a431c425210612c4431432b83620d4408986c101fa1b1c3a2803b0992044c08180f906a21b240178045095a08cc19584cf09124de403581e12ad253a410b44c9872a036c239c1b91f610cae264847b0a2214ec27c4233822612b408080f906a21b24017804508e63db4267853f2106109431241b186a21b2407c81130d825a4c08080fd005e1b1c1ca8045136200ec25684cf0aa22e9c03380690ab614440ac908308f60b743298f6d178a533c137860303623ec422883cd065609140f8953513f626ec713823312ae16f4b018b6092af2e1c5bc8bdd170108ce5968b31133e2cba0d8c7df0c6a06c409093f3065e073411983cd05921d444ab8d17195e197c4fd8b7092af255c4c887a51302)) (q (ReplayFast.packedGroup 6 0x6c1da88451976219cab1511b8ca20202884c4bb1fa92676884899d114d44262f69400a1ff20dc6158ec3083a148c17d50e587920afc13650cf872e2f92864d123157d42e60028aa8a16b186c972478f8f1a1e3c00a50af96b62d7c3808b6098e720fc63950ab800a2c52182c301060a4f2c34c4d999b322cda05ec0bd010142768948ae8820b2c8c1788af48077041401d508396a21d945a75081858a0adc3e64f698d6212d45df854d1ed141ce41f904a92630974469893109fd41be4188427884e0052107c3011a4a040c766820e8767021c1d9506d8d725aaa830c01b1595415e05793331a8940765658acd003640b45608007158a105c1ae836f15460c1c846901ca0ab2b4c3848ace9917124c33e49f3944220ba3a6c72d0c9627cc3a68c8a99e31d5473e469999e21a627fdc36503f6376269fd4f71a7e151c8f442338466203a7cec3ff1ff51ed642283f7207e1eec7ce87350f69414e5b9801b16993bbe94d929d1dde0052822cae315ca181400d8af49c5338a47184fd39b4e169a71dc6bd1c7612d426e8541140d35f607d8d7c9c031afc7004fc180fe2d5a783c3050101386e06d8379065d322e645881292d725ac59b4d6581ca0cba649c831105e3e0c510c54d06a125ae00d8b268fe7267c19647b788aa116c15c82ea8f6b060c1c68f4b1fa5131615f830b8616020216fcf2926fe06a49d5820d0d5e1a7c9aa801505be386ca7784c5206e1f3a3d8d1e90a8e1bd23bcd18121291dde3bc877b00291d762568baa88ff1d74adf87a48873214423f8be0834b1c943948fa10e4e1bfc3a8877b0dc61de43ba87b10f661edc3da86e10eee00540d2819f087210843f98b9116e22dec6498af316162dec5b8819f0806116c1ae8d6515b225ac1cb8b8c92d7100c5b88b7b16162bcc1ae8d6515b20e5455e8f071ba203b44b58a5b1536057c9588a2108fa28f459a4f0796f62dc447788f31a2e303c958834b08fa127c2664d6585de38dc6b28bf4992718dc5858b91109e2c846518ad91c62303c22d838d11e635745c6484f86060f223f9c7770eea1c9c39286e10ef61de400a8729087210840cf87b70f661d4437f84030fe62dcc5be8b0d0c6e116c1ae884f16460bdc6498ca31e0e2b6a649cb23161a2df45b9840315ea46a456d8397208a275a427c77b0ef229223f9c7770eea1c9c7d087250dc21dec3bc80150e5210e42109053033e1edc3d987510dfe100c20d845b20aa3bb442787f30dfe4db41ae87510dfe324c7e083972bd13f063a886ff1f821bfc4eb8ac09f8318dc7e0954907a63b527e0c97112ee34647788bf51f81213e1ae8b1715ee2b7c6498b1f072e0e6495e8ac5155238dc0fd884ea0ab1d4437f84031ad6067c0d285d7030e52c40708a78a0a7067c3db87b30ea2100c20d845b06ba1fcc829838d19262de2829cb190dfe586a3f9d19b136910e63d987b10ea21bfc90f94b10842414c21c87f2a0a70f34201937916ae1fec822c9bb136a340c647881d2aa940ce37a85470df523c63c488f0a04b0df466a49e38852278a80fc3990fdd404624c8a3ca00b3dc42ac94dc97872d64518807e8f872f0c9bf471792a61c5c3e14ff99ff22c9a2cdc59b24790e6e1cd8be49ff73c8c4064ff9a16a2d2a17dd36b108a0bea7fbc5ef00fd3f9e06b80809fbf161c2c58495234a3f669b583c4982f0bbc60b4fcd8c1250f27ded26317fb2ff40404fb5a71611627d9c17b03753ea63b7840b10393e06213842500293dde24584cc9ed316ac68585a69ecf4f9479c4f538cf219dc0f3849b00d53d1e55f8755156d3ce67a395c49e5b19243538f089e270a640f54f09a4fa4922782d3cb097a00541f0841b029e33a277fc7f917213bde8f78a009deb32e41964ea38f121e2c00a4a49883600520d8c7df0ca206c46c7479b8d3647b43cd4a458eaa2e1a4a5d3b1274905ce0b984f90ddb148452244f98712405c9bc89fa82e71f7c18286b5263a122c35a83050fbe4c7437684f90d6a05cc751874505d20c143ef931d07124de4257953d0d3241c43d9894a89f31ad40b983050fbe4c741c4909309163a8c522874905321d241718247041612bca9e869924261e6c00d84f8948b148c2c3494b88b6067c0be417382e60364327931d091612bca9e86e10d311bb628b953c82e7193c0b990f50dda29141c49335215e57cc3a7877523fd1bb61c493351e32363c182894b0477122c2c7417387124cd452481731dee50dc5e580590e663c64a0d8335030e1bb411d8451034a10da524c6a90d5e0e2499a878b0416292499a864f1e321a84260858e82e71abc3548ef5071200543c48ef7179601648fd8d8f02e633a4182894b09de401277bc6a90d5e0e2499a8a489deb0e2499a81b5179623248c385210b213ba63278775223a4572772c7750c9e1ca43e785110de53b860a385d29dbb4dac20d84569d9708343578ebe8f031e043bf80149d93533c7de4ec595ba2b048168ec183f63c524b9ccc309e218442e681790f12193c4b98a29213a2f2c8c34ebf8c9e41ba74dcb8d1ce22e3a74cc01b16a53a4e00d8b549d1f0a241754e8baba250a42e94e8986f2423273bc0e100d5398600c93d49c9f1ae49834e4da69e4902721cecf1822357261cc1d30012007418c816d20a92ea61938cdf041a2ea461c81a906ae12ecac64e3582023172712c61d0c36) (q (ReplayFast.packedGroup 6 0x4c5a64bcc97232b011c6d9519188460df42295187855a59628c0c22f24d143d617a80c3063942e63eb87db0af542663478b22a08f196c32f865d03a610e2790c6512bf93a9e0c981992a7524064eb89012cc53a5e0d593ac8e2f015438b42438f42090a744c7d9232911fe31b847e98a7006c629460f8036183a34bc697171d26260d389889c373c1c9d349c5866e27126efc14f25ad34de1808e1a85f70beca004cfd9d2e0c2a4f1c30713c533861808e8886134f4407340d9a61204a2040c0d9010105260a48080829f053c04040cf819e0202069c0d301010346068808082ab055404040b381660202073c309010102860508080803300640734159803205620aec01902b9330e39680b716ad0c36045808706a20c325d6c0451759031eb5880c698830c2c6ad4a8995ca00145894a759e622ae2520c0b716b128b65659099169d031e49d84c5148251c435e872d0dfe192c00380c7145a356a063c0c71629290635e943a945b377c1854a0784d20b22213c83f253220b4418878d084d26fe35e9094898b1af44b041179d4e3f6c04040d79c5623141b28227022e0d1205bd1630036035406b84c5016e3fdc6cb44c581ae03541c68f208943100c22a40d781aa035c32587e12402123491342cd9a6e2d9a06bcb97093256aa06ac731032e0b3406a934f22c6020406b858a85d733f404042cd898a1284ae286ff0e5a006c0cb84a1059a26fc50380c7a94e0bac5918b37157e2b6c57a836b018e29d2175c8290b7e0baa503d0cf059926fe58a8ae716ca2ac459480c714ea0d7479044a1898a0b340cb84a10a57391400d94a489431314166872d0e621cbc8f8852b137e12845c649bf803626fc3c88b8e937f1bfc3968197137e26d4647872f0e6247c410c86810c96486458f8a2d140e3f8c5848a8921ea521c6204a078036180cb1792a10f2f43d4620452ba4322bc2262c19703161f8c79c872f0e621cb416687e30036001c8f88725172e011426e84b50f12281a166c01b0e5a1c940cb873122c61cbc16684c5071e1f8c79c955128da538c3f1884b0dfe1e5c201852b072a54023cbc75b103a35ac4e39631195e275c52092948a571bfc0dc817d08aa0b2c1e68f0e859b006c3928197059a2e2c5c38b1d15de0eeeb588004859b006c39681970e62458c1dd95a300fe14ac5998b8d171e2c7c5bc8b63294a2bc43ad85db07a639c47238db1072a180c2018b090f2e0b3404043bb8e620eec262d34f17410eee00d872d032e1cc437f807f0a562ccc5c68b8f163e2de45b194a515e22aec3ad85db018e0f4c7388e471b6219b4301840316120d7416694a88297052c04042eba1722a9206ac4f3092603520cbc19723023d320cbc725032e180c39786ff230e46041758b8716c62ccc94789b5191e006c5c7881f1036100c3ad935b16f228b418542eba302461c00d872d0e4a212c75781970c061cc48b1872f0dfe192c17590470776359ca0943bb829a0f348c881ad077613f400a8ce109890eee0d683cd07760afc00a8cc3172d0eee2e2830b07762e5c37e82c72b8d411e8b1819723020534201904723230f341e383c506162e5c13495c6a08f192c392872f22c61cc475781970c061cb400d884b230e460417586ff0ff626ec681911f0c961c9439791630e623abc0cb86030e5a006c425918723020bac3f2836326be4c92175c14d00361bfc59b90472322100c8cb87fb136a323c40d87510dfa09a459484030b862aac9b586f703720bac22b5197829a0f341e382690dee174c175817f08ad464600d8b37103e2724681935f0dee40ba823c6ff09e61ba418583cb0792100c8235181a2c605343989180a30f1cb48b1814d0e622d945c685bd166a46069a785d309e61ba418583c9284e332a0cbd163029a327c18587310e5a3ef48c08081243e060c0cb51819f7a13c42ea817902aa01ac2708080811f1614047934ea2eb0e2cb504c41802a1e24620516fa28220328b6c3f710ce20340c191f505322f2c291933f0bf545563eb87f90aee19728a0c52308aa114c0bf829500d53a6674c9458a2531f7c9174bbb9afa48ba07dc0ff01f62eea7e4cf310b6e2e1a7dfc0eb1cfd0d3606f834c9e6339141cc8b53003601fc76383ab1e622c1c6a78c99295a450420b830728b20d4c76f912903e23efca2b4f3196a6391403f83991d8e2db41d58aef16ee3cc47e4909185de18dc1af90909e632d4c722807f07562bbc17783991c8a2d4c7638b6d00362e2c5bb81151526294c7988fc9a4322b52798c9c712e223bc46181fb06be3f24a3c853512a23cc28a8c1fb118623bc4b889c704462544a3c853528553f260fd835f1f9145061cc8c9902063354a56512f9d322e2a894c0fb245d446e06e8590a18301cc03a877081fb03f49cb4d4b9a960c626d1c1ad1b4541369a785870b16500c24a87949ed32d748608b669df333ac93c8df29a5716e48644cbb97d214ec022904c989b1f7c77c911a8d3f1e0434f4c1d95fe313457d4b49957e2d242dc8b668c27184c2ea952727a926767b48d2a8b6b16d45a44613803202249b943b58fbe0c12094c1290c2617c45f68c1d108a327414a9123071a04a4422899d00fe32ec00d83b52ac5448e22d8453033e47aa5ddcbbb0101184e8918129933a01fc00d83b524e248649488e3f133a01fc3588bbf0252184a891c99d00fe) (ReplayFast.packedGroup 6 0x17ac9af434994ea2d845fb83490bae17b49a7882b1e62574caea85a90a92185462f8d4f09b520ae5c4801b17163f6c279855906021d444158e710c064e1ca2c43499e62466c7ed84f306923a2ca0e519b85d6006c5c58d4f1de658e2775c3071fb63baa7ded4d316f52e4e4d589a3181e323c6f08bc117253bae76f8fbd02aa278c2e9919f002a4be4775514595fe2d9c8878bc0860b193c3f09251060936b63ba86f497ff2ffc15f85cf0ba6151400a4bff82a62ffa669c01b2825332e3aa913c95230f6454891448afb1ad46d645718afa15c489a47c78f8e079c665858d065e124c78347c786621f1c19a42a78f4a1ebc13e82a71335321e06680092bb91a3e24c86bd09ae134c29e868e8f8f1f7c6438f0687fb1f1c78c83fd24051f1e3e38cbf01c20ffc2c786750926466a3e3d20f0f8e4744669520f8b1e1f1e24d87c6a40717dc78c8cbf03ce480c19987df19163c1a901cf1903ce17dc65f858523a219f2900cc5d02023cb42d350e5800e3d3406b4c1198222fd239dc67b0cfe19343a3873b07ca052487251ff951a577a8facb89011a2e0a8f8c64f2b59472614783c6954b0564185480190022a941b28adca367472406b4ef98c9e3b7a693d515067a2c0458288491a4e2c0c57f91b31892271c4b88ef92bc62bea8d9c63914cb345c657865d0ff211f45325137938e578a85ece251ef657ea7e7d2651a113dde2568f7685631a2415886849c6b0de48c9433d8fea0cf48bd8c611f9d388e17781d9212245426e9c01b16a135e6069813697e712b4245908a91cf01146bc433da3e247d43fa834d1f9e0cf43f285bd01f6170c47386c7226e5a4c0228dd306c62fcc6bccda91c4608748108c358342005219ecc350fea2f341a691b31c6a3b6c6bc9201134a26ac4d18caf181e323c9668a6923fe2dac543871119d637a48c68df30c120abc85e885f1502249c6af859d067a24fa8ffc34d0fea30d45e691b314d232bc8f891f51c6a35e42e185bd226e239cb498dd31f2e47fc7c78f91240631645f951b3a36638d67e787f51c6a28748bd4e35869a3f3c2e185b7241e44dc8fa8e350f01483e7e785c30b6e44dc90e91f4a40b054c5e2520396361c2458b52018e3a1c3c5b545438a92150c2e651f18b6e0d323e6c55d09a91e7e3e689a70f3d46ce5b4870916e930d63fa8c34a35758fc716ce2d1af5415600d807f18063d343c88fd5800e035a07ec5ab0b4e040407e8f0897931e043e7425784ae373a341c2e90f9d0d369008b5a841f1c443848e8081f7533c37f835d23561a0c82a91b323e245ec1b38bf306020d347668781041e329cafa80152b7a12e47ea8bc9002203ea107c6ff299e46cc1a691ab0d0641548f8917b06ce2fcc1808ecd0f024ec47e9868320aa47c48bd836717e646cc8d5830106ba10f48c98b970d0646ac8d9905523e245ec1b38bf3041e0d368d9868320aa47c48bd836717e646ac1a68a1399c2284c69252018e122d7a1a6c68323ea0d748d58683236647c48bd905506ce2fcc18085b311ce0d348c983f303d547fe384871f151e461c5ba51f596821c2459e51f1a3565a34a6751b38d06533c82a8dd306da45ec4248d6c91cf2cbc3848b2a8d070d74a678ad911ce2bcc1b6868322f5239e56c91ab299e239c5f9836722f621246b148e7a3560d74a67830111ce45ec8d991f1087a464ca7151f199c251aa8d9d4cf2356239c8bd91b323c251aa8f4c41f08420052226c301089947869d88ce0a36730d4a6791ab0dfe47848d98d251b0a07c4301854d1fa652128f0d1ab020646cea6788e728d645ea107c20f179146ae8d99055226e0dc48bd94cf235654545f94dd39ba62ba28d9d1ab17e6533c56c8abd06d60dc4579917b1092348a8d5d1ab15b20d9455e51aba0aa0d9489bcab70e122aca825c2e700d53f4e356855d0f951df6420877d2095354eb1a81a302b1046e6a9876d02353e2e35a802e9e231aa40174e3b86c63256177895095530bbc1b183db1f16399a282c4b51fa6433c02340d7a26e035c55444c59d8e38ec1cb804681af2c5406b85bf161d0bae32782ea81af46ac06b96b118c2131406b91371e22011c352849909a6135c259868e81af131406b8a1d1639035e26290cf162e3c44562952323662bdc776913715523c4456f836b16421c4c64a84c513da29cc51987f91a9626ec1ec83db10c23eac332865f063a18d406080d7233a07c443985051fa21d4494351b3898a46be1c08a30a26f39142624f11898a49c47884f518ea235aa788cf11244213147a88c0316393d465548b15098a1e847a84f119462131264acc95163a28742624c95a35e44dc56287a11e222c3c2eb84c514622e842c5858706ba0e041c68b17256e02fc23e8adf1dda548c64a90cca26f433c2624f519b6646ca788c56f162a58c458984c50252193cac28d298d622672313c3090c4d337678387e08d23182c66e44c58d2244dc8a684c48d1f1264b2185610cfe01a40f444c5963234a47888b1d226e1a3c591875b23c2011c83f84990d7a131442284d7163648c459085510e063d428f0c93b226d3c4678891369a530e5c7bc9136922734a448991d18c9a020289bc68f226d46de95985a6a26f318458c9137235d46ce2dc8b10a35f2c848d5c0d9162546a65d180e71ab542e60e990b9183142663039098a3373c1c199519789d2))))) (q (q (q (ReplayFast.packedGroup 6 0x110e1828adb06da2e3a192c35d0036110c64b81e703ca2fb41828adb054e2e3c1b383711aee19bc7d18b0d157e487c192851f0cee19245dd4c97a7e60cd490f969e8887006c2218b8f2b360c12221c18300361f8c22181e703ca2fb40358adb0a46147c15383711aee2afc64b867688871f8c0c1835d0cae006c7ef832d0fbe5a7c37f8cbf0e8e110a7efc7e3243e5a7c324802f27f219fa7d1c01b26f219be1ae832f066a0c040f28b0d06ce2b6a334c01b061e0dbc1b69519157e2b6c3348499166d19a633787e300360a9c47386689edf006c2f68b67166e3dbc324807f210d3dbe3378ef3803617b459b8b670d6e0c148434e1faaae43442e94d778d4600ba61ad2b926dd2fee0a98bfa95231abc017497386022fba401c4cf09ae12d4017463b8602522a153cb8f16ce214c1538b8f20b62d9a153c56f171635dc61a89a3179e26ac75589a51a3232bc68b8b910e262e3c5b38a9f14322bd4264915d054e2b6c86691a106da18ec54885891edd13261ed85e110050a9e10c8b910e2632bc57a89d716462d6468b8b8f153e28642e18abf008a0e5450d8b0d2a32387c0758e7f03e213245c287f91f2e496c2ef862f054d132632b84c916fa193c4b98bbf0d6a342a264c6570d0200bc2644e1f808a2d6462e8137005e2fcc0694c35971e2d9c3f285bd0b86457459b8abf2d262bd4aaa836d1b52040c5d58adb0962011470f910d186935de5c88b73088654cca37864b1aed3b8620c956d09d64d6a221cb8f16ce110c4294e919f4606ba221cb5916e63bcc7488ee1088617ac2c34ee19d222e2c5c88b8f1b761fe46a386310cfe26ec4de86351dc22df47138d031d56161c3f286870f4e4d3c10f81e315b5110e7488b91171e2e2c05b874b0ff236ec2218ed1052a26ec4de8b7d0cce18d47138d031d561f9434387a706ba07c410f8f9d93662b6a779cb731d22175c2c382cc9dd7071c1a885cc991332243d74ee18c92192c3334e91971e2d9c24c88529b771a9c0174d778dfe18c46a3802f16b134a632580b72d3d325e32680d085fb0bf448a4185830a060477084f301792906afa964106a91ed6069858c8f6334a4591469583c601ac0a590308a870df4886835514c247a42a185ae8b431c746dd85a086570c1429795910d6201fc19583f7108a1ed42dacf9d046514bea3890e512763fe227ac64b09e914ae6188b4089eb19e451286770f621bea182cc61060a1af426284f5108a35da27ac3050d7a3184262864b0b6a19e40e68677091a125c5e18adb17220b3434a8af5144a14ac55f836b0a5e035c7a684f48a572f0c2958b588d2b0c1463084c50c961af42da8677091a33722dac30518c2290426243058d2a3184262830526e22e42182c30515ea1a5463084c5171616d45be8adb16e607643898ce717f22d644de89d701ae136ca2d4b4986161f8234ac3050d2916d6358901f0b691a5634a952a8b6b318455f85b517162b6c1828af506d62dcc5c88f5501ae131432786b1235e1a6634c87e1095e0c2a182c305169249c46018c9696930c149388b489c370c0495f8f06860b3a445b98eeb1bf631845c58b910e2613141c68b7d0c6e2d641828e1b14ca25c270dc6370d124a3424f87510b56401470d4e9196fa2b6c0fd8e909dd73bac5a44e919d222c32775d16907562d62748cc611de61312745cc5329ee4d3a3e3c0df0f8d16d606c8b58860b01fc1828c030b6934a67318af4989742444b8454781a6162a27ac6f50df6151c27a49f7878610ac21480148a571f8c03f8f4d24e2433c29544c5898a38bc56d44c58b6a2bd45c28b8b13ee26ec71388611d422dcc5e18b8b229a24ec586917329da13145be4bc392763d6a2dac9f7137a25fc75589bb10c22e145c588390b6a2dcc380913d1dd62e447f7838d16ce1e942a98bc30ade0aea2dace911eb61af47178adb13ee26ec7138b85171616d45be94ed18f22c322dacb371d222afc3248d290b6927de4fb8b371d16312c7adcec7071a0e5c023868e98972e145c589f71dd62e443818b67166e2a7c50c883916e638545ac85d70bc2177c7178adb0b0e11f47f289651a2e25e44c88c3d18864164b0c87a509b221ec02b855311a624cc26f800d18960e7caec4e8b927627dc59b8b851dd62e445b987451c2a2d642eb8c5f8b0e004480f4bf78d7a12643f7812f0b1906ee422838d07ee114c22d819f23f606ea4fbcb5916ce2e145c59253242920e674590cf1d1646bc5fb8dc50fea480c74589f718be1d4490d801b170a2c3490e8a3127ca407c1c6874510864494a9588391fbe26ec7ad521d803645a290dce8b13ee2d6441f90509b8b27dc6e29215803604a45c84dc593ee317c5ac8dc516ad484e040832ea41f1f7c32880811469480e7458c5f24060e64282520398be1fba745cbf713ee199c00d8b4f17ee27dc333801b1d152fde89789f7902e27dc53a910f17ee317c21f89f71e6214124fbcc5f203e1d544fb8b5e9b67194404049f7902e3d1c3aa843f2406011c6d989f69fbf4144518844103da4134a3182110d361f7c7ef520398be34428cdcb530eaa2d42891cf19243e0a548914eeb82522d626e9cdd30cce006c77546678cce2df2775cb4f1d171d4c5a84dd3887e44ba62fc6b1087e44bc358843f18be374c5c24c5f8d6210fc3a98d9490572dec5c4875317050d261a484db9dd6) (ReplayFast.packedGroup 6 0x143c1dd86572bca44646ed94e716c229d450685e116a621ec42e834911a6228c5838f2508120d84b318c5b2162214a1ddccaf07a61ff44eb850f0dfe05a42b784c51a320bc41dd89fd16b62d847c3898d000a2d7c35f864b28fd0eee31383bb195e0f4c40b87fd0bc2131447e8b6914022db4a688f87131a32dc002889d1196353c1e9839f160239cc7928409139245e4b318e2b25ba07fc100825e8c4f3824688800482d3346465783d305e20c3c5dd807f0c4e05a44f38b5b0c92275c37f969f039a0c7c49d8c1482d332bcaf28c97109232bcaf28c970cae2eec03f83d30fea05a43278d48992f1fd44c08e6282d30bc41e98d19177601fc3138caf2bca05a432b83d30fea0e7c4eb8d490dfe1dd48a74627977601fc40b8caf07a61fd41cf8b2913ae1bfc31386572bca3524598864f0eea2124355914e8c4f32bc1e987fd0bae275c37f8f970bbe27c403f84c51a320bc4187839f16561a943248679039a3a1c18f835d24da21245989529131a2e8c414885d1126189c05080cd06c22be20b4c6ab0d6629d40b48ad4977732bc3fa8a791cc5242e3278dac90a709dc3d8c07302851e7e0ef81c10e26294ca308b428cdf34cc54144c5898a2a5c68c879f109219bc62d887514ce07647808a868f3f32bc549879f14de2a4c2628a971a3232bc1e989d71f0e1bfc3898a8f150e192c3d88c5b039a5a7c53f47b186be0d845338a7114c51e7e1e989d70ffa3e1c53f86ff0e26175c54791a9150d19be3378a9f0d6f21d4002466fa1d221d4531836b14cd131668c83d305e21adc05f831b06de298c33784c514ee32bc4eb87fd0dfe0cf42eb8a7f1746034a35bc4c514ee32bc8b8466f8fc6131453b8d19195e0f4c178839f14fe313c4eb87fd0dfe175c0028f110b1619a605f831f039a5a7c33f864b281913166578e630bb62a0a0e0c6590381110e00d8a3e8737118c773439180360c96717830484cb122c546858c81d33f6c040408f803609940478de30609023e047832500362e3c1c88b9104ca03a42eb8b67088613149a781e30cfe1614a078af51cce0f4c1cd8b22898b006c429408f803651bc00d83251722175c0748b8f08861f944d28caf0ffa0f341c88265269e0e6ca958301011d0e6e1c885eb00360c941538265073652cc326815488870c9400d82a716ce2e3c3a385ef10a50e4600d832507221a9435182a6864b099400d83250722192470986a91dbe54aa192cbed0be6006c3348ef303ce078c14582970fbe1934a9581550791099600d8b0d064a2df41c88265172217b45f685f30cd23bcc03f81e703c61f7c3268b8f15ea2b6c17795212a56100c0aa91648723006c0178bbb06090996192801b04ca192c1c883051fee01fc2628747269e078c24c8efa8723006c0748b8f0fca26941c8934f08850e4665785d70fea006c132864b0ffa0f34a1280e9064a2df45c28391171e19343ef8b0d00d20194300808f15ea1ec4177815522ca0f2415f84032a360a243cf952108823e72047c1e7011e19fa1c8cb8f171633dc618426584ca006c19283910cde01fc262934f016e078cb4f466f8036131e3fa82a68723006c3fa8305054d099600d832504ca2e3c1c88af52d4e19ba1c8c01b064a09941c88b8e84cb006c182826500fd0e46187801b19a62cdc132839b2a5509969a785ef04c90c96324801b064a1adc263839106091ade7b78dc8898f006c5c78b670c920a9c35196a7269e214a192c01b0d6e242c5c78325157e131c83a490b90ea0c12263c6b70d4619249a785ef188e078c26346b780360c9435b85ed1eb60a9a35bc01b064a441a341d1c500290c9600d8325060a2e3c3418b672d020a9a341c325098f006c1828d77171e19245b3952b10a60e6e9a785ef1da20f8c62384930516055418583c8864b192400d86a9064a17b49a785ef0736078c62382a68887006ca37432580363914a3740e980360c9457a844301d22c34a8c8361171e29c455f40e9864a006c57a844301d208b63548309230103a62638325045a060c1ae86b7180a03a49dc91b523d1131e116818300360c9457a844306ba0c9c35b80e923d20c9400d8af508860c9c35b835d045a060c0748683098d1ade00d832515ea110c5dd822d03064d3c2c281e30d6e1d1c33f40e981d20064ade80e706a91a0e00d832515ea110c5dd822d030614fc35b87470d051ade00d832515ea110c5dd890b0d6d2eee35f802e9217006c2f885eb00fe0a9a35bc22d0306006c1928af5088601ac0f186691bc60a9a334cf6f197e19fa263c22d0112105ca7a801b064a2bd422183270306175404c851509e214ec03582e303c6242c2628b8f06de131a116c01b064a2bd4221822d016e19a45c78875098919a611686ff00360c9457a835d2a320dbc55f86690fbe1934ade80bd06aa4e1409e814b08062c8c65f93df172119a600d86690cdf4d3ca36466980360c9457a84430fc63c4435b86691da108b600d832515ea110c2eb822d2d3e078c5f6934f172219bc5c78f110cd219da337c01b166e5a7c0e68af500fe3d3406b810507a61ec44dd8fab1cb60e6c55f422d80360c9457a844306ba08b47bc8b8e845b193432487df00360c9457a835d0fc654641b7802f157e35f405e835506ae052c116867f1ede19a2116c01b064a2bd4221835d03c608b41188bed00d604c415384451e3d)) (q (ReplayFast.packedGroup 6 0x6fca1a416f860a04746578a8116cd05a605288fd2cc606fc0a1411d82de029447e8caf07a61ff40b4811d2cc606fc0c88219060a46fa0c8ccaf13ae0f4c3fe850f014a008c26282f10382050c49f411d814a008c65789d707a61ff42878285098a04740b7816910ba23e444981151a320bc4204919903820dcc18d893f0af2063a0b4c1690bc22d8a0b7c11d014a07340b48d19195e0f4c18787fd02de06442f08a55233240741748b4b152249fa0c8ccaf13ae0f4c3fe850f014a0a1401184c511fa0bc442e88a3000a08640e0893f028600240df87b1074d050e0528caf13ae0a141e987fd0a1e1314011887b11a621dc459885d114623f417881df1bb65834056814300e6064460a416f8bb22d842ec919916a60e7c182830f268232bc4eb83d30ffa143c2eb80a5050a1bfc08e81150046131447e8d1905e2279c7cb885d10ee21ec43981c1112622cc469893f02de195c0e98ddb29ce1e7c6438ba32b62039c081854282df22cc14281df001200347e48884823b17640b4811d170e2ae42e0816e823b047413d8aaf075b170c5a5427b823a001465783d30ffa275c37f80a5039a09ec2528853075909ee08e8caf07a61ff413d83ad094b176c2e08ab0875b05bc555427b995e275c19e86cd023a0f4c3fe850f014a0a1401184c511fa3464178856f04f6547418d8a5510ba21ec44988d302de321a13dc56f195e275c37f83d30ffa175c19e8ba3023a001428780a5050a008c26282f101ce02840b78a2315622acc7cb81d30cb221dc42a893f0ad22ab4ae9854282df32bc4eb83d30ffa143c05282850046131468c82f106de3e342e1894c823b32bc0b487f513ae0f4c3fe850f0bae029414286ff0046073418284c511fa0bc455d8b5516c604744f38f97166621ec469923315ae070449f816f161242fc5b7917b03a6376c5d1960d0142216a0b7c0a5004632bc4eb83d30ffa143c14284c510ba228c0b488fd061e0e7c79280ad028645e47538626823b35dc5488e9d16dd029668c82f107a60c7c01085d9098a23f465789d70ffa143c0b7811d0cae1294052885d0e42228c49f86d11001029668c82f107a60c7c65787fd0afe346417883d3063e23f465789d704f60eb4052918903221ff40b78e870cd20dbc83d466982d22ccc3348caf13ae1bfc08e81690e222e0442bc64b2829129668c82f107a60c7c65787fd02de175c4eb80bf1d0e05a426288fd0af2029c42b827b23120eb40c88143114222442524857814e15e40b785d70a1e02fc010885d11261296066836f1901047668c82f107a60c7c65787fd02de275c28786ff0cd20084743830502d2131447e833d0d9a04742bc80a710ae03341b7836106d6295c5c78b6f16122b5c88c8ecb10f62de4469885b07524ffcb069067001a070c3b688730fae25344458a69094a2724713868c90b7217445185d7027a050c5aa81891746173c8cf8351002a574c8864857995e0f4c3fe89d70a1e0c1426288fd05e22234449889d10ba446413d918916e61ec61d6840d0285047668c82f107a60c7c65787fd02de275c28780211d0e05a4262893f023a0dbc0608a5716de467449b411d85e224fc65789d7067a1b3468c83d3063e1ff40b7850f0cd2008474385d9060a05a426288fd061e1ec45b78a4716e61c841b6950704f6462480e8ecb075a2da405286430c82215c42d88a311a604723d8ccaf07a61ff40b789d70a1e008426288fd05e2446460c885d10f6228c44988d3190e1ec4b0646698bb20f4c68c82f1063e32bc3fa87fd0bae02fc2c589808bb30c1418791d70bb2266465789d70e260f4c3fe898d1f0e23f446745d9873e0c3c6578169060a275c37f871307a61ff42eb85d90ade34641788b5516de529478886691901176665784c502d226bc508830516661764465889d19ea2e3c1e987fd13ae23f468c82f1233222d418f857901861ec449f811d075126be657830513ae1c4c4c683d31f0e1ff447e8999192e2cdc8cc88cf916a059c9ff8bbb037e26bc46748b5804632bc4eb871307a61ff4287898d1f0e131447e82f110ba21ec0e088a3116a234c49f81df177602b462d4c979332008c65789d70e260f4c3fe850f131a3e1c26288fd1a320bc467a85d910f6227446588b517761ec418d836d03be002462dc1bf2c251ec66578cf507a61ff44eb88fd05e215e4061893f028606443d84999995e0f4c18287f50f421ff42eb89d70a1e1bfc4c68f87098a23f468c82f1061e0e7c743831f06ba0db41b7802102de407442e887b10ee228c44988d3190e15e4061893f0f62100c08e8a5f29762d64a8c8ba301ce3ca48788b7c823b102c206811d13311ec6b318d1d0f62047260ac2772cc52eee1e982f107524ffc1558276977318dc59e48e994ae28445dc48538d7642fa182c7f5003632bc1e987fd14f205a45aa85d716960c141ae836306de2bf4557842311d216dc59c4305803632bc1e987fd1a320bc4429831a82d305a41828caf13ae2eec7858fc283830a149d481c082d32eec0b48b58977705a41c84a75a4fa368a3c6c82f24de1e342a748538fea3ae453c43059a320f4c17881692d620c144e7835d063602fc00d8caf0fea1ff42eb858b14f120061d383ad0322438235bc30f10022b0c1b08aa282d31adc0b4462786c20eeeadb8fe282d305a426288fd1a3232bc1e989d70ffa) (q (ReplayFast.packedGroup 6 0xc04537830314e6012c038804d00de0124036808f1412025404b86ab18062a4c41c87030f56263c6478bc1107e2a7a355c4c5009601c4026806f009201b40478a09152e1aac4008a928dcb346cb2b8a968d57089410c86ad1c35131611284c50de22a5a262c36d06ce29ac1808a6e844b012c038804d00de0124036808f1412025404b84c5039a38447408639044a2a4c380865f04d7345c1354225844a2a6c6cf8a7e844b012c026806d00de01c40248e111d021aac54b84c5039a023c50480950122496c4b2896d191e0cfc876822506ba0d9c0f88a6f06a61b942018423153e00ac9aa8a928d57023c025804d00da01bc03880491c223a0426281cd0d56012c038804d00de01240368a09012a025c87688c3118a345c4c9925b153638fc54988390e021ea2355c04b00e20134037804900da023c5048e111d0213140e68095012e35a43558a9310721c043d4899310c2496c3938a9a8dcf35a487646e5812a0244876822506ba0d9c0f88a6f23d20d4a262c04b00e20134037804900da023c50486e514d61b9c54b87cb1536214c2628a8690a70db40ec92291a5e43b2262c04b00e20134037804900da023c50486e7152e1b94535836d0f962a6c4008a930c921a8c62390a11b421bfc04786e7152e1b94535836d0f962a6c3f289a5098a29cc73485d714fe053470f4801812a025c381860e8f971b9c54b86e514d60db43d88a93009601c4026806f009201b40478a091c221e7a3d8c36d009601c4026806f009201b48428e8103b215fa3cfc07100de01b4026804900963a047a48d2f1d411b9e3738a9b011e1c9e0948a7e8dcf023c3728a6b009601c4026806f009201b450486e7143a023c0258071009a01bc024806d1412025404b8a9310721eac4c988611d42384454346f186ba28c2373c07100de01b402680490dfe083c3248a508dcb15cc54b86d1871a28c233ad271152d19a6324803c894b0cf4734408f894a023cac88a970ae72a0c2de85c30b6e29dc2b98a628cb342840e6857e8bd3025404b857f0fca07344d586791d56230204ec817189d023e04e8a9b012a01c4037806d009a012404b804b0bd22a4c0478e810e261ebc04e8a9b14d6012c026806d00de01c4024808f1d020764252864f012a02444c98991118a13147a4822514e60d741af81f114de47b48f4955c8c1f32243f2408f811e12943278679016e29fa2f4c08f0bd2437454345e98bd229ac252864f04323afc7cc8211013a2a6c2528ebf03e219a446184c51df229ca2f4c77514d6027454d84a50c9e01c4037806d009a0124025860f1d0219d432c86d10bd219a2368c8c3098a29cc1f28be68ceb012c026806d00de01c402484a50c1e3a0404e8a9b218a3afc61f847503e20c2c3348a73014a230a32cc04b009a01b403780710092183c740877514d6027454d864f0cb207c433488c3098a29cc1e486f51f42053453f466983b2025404882248cb3129475f408f8432023c0f6460f8e4a242a047ca6b0432289404784a50c9e4252047c675013a2a6c327821914fe006c0478bdb16920014539457f8fca320c876409d813a150e2a18a96813b193c04e836706da29bc7718a6a813b15fc54984a50c9e025404887e513563aac6638fb7013a08a22bfc4a5108e15fa2f4c1f11d7d15fe32787750e4e1bcc3e58511193a26da2a1c0d914fd129625285430af32a0c1b8836d14c629ac2de85b714ee15ceb498a7a894b12942a1c6b1152d12963f289ab198e1a9c10c80950122054411481f1094a2fbc783854314f616cc53b854b891616322a1c64f0a85129604a8091045207c4353821902a2193c5f78f07094a29ec2a1c4bb0d42169c74b85aa898f037c53b44a58b6616ec53b80df14c510d67dd82d0820b2e44a7c834a811f0c945c794d5064a2e3c082808f1746151ca364407864a4572202c64b0869069605285e882d302042c5408f834a05a404741c1860248e20b4c3251dd1023e0c8934f04e617ac0478b73064a06942eb810502d22c8c5be802f094a2b6c00381c1161a0c041ba8cdb146a130c04041c1864a2e3c50c8a5f153e0bdc1b381fb2a42070473394171e2a1014203871d07ae14dc5f144a585ce12949bc838903c218ecb1389b8894b0c945c78af507a6399ca8c836f157e239c8ae43b19e0e13e2182c64f238509ee19282a6820b0c943fa8105054e0c945c78fa10bde51b2082c0b716e61bfc0b48b23064a2e3c0d28fa104f62bd408280a513ae26944dd89b50fca2184774836f16fa2afc31b92b1122a11f42b9911b166d09ee0d2827b064a152c5c7427b9b2e3e820d2c325098d05a61928b8f0fea05a437f81a5060e0c0c185951909e607042eb85d3029a3e8415341c1864a39a45c741a582d2069432986e50dce055479385d2834b0c943fa81a504d2106479b877b054d06960b487f5064a06949ad8729054d06961928b8f08364edc27881a514521bf41d883bf17fe4d3c2a541a582d20c943fa81a5054d05a60b4819082df13c40b791cf0029064659b832528f905a60b4865302aa05bc6299319269e4dac307416f8ca605543ef86f109d64dac1e4416982d23b8474584eb09e24dac5fd801482d30c2c2798e8a8287192c05b8dbb1a8d02961878305000e05bc10c80a50046131447e8caf07a60bc44eb87fd050a143c42e81c1114624fc0b481430012) (ReplayFast.packedGroup 6 0x32ca04bc08f14ce1abc1748ee5218a1dd4327820f0416258c9b5806b150616dc53d910927460c2c0a4841b036a4b8c7484095823e012c026806d00de01c402480931d021f944d18bcf1356303c7558095012e0bfc3d787510dfe1c043898a8f1536027454584c5023e10ec537820f03e22a7c79a8a7307ce1d4432785730de91316107808f14ce082c0f8843b14de047c2628403204e107453944c5841e20d49f384c6813b012c026806d00de01c402480931d020bfc3a8820f03e210ec3408d39153e546c6174093841e10ec08f8093152602742628579151e192c3f289ab1d563edc3a88e5d0de915e60498a9300da01bc025807100920134262909f041e07c404a80970ea6283c5ee44c5813a18c453b84c50afe15e453d457f896a480204ec6ff01262a4c08f8095012e183a049ca83011e299c35d807100de01b402680930092025c025809d10822a7c2de85b714ee29ec4b08499260e4f945d0858d1412193484f85d72bfa1d946548954813b2a0c04e87470b7a404453b409d9506023c53382e90b6e29ec35d820f134e48dc8409257013a4a84b29420f811e299c1078a8b150616dc53d8c65272219443a882ff15261e049718c5c8af316cc9f28a7685ff047c17f457384ce52bc78c8812841f047c04a80970ae62a4c3f289ab1d56083a2b9c573150513d617484f48aef1b040f2832d0fbe36247834573811e299c17485c314c613d61ca92f0894b0524035443b8876039c2b984a5150616dc3ae8a7a894b298c2e08a770916398221dca83011e299c2db8a7b2ca607b608193490b5636a42a491e882a30794112411f95060d740478a670ae629ac1b7836314c629bc2db85bd14f629dc0818bab008a12b46bc409d94c229fa048ceb501cd023e04e8a970af213d4531809d152e023c2dd8a7a811f313c036806f009601c4024804d011e427c2528765151e1d4404a8091013a2a5c21d81ed15361f944d58cc7045207ec53781f10432047c1ba8a6b02a20694392864b14e60c1c20b8f370de64f1c1ad95d304d213bc00a411f89ea298c036806f009601c4024804d011e427c04a8091013a2a5c21d81ed15361f944d58cc7045207ec53781f1135a226c2bf81cd012615c453981a514d60c041a9835701d6047c05f86ee8ae30c1c9b144f580da01bc025807100920134047909f012a024404e8a97087607b454d87e51356331c11481fb14de07c41bf84f514f6349450d8a6b034a29ca27acc4f013a2a5c3f289a3191e19bc036806f009601c4024804d011e427c04a8091013a2a5c3f289ab198e08a40fd8a6f03e2100c9ee84c7898e29ea252c09d152e1294263c5b7150513162e08a62894b29ec036806f009601c4024804d011e427c04a8091013a2a5c62787e51356331c11481fb14de341430195428877313c036806f009601c4024804d011e427c04e8a9715261d6c17fd15f1f6d07b6541809d152e21940f68a6b07ee01b4037804b00e20124026808f213e0254048809d152e08a40fd8a6f060243b40e6832d06f2594a112c30107ee522a0f6c219061e07b44d58cc702a2211c6278219000a29cc17f8a7e83db44cc04ecc4f013a2a6c10c881703da2a1c297805d14fd07b6036806f009601c4024804d011e427c04e8a9b1c7e2a4c3ad8fb7131e323c4c98e2710c2086431b8d391c6207c453781ed14d6001471b8a730dfe3b0a0f6c9952515027611288c503da3184549806d00de012c0388049009a023c84f809d153e09ae4ac8ec7150d07b60f68a6b00da01bc025807100920134047909f012a02441ae837b045207ec537422598c22a4c036806f009601c4024804d011e427c04a80971326083e3d6875b189d07b66308a93041e2a1c35e8225039a09ac4c988c503da4534537426b9526025404b87af0f5a1bfc8888838844b3184549820f150e1af4187806d00de012c0388049009a023c84f8219012a025c37388c513261ebc3d686ff10721d6c54f801b09e9083e036806f009601c4024804d011e427c04a809703b21c4c1358ce683db01b4037804b00e20124026808f213e0254048835f0875023e1078a6b009601c4026806f009201b40478a090432129454b84c7152608947408853153607b43d84225898e2a4c351820f14d6129454b84c5044a1f7c10c85710e6e2a6c0d2857f14e6073476f830b180e36822b8c4c71526129454b84c50cb1131e1078a6b094a2a5c26282250fbe012c038804d00de0124036808f14121e7c35385e8894b083c53584c5044a1f7c0258071009a01bc024806d011e282450e8a9310721e7c35284a5133a29ea252c09518da20fc4228a9f15362a0c3818d86841f1aac33a86ab071608941808a6f060629cc262804b00e20134037804900da023c5048219041e2a6c1fb86e50806102454f8ebd107645ba107c6ab011e089426282ed009601c4026806f009201b450488010afe1f9454981cd134a345c657857121423a0410784a50c7219746ed893f079a15dc26383348ae31f944d28caf00e201bc036804d0092012c37f8e690ff60f3419a80df01b629dc3a38e810c7215c2372c095012e0fdc372880d0dfe415c3078a928dcb20ec4238a9f15261d5437846ab844a0c04537830314e6012c038804d00de0124036808f14121b943558a9b1076211c54f8a930eaa1024378c02b1cf63eda355c6e5044a)))) (q (q (ReplayFast.packedGroup 6 0x5a4c2dd83f7066200dc1c588130486363c19680db0bf601a428f85150646183e068864d03d50c8e2cb83230bd312b4068432388f60342121c7e30fbe0bb41818f0728ca12b43f285ab134603ac0808bcf068a18940f890072cd659745a58243064509ae1fb87b704d635ca2ddc3f7071620ec0578233101a06e413545978a962e722bcc0d1065d0ad615a8e8e8a97037c21d8c3b26f1150e1fb8fad23164cca057c847015e4ccc11944c788063092262c3a7075e05948bc444388323ccc15a84508877083ca3d433188760cc42eb924118110cc657f843b161600dc73383cd08860cc221dcaff0876110e107914288770fdc198c43b15fd0bfe65f89e8806f00dc1b38aff05fe0cc421dd47b22850cc6198803706ce55fa198c03706ce0fcc7268afc85ff00dc1b3820f2afd00de07c8037159a03e410790c684d7116c14a87b6841f3c1c06f854a806f03e401b94b481fb19348368ad5091a2b0c8308adb1782430c3ad8ad315a21cbc3e0403781f20e2c06f947b06620a5c7268aca806300dc52b8031041e28ea018ca4301fa09ac01b8a570062292c2e18a232d260bfc81a902c84d700dc52b80fd0062292c22189a3179e290c1358a3b0b86288cb4990350875110e01b84c6870b165c00a42ff806e295c0188a4b0b6e031c51d426b806e09aa0f7c4b50d6a0df447193bd0f8506d61be8ba882df3b343c0939481fb28dc01b85e914ad031e35a84b501f900de01b8a3b148600c452586b1203e07ba01bc0311496414426287a10062292c01ac6b1006739142824031836a28ec17f8443006a00dc01886350c7e18dc5278a47018e150c34587510066297c3ad8f0114a500ce417882d297a3892018c2ff08864b344b889771a2e0cfc2a180310066289c0b78fcb06d641f4511403380624b344bb8ef105fe00cc1ae83851c3100ce17f84430fd900c617f844314563d2c17f8a2b259a25dc2218a270062348c517403188860bfc6b18a231de20cfc01a803100660d941a2822705ee07342dd454392ee3bc419f82ff088600d401880330a8628ac7008a270af2089c0e68d23145e0d1417b85bb9b6a035a2bcc4431ada0bfa2a1c9771de20bfc22187ed06ba0e0470c42ff94ae0bfc2a1457387c20c0c6d294eb1c490bfe2b98a2f05fe294c2bc836306ce0da45158a2701f2288a17fc573145e0bfc51183690b750bfe2b98a2f14860bfc1b18367145603e451342ff806a00dc78a8a470fca16f44d58a37181e1ae44b082fe8ae715cc0da8a3b0c1e290c2de8a371756126425687b48c1f291c2b981b51476183c1ae8bab095a12c407391e92119183e01b80351e2915ce51185c31485110e2b98a2b0886295c0da8a3b148616f42e18a372d26288a2bbc3890aee1aec0f293790e723e922f4c5bd148516ee01a80330fca26ac4d18c0f179e4cec96645b3893247442c645738a86110c52b857306de0d8c1b68a23145e289c0da8a3b03db2eac0f684ad01cd15ce2218a57006a00dc78a85b3148e294c4238a5b0ae626944d589a3023a303c5e78a331a1238641838d5b149d16ce2218a570af300d401b875b21121f922b9c443098f1f9452b4443888613164248a528887110c52f84c7148e256426245438886297a263c681109228fc5e1807e898b211452d41b5836a28fa21dce1914550d1e85f81e31e310bfe6848a4e836b06d4135ca57041f16dc52141ef8b72288a0dac01b14be290c2dc8a232d1a0e6406c8a531d8e296c4ac8a4682df05bc5298a47144e3f2c71b836b0e26288ca658a5a82df1b145138fcb06d621248a441458c9a1ed208fc2f92d590276180820d274a0ddc9ce92811e420cba04bc76511ea119c7424095a08a2b9a049c267029e0514274806a811f1e846cf806e80e31b1c91b406f96a638fc5aa406d836e4b6c411404d9cc60f4c4dd8fab1cb5012e0f790370de9012662780971536023c5338093152e0e5c0248875152501260498a9700da01bc02580710092013404a826b213d025e0498542812b023c5338093152e2f940478a6701260e5c54b4093841e023c53381f1023e012c026806d00de01c402487e51356303c04b8a09189e37a4545820b13462f3c04e8c8f087629bc049840306820d1c40f82ef01d6180c53584c71e0a16ba049c08f14ce0254549811f0fca0ba44d18bcf013a024c54d884707ce345422b4093841e023c53381f1023e012c026806d00de01c402480931d021f944d58c0f012e28246278de91516082c4d289a3179e0254549809d191e25ec657816f0ea21dfc3c0881b187a377c30184d9184629fa0b7c04b009a01b403780710092024c7408e150bae023c53386af041e082c53f8a830b6e29ec8848a6117f9027610781f1087629bc08f809c812f047c3f289a3179e083c0f8843b14de025c04eca731e6a313a04bc20f012e10eca8d8095152605bc04e8a9a82df0f9c4db409d80960134036806f00e201240498e81023e083c0f88097213e505c3a8843b042e021c72e8095152602749b587290df205bc53f409d80960134036806f00e201240498e81023e083c0f88097213e505c3a8843b0c6e397404a8a930fca26946578d17078e0f0c67c87df05da0c2c37f87291f421cac37e893f08e21e547ff91550b1e29da04bc0951526047c3f289a3179e083c0f8843b14de047c04b8a731e6a409c54f84031082) (ReplayFast.packedGroup 6 0x194497140378b2e5a4c01b80af01ea01ec1e68a791cce2d5a03dc597071603f403d84ad02b504ae0db8101027101ee1c580fd066a01ec2cb85ab024604ac0adcf07065904ae24484cf0a223bd207ec07b00d202bc2cb9693066200dc07c838b03d615fc24b812b095a193423d906d0a2213a426787e5134a268c6578c8f179e056c19785ab24f60bb4075818b1d1a0d1447681fb01f9056e09185aa82573c1c2bc40db908242d41c2407b81ea165c095815b00f6036c0c881b70c4a113c810419180f6165c2d580db00f6165c07a812b02b602bcb4985f901f20e2c0808625204214fc2a68123099a0cd40c8806b03d6061c246963483230e2c19a80f50b2e5a4c198803701f2019414893350516354c22887cf04860f24a4640db80f6169c2cb407b8b2e03d4095815b015e1f8c25684b100f60e2c31285a5036e06b409a845508a2036c825884a82b70e2c0ae8e250c3a10940c881b900d60b642298841036212b42d28f07176a056c0688f07017906c62d581271b4d064671284250c3603e41c5845508a2210416c856100d6036c09a83350b4a13340f5848d07d505767b6807a825703d42cb8331006e03e41c587e3025606e40db806b02ba06442d3821509620e120c8c1b900d603e41c587e30c36389416c842508a6210441287e50ac2268c5e78191096a12b426086cb1e0e06c20c8c2d9071606e43f181910b560a2c14c81e701d6049c6a982c92c52133c5e281f108fa2ec41a282f7299905760db80f5015e165c01b80f907161f8c3f289a3191e0574153884b042a180c312881f0962100c0c8829108a50856a328323096a130436581b1acce0fc20aec1b701ea165c2c98331006e03e41c581150d5a1ae4173815d08a6085431280150646106424f81b0842b12c4191819105321f420aec2e70d5a00dc2cb87e51346323c4d58c0f01ea06dc19880f9071604543df84450f72057419186030c4a15140c8828b0df208547999230842b3f8c5ac419187760cd20bacd530b5505763dc86b90d5a164c24f84b1036200541318215059104ae2cb838b0b5a03d405785972d2600dc07c87e51346323c2d385f907161f8c301812b1c4a1874212845508a205d441282d9271601ac06d8187275e1b2c8ba815d07d504ae09584c702eb11543e4845082571f8c153884b0942207a07ac597015e006c09580f526f20bfc2dd9693066200dc1c583eb0b8a005416682ed28ca16ac301817501d60b842288403068638ac4e4881f03210b361c5812b01ea4de42cb80af05fe16ec1f585c5002a110cb4980370bd2180c0ba82e108a2100c16382cd08f34e0403542cd8036019495c85591542174c5f4847907e21f944d289a3195e323c40f82cc8bd316ec9bc838b065e4feca7a93148b8b5a4c3089465186a4fea2ddc10119490b365e682cd1dfd0bfe2cb838b0b5903d609580af0fc6006c2cb80f9071601a407a884b02ea1edc1f082ff0b5b12b41f5c0d12c5204d217fc0670b5a55e495a8ed281eb01a42cb838b0fc603d42af83eb07c20c0c5fd844305fe2984266851f2b3d0fae07c85970fc603d41f58539896a287cb1485aa87d7157c3f180f50b2e0cc401b80f907160fac09a8539177a133229cc067256a144c28f85d287d7157c3f180f50036164c08a83eb0362127c26685130a3e57421f5c06900ce1d1c83684970c1e19fa0d8c04900621f944d289ab1346303c6478bcf1bc206c417b8bc11fc6102405489510a72002472f41b196322c5c7608ac48153012401888fd05ee2f047f1840918fa474c4a885391cbe01e405580a911a624fc79283af04f244ea095c0af0fc6165c0d883eb095a03442cb84ad1e0e0e2ca9681b70b2e12c400a82e1095a3c1c3f180f5025606e4b4980370716157c2dd86030b52049c40185130a3e29322ddc32f0036112c7c287510c2d0fae07a812b07d6157c26a844f824e16aa1f5c1b92d2618042d58127256a58a480984d2877704842d54323a8ca16b4090832e825706dc17f812b14c2169a095c30307c20e2c20c82bf1e66098c13483eb065e05542af812b1c2e4ff217fc30307c212b4258801502aa0afa0d8c59702ea169c2cb8175095a01ea0bac59714c2180c00d80af0fc6212cb498331006e0e2c0ba81b107c20c0ca7541b18fc6006c15385ab031603ac1dd4175815e1f8c42582a70b2e00dc1c584b5095a3c1c0ba8cff2c5505d61f094ea815f165c198803701f20e2c3f183f7015e006c6cf81b1037206dc0ba812b02423174017832328ca36142d6832d002a127c8b682ff042a11142278eb11e6617ea191c5e91b4d05d66cf83f70fea0cd46c782ff1e0e51947588f1317b605d20d8cd9f0fea165c07c838b0fc60c8c6c7946502ea06c42f985428647165c07c87e301b606c47b680d08363367c1fb87f5071605d453085431796110c5f685c505b2510c22840af87ee165cb4980f9015e03e42cb96930b760cc401b824306460fdc2cb80f907161f8c6c7832d02560484318808b0962361410890210a7e153426786730d9606c4350463186460e2c6c78121036e03e42cb96930b7618942f485ac8bf70b243f2875117250c8e191838b01f209ac2cb96930b760fdc40285430bf61f7c1818f0728ca12b42d581010c4a4004a468521091a114414a87488bf703e41c583f71b1e0cb406d8299197e07aa191c0f90b2e)) (q (ReplayFast.packedGroup 6 0x2d3a4a6c7610941250e422806f01ae346c717800684d738fc422838d07ee09ac90b817f046501be3f1884500dd1f0e2bd87c2926f4c6c40e4935ad6224d483f883f0a5d0bee23a82fa926b41fc4248bc292272894965490f921e37723c6cd512532108c3c6490f94ea470217dc4b7292901be5aa808321fe3b0ca008ae5064a148c17d8403082e2bf41778b5500de532c557836118164144516490b99720c2a484c30323e5021e045808706a123e600d81330786262455243ff83060ffc19748f5889e22ec10148ed86ca2fd2474cc9d2891238e88e8bbf18ba1ab43bf8d0a91bf246425048c188122302467c925089d14f607395d3245d134e040912125fd11de24c84d309ae14f423b930687270e4c3e348c58c06169ca2c48c392520bfa460cc1129d906ee4229041037522d687e862490ef2e9c71f868f10ee011a450d1b70b51226e1518734868f1b041a348858d822e841a3d011197e0d1a441c64d2b7a44a2440c069185906ee0dd8867052a3c6243fc3011c6910b62168cc11a6921ee3c486fc801720140058bca90f3163c24d937890ef2fdc34748738ca254f2435c92b094108f624c85230a3608f485f48658d760ddc4894835933e336a317c0e123a25a0c035421f81ba061a071c1ab1b25000e00180978c7e1d6cb37881b1392271c713897b0d0a14c47f940038eb6025c3178e05000625fc4bd89bd13221fe489587a4800720d40718199089e22ec1f8893309421d6c7f99103000626ec4de8e271a063aac6f487e50f4e0ce40e1821f0405000e3fd87f902e209e428083230006137a317c9c7139632bc4bd8eab0ff23fcc3d285010c5e155a04bc8350eb624d449c809711be206c6828e492cda271c10f8caf12f60b443fd82792205038e41a863f0eb620746b588f51a1e3a144e489c7139614042988e27195e25ec7558de90ff6440c3d387a50c5e09e410f80e2812f18fc79784430332183447a8097094d20d631f875b10ca272c0158fbb055620d4b0c48658eb63aac60787a7054637a242fc1551c3d21763a891130d7f20e435f46138ea20c9c21f442f81160df48f48d56838f0c1c0e3801483ab07541ec8c1a885705c42cb41098606105c1f083750c763ccc1a982bd0211106e530842e838f10ac87741978fbe12bc801418582a6106c90281c7030a065c0db86128f972e04576828986c62c120cbc41b240a054c0c285cf0bd604cc8188289038e02242ea8be907c606bc2288613024a16320c2c1c702a6061470f8586830b18540c281c72712068420d8153010e43bc3ef9205032e175c2f6934f0bde17ac13983e302660a2476e84510f9608441cb8ed71ebd1f2e0d08451003606ac30180870f96217442586ad242121767f888490f351f2e1ae87cb073209923e5c01b10961e8413288231efa0cf47348b8f16122dbc5bc8af10f962b5a0e3c41b030a054c27981c726324d3c133813290b70cf43fc4855971e2dcca0b8b7c830b054c0c2830b2062106c8b2418590aa0c2c0d681ab23fa06140e34855861602244ef81ad23fa054c7f446bf948a2e020d4cb8d1bb62dba0cbc6bf0352065c42d418582a60f148b284eb030a01aa0cbc855032e21665ed8ba304ce4d3a42ac4930c9a1afc0d48153010e43bc181885910aa40c242cced11e22216242ac087269e09b40e390fd09ce4daa35fc153010e1afc9a79031038e06b442a858f10b6139c279806b04da060487e485b9882377a42ac4931882500a35fc1530d7e124c1858c411baa459235fc15310aa45943ef83031da21afc42cc9db0cfa0a6c8e44855835a1af442a41a990b216340a981a909260c2c05e485982a606b42e790310b0a36ec42ac0891da2520432689de90a705542e948518e221c3c17f484d9d2658ba41ac967132102e68168ad701722c22401cbc30a5d20065dc8b3e8fdb131c17f47e988860bfa3e8cad112b22b3a08fc2cb26d6114a018c031023d012602488e88e43012439040278062012401347cb8062388a3e4c0490062411a3e1c03122a11efe01880491abd1ee60248031230d1c5e02487168873012401884388f63012461c47a9806201247e6403f8062012401f479f809200c46a14797806201248d3479580921fa2030c04900c11dae02494fe8ebb00c442c47358092266a395c04910d51c9e01893f68de3012401892e08ddf01248dd46e780922202372c03128551b1602480311b711aae0248031282119d6018919c8ce700c402493e28cdf00c40248908827f0124018813e8cb701240188d1e8cb30124606463180623d5a30bc0311d1117ee01880491ff917e601891168bd300c485445c58062196a2ddc03121cd16d60188049230916b6024803120cd165e024894c8af300c480d45598062012472f400f8062003a288c03110a113360188854898f00c442644a1806201245db444f806201244414443809200c443f43f18062012442f43eb8062012443c40798062012403c43bb809221721c2c04910f5015e02480568663012443b432380922f8217fc04910e50b660248e20859b00c4024890e854f0124018876a84870d945688acf12b22b5210ac7351b6d06c61c68006834f069c510405f80be2c7a0c8d5cd16f9056e5c78b1f16f22dbc5848637128503f607e9277042103f637e85450c4a021c10840f580360fdc41d85b4815f1ad4327879680f7) (q (ReplayFast.packedGroup 6 0x2234449867511b621c41dd80430e3a36fc697865e869b1f8cae4419b86da066a15cc24928d50936363855f09ad09264538b4a825f0e5423940dd808216dc3f18b97159a04bc06e858683470e0cade835681bb1f8c7af8b970346125403580dd008216dc566812f0b15089e10b8e5d0ef61bd20d1c0410b6e2b345a58069025e1f8c7af80451f16068c113902111c9089e3f18b971ebe04bc0348f8b03463bac27985468347068c77584f717d211d484541a3808a3a0c8108cbb0b9904be3f18f5f072a04ba09cc5ed169504be3f180410b6e2e5c09787e3172e3d7c07f8f59008216dc1718139044e068c022859b01160b5c089422796c20b8c03480450d6a4f942be8a9924fe09343678b5b15fe0a2c14c81f108fa122c2c282ef06c601b409b801501d612cc1a284d511de14ec2a08d170df257e209cc7e31ebe011436382b9008216dc3f18f5f0d8e58cc5ad804502720a6414581cd09ea07c45cb80ff1eb22d7431b909328d62204113847d091616143308573026e259457f954501d659d2113cb5d16b601148458e83093e12fc69d89711a2e31445ed834c83473e2c5a541398d8e0b94127412fa69e2d2a07fc0410b6e1f8c7af80ff01f22b3207fc7e3172e3d7c10c82270fc600dc7af40418fc63d7c5cb804101fe00dc7ac40ff95f60c3c177836301fe2cf40978ac90346076405f8249168e432c09c858b06423c642fb863522162f2c69f8b11084350dc0034249822a2bec177836301fe04bc5648b3d034610843f289a51a2e02fc0d2922904922c445a08b430c9e1dd42c589630871108659e8b3f100207ec2a542498e26433423e8de519f504be09c8afb05de0d8c07f8b3d0a5609245a187e5134a345c23e8045022a04bc2c58421167e200495886610a961c4c0e681f1168e3c641ca8e1c8a5702fc09742498d8e11f457d82ef06c603fc59e81150a562cfc40087e5134a345c33081cd025e162c2a581f104920b9421c454b86c61f944d18bcf1356303c1778689282e0d0473f8f930a6e06543d18897089d14ae2c58421884210e69a78b3888431ad40228afb08420e54126442186c607c43f289a3179e108215cc2b900590c869e287e4825f122c23e8afb05de0d8c07f8b3d025e1f944d289a31a2e34645e7923f039a151c2c2832103e2108673f80eb2a9d0c86022839504950ae625987cc82ff03742c5817f072a3ec2097c7e3025d04e657d82ef06c603fc59e858d017e068c0228587147a04e426b8e830a3601ac2b082e506c60bbc3f289a51a320c740e6927e83472b240cdc1d9193504e62c680bf15f60bbc1b180ff167a1f8c3f289a51a320c740ec8ac9025f3e2c59c41238336068c09c40ff89322e842c68a3d0bae02fc0a293070d722d0c3f289a5195e346407f964a80831f8c5cb8f5f022a0ae41138f5900820c8424c93e50d72163498384770fbe04bc091922e86431e845649093167a07641b689f516762d1c0d287e5162226944d583071a2e32bc663922916822fbc59f880122fe32147d782f305ea3e5c21c8e52844f44fc3e3820f01be28d2020c7e3172e3d7c020854b1eb101061138b3d0fc601045a182b915922e5c1b681d90fca269468b8d190642175c2c58587017e11f491f432195920db43f289a51a2e3a845a08d1903b20c8423e848b190a039c5f78b3e86430c3c2c68a3d017e0c7419093e9079a33ec8ab8b47114e056405942278fc63d7c1bf804116860ae45648b9709324f945d087c70b1a28f42eb8f59017e0db43f289a5195e346407f822700ba034c44181590cfa27540e693e90639089e65785d709322d1c6188b410286192c44081e90cf903fe65f91630a562d1a020c2b915921f8c5cb8f5f01fe0dfc0db84210272362c1ac906500823d640f8836d0fca26ac6638229044e0b2c0e681d908a22cf424c8c7117411b0e46784a68ae70e0cade813685730ae459c4351808a0e0c16b801504120934035849509ae146c2c342b98fc63d7c0228383172e3e2c15c82d706a200541d0c0ff17590b5e02283831d06122cade8d78849b092c148824c8573082412682d705724d3c048835286a31f8c7c58f5f008a0e0c1a88b9f00290d463f195e684d740842a78351034204e20ddcb2701eb16f45a5406f928601bc6a88b390ae62d5ca1b8dbc80df38bc5658935169a250c361857316ae03d457281d900de035c41b8b5316a23714750896512da31544bc8bcf11d6310c0dd94cb155e0dac74383cd07422034407912307022bf4a768deb169e2ce49048e25114106ee4a1857316ae20dc361893503760f34119c80d1e4608ca0ddc935169a1b0c5a98e2f128615cc5ab80f515ca2b2c5a88ea112da23ac03780d705e2076441b831906be42b207ac7bb037609ac07a45738ae6250c213883f0d862d4c7178acb126a2d348208aaf1c7a2b941b58f5501ae41cc3c38b4f0f1a17ec57e457393022b9471e8942834f0e3441f8cad1b4a15cc0d3907293031b0c41c8b5116a624d45a6871312861fd45a58e2f15960c3c750896517f220fc4bc89bd18863b247c3923b10b6094420e83cd2082175c5e883c68d871b0c63f89439696250c6308b5292870c947178981151226045728325126a2d344a18b5712b22d3c71787a115961ac48d7803516721a645a88989a8a248a234cc64f0d3126061928935169a250c5ab89590da2) (ReplayFast.packedGroup 6 0x376203fc2b900fe00a66308028870f19d433040298052433c2598029070e4652259cb47070e2af42dc8b64886738b463e441b890a1982014c2b90052250a1f9c55700ae24e2014ce2f057224d45b88b7b1f7a2b640148af3294e0424585830709b641341c0837b8ae2105c1f184330425042631b8c4b1c6100a656c82b9172224d45b88b7b0c6e3ef41c38abd02124f4c585836503f638c44bb8ef11e6a2c841818fdb010200a2084c2b9172224d45c48b7b070e2e0c0848f7d0c0618a4a2f41098e8a0dec63c949d0022394408485870b1a026495a934f0bd6403c1f98cdb09a6106c148841f08a10e1e90c8386895336a45d58603093e32c440d43578a920d5c0d68a7c888b0ae41d58942870f111450b86b1088a545449a82b9070e52b41d58b56870f0e1c15c857118b207c4a2f948509b62d5a222cad9126a2dc415c8b91161639145bd81fb208221245c48d3912e22d5c1d5909115e5109e15c807f80fe250a1d4c499028a4c1a15ecc612d62200a124c971132234f47b0847f0a2212a2117d05f08a9035612480d5057240a403f86a5045e564404a422f84920ae48148f4d01ae035403f86a5016e0af43fa9321064a3a6427b8603023a271c8618c1d07020ea4106822f289d0ea615c8325049240a47a6800501ad035615e80d509650af612484b3102e41548144249816e13dc30182bd071a0ea44248f0d11522a542a084bf1a4e109c1248324884f180c40b94410eca3b3c720902887530af430182b920520c9406a838d0fde1a9404c8db50cd649ea06ac0b701a90af60378e2f00360c9404a80b709ee180c2a0800701ae0af417594410da22124820922917f226f442d85d72aae2342175c6490d4a1de215ec541012a006c00380d7057a30741af82ef016e0c9427b860328ba1d940fd8dd908060baca2083a90fc20c2c249842707323982213c01b064a180c05b84f70a82001c06b945d0eca0af460e81fb05d63b1ca2043a98fbe152a175c63f192245aa15ec01b064a180c1c084171dbe0c1c2b882eb04260af41e583c302aa0f8c9a795a485d702dc454864901ab1b44a2040b78c06109c814832501aa1e0c05b8d290c961114261949b0fc2035c2758f070d2a001a06ac603084e40a403f8f4d01ae0354601878681ab180c21390291e9a035c03f864f064a1f8c3758095023a271c17580d50d4a19e4297822d0f3a30748ef885d17810bae3018427064a40a47a680d70dd6025408e89c71d3201fc32787e30fea510433291b32bca1acc4da88fb05d630745e083a90ea214ac34d43a98c06109c814807f064a3d3406b83d308120ea2375c603084e40a43fa878d1e0e356c375478d80fe193c7a68665193e498c05b86a5254a19da3c1d4410f06035c40b90290fea180c3c6864f0fc2318474c87130f6a3c1c18084f324c630742eb85eb08123d4452e47b5a8821e0c3c690cf23651e3606b88172052180ca2e809912b25164633878790ea001a3c1c8172052180c7a6937504ce1e0ca2e895918c251623c1c64f169213cc43d8fdd18451b4674c895928ba1c4c40b90290c0613dc86785410da2035c7a68783012a3a844b28bf912f226f4665956f0ff11e0e1c6920f24f51b4674c895928ba205c86786d1000d1bae00d832528823a644ac945d219e0caa332c6eb24c5166e46684a08afb05dc6a94573818603243f6454b8c9a0554a1c44bf96ba12fc59f4541959a12fc56443a9902e40a43019115075114ae81d92b921b221721d4ced9075113de5af8b41097f1814259c2b90649111667e8d5a8573006c0374249906220b43c18f8084430e2c9e44135a7323272005d04f001650dc1248e3907ce3c642fa85ed04ce088418580d32c520f0c22284410269088624584ad0ca610842c68f63116a08842674249857209245894421896e3d0a15cc39f049210841ca804502fe2f2c1a682b90ca604de0699629026d0d367d68d0719390ae62fa8f630572163409b848b2c510ae606984ad1cb109262f695a32bb23eb42758c9c82872efc25a86151e1104e61be80ff861208349dd405d96e62e148de8b8a80831f8c5cb80410b6e09245ad80ff00ba2d2a07fc7e3172e01042db824916b604e45b080dd01fe3d641b6946b0fca26946578ba10bae30c45af81431695092602085b702722d8406e87e301fe3d641b68b9703b2363412482b928d61c4c67d819b0cca175c3f842b9808216dc3f180ff1eb203741248b97033602fc8658b4a849301042db813916c2037407f87e3172e3d641b68d8d03b21f6432f86610e2611f415c4139808216dc3f18139172e122c124834c88e71f6417982f50cc2003ca7e434d81ba1f8c07f8f59008216dc5cb8f5f069a0c645ad81d90f420db44fe811528d61f944d289ab1a2e32bc68c8cc72232162423983db13c21ff2239c385064611ca1a6c7e3172e04e42458a3d0dfe03743f180ff1eb201042db87471f422d6ca258b5e82731f8c5cb834d027212cca3586ff0bae03fc7ac80dd06da39a2259c5f71a8904e63f180ff1eb203741b680410b6e3d7c5cb81390fb20c645ad81d90f6a1f9423e925e88e723744368dec863312640a2941482730d343f180410b6e2e5c09c80dd0fc603fc7ac80410b6e3d7c5cd8b9728d60c645ad843989320514727431981421e841b689fd022a36040ec836d063a0c640b683d9019a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bf45a5806f16aa170c0208c59155d06565ac821d032a10443f6419580de2d2c5aa85c3155e1cf45a589f9134a26ac4d18caf181e323c7cb87f90ffa29a437f83d906321ee45a640db810e2d4c0378b5501b60102043c06f16aa2d2c85b806f16aa0eb4572808705261d443ad8b59032a0bb41778afd06fa2f1c6e0938f27ce01020cac3ad15ca01bc5aa821d010e06544a78eb91ccd065610c819503f20eb4572806f16aa08743f289a50432065468c8e690546175c5a6864b0d82126487581c90cf50a8e10e806f16aa1f944d28d170da10a4e0438219032a01bc5aa83ad15ca08743f289a3179e26ac6078eab134a32bc5a58293054a263415181f909910a962aa900a854708744fc83310e6a0a8c3af82a50d0e1f643208341099a2bf405083071fb50a4e3d381f98dfe1c4c5a6864b1c0d06560378b55075a2b9410e87e51356303c75589a5195e2d2c4fc8b5117ba1d4c2a49619131a3e5c44d408780de2d541d68ae5043a1f944d58eab134a25ec657839f169627e4565808703ea07e40ca8b510ea6152438182cf22063e5c1c28292832b021c0f8839f1596065457e8307082e1a641ad830d9fb6574a043c39f1596065457e806f16aa08743f289ab181e2f745a88087288a1a1a043cafd060e105c34087510eb62d649c7882f010e0c34811861b04d215f2186c307061a084c6e08f1706fe10b2043c417105e4e3c1838cd506b6111c1098803010d06560378b55075a2b9410e87e513462f3c4d58c0f134a34645a589f905de53b40fd85fb03aa0d041a28b51169a065432582cd1ec233343208aa90ce61bfc38c8331099a028405184932c9520ce20792668da31b44958478587c20c0c199832f071207aa1d6c06f16aa0eb402045498bbe1c3c73440db9082036c7128785240d036e420920d01b50eb61d68337169601bc5aa80370d6d0eb657e8833075a2abc6d4854923c120de180837519c2329c228810b1f6520ce57e83ad17562aba418c3ad155d20b60378b5516961f942e1836d102b2abc0f68aca9007437c9c782691c4919be5a8866f103520060378b55177e01023fbc1ab18b908ae5a68b51067a3f9200bc4231076005c0d5822a8d1f3ad434745578d82155a0b4ceb502d115f618389f70afa0f2a3f8c97b0db91fb60378d0116a911fe3f289a51a2e254c4d58c0f1d5625ec7508701237a1b543d3847f196a46b431147e786fe0c1c52047e38e7a2d5a3e6c2c7035a153400a47c785de474a3e2d0fb0c7e046c767918d19d606643df4645903a0aac32244e59626129605289a50e79024e13482670126005427293050949191636b86d90c8a140429988c309bd1cf610e873c8f77106452445d98bb235fa3dac14907891e7638e83228f1b14b4698478781ca455a1d6c06f075a2d521b3c375060247a42288fb3033a113210ec21d00de2d545a5878715960dc41b38afd0f1a42dc557879181be563a3c6c06f16aa1e1c5658371155e2d2c10e835d0b7a1f1c5934787843a01bc5a58b5501f21ada3c1cc2105b50e8631b811b0f7108760378b5515ca0db41b1836f15962abc3ac806f15fa2d541d0821d16a60d4435a86c1169e2d344ac8b590082040c88690bc86a305fc1d08350843b1b1c10e43a1836e0e823bcc65f062a1fea3accb2701eb01bc07a8b548e7b01bc82e406380c6113a17cce6b05f20d02285c7131862496c7f286390eb2142c17f88cb1252188c36d81bf04b91bae73582048da32d2c1e686d115ca01bc5aa85bd0b862c9c21d8aae8da318dc5a5806f16aa0f4c58986d11bfe01042e18363155e316457e46d180de2d5431b8b4b07b20c543f286e713491ade2e18aae8d671e9c3fb87348d4b1b044b0469980de1a62098c395019e04c234dc4b50b5d1a660208b548d2b1a9c32484b50216574c246907108f51a3e2c3858b092a3f9c035466585d21dd477284f9032e0ec20cfc2e908a6328c91b819f0f01045e7838116856318dc69d82b111e91416327890e8573312457e82b901b22c2a15cc50505722c0c3fa8c611e79141662282bc85731a5450e8b070cca38bc0238ac30d621414518905115fe2bec1c68845107e2b743478b0b161a0ae4580869913122c1234acaf915fe4f5c332ce4520822124874901f0fce32647638eb68a8f22b42a3422b93e6364200fc01f004608aa232c48d1e0d0b5e0f490be847f01e446e421d85ae087400a402f887e38fc01787510cca1194841402f805e1d9434a402f887e20cc71f9153108e205c017967b047e327403588150dfe1cdc4e18edb23424ccc575423f887e211c11f402f887e38fc423875105d20e54b458c9d1f0a00bc5a74695887e38fc42387510d2a59ec17483952d1632747c2802f16a11a5621f8e3f22a6205c42382190d2a08fe39e881507ee0f9c9798005047d1a5610c8833108e327403588150dfe1cdc4e18edb23424ccc576466b88a21f1422a4665887e35142f9908288cb211c017846517d916e65688ceb15a5155e0f190be850f177c143454b899a24b22a0c65101a228d2297c0192c5114ae41c8e6d10b513de19280352c550cae0378c6100360c942b7832a80ff2b8c5a08b4315f62b2459f86b7118100a60148a1d00fd130e7a6806e805300a426180351f81130e01489d886573d343c8832b236512fe0a783c4896748b46fb42b9a37e035a0fbc76303ee) (ReplayFast.packedGroup 6 0xa561858e4b169105d6090812500d630ec0aa84e9263201ba0aac0b31fb6194c27490d4824b04841de8267024a161c2c5847f0fbe0c2c23894f6824b0ef4090812507de099c034815522ca0c2c5ed85fe82ab0ef4090812507de099c03483b702aa17fa092c26707860f1c3ef830b29ee2f6c23a8174824313241de86df0dda1b8c37093770fc249ec5a483c709b601ac5e5829502420494256890a824b11bc2d385c7110104862c3858b08de46942d581250242114226dc0651ffe36da264c4c900de09a4133818526ea4d3c00a8545233e214c1e08fda89930ef403781550fbe412418541559fb605541e5447f9fb602cc1e543bd88fe0ef47ed84a582aa01ba23fc06f0f7613f427885eb269e17549b582670f9a0f243ef95ca86f7130c03784db0702353c0378307098628c41bd904c861b0c1c186442da01a48a2066c0cd063d1096037860307ce204c2e585ce875b035c58f4347864a2e3a190c0410b86031c55f42f59e321a3a172c2272a361f7c1e1429d85ca0a7216dc8cb1252097431186d88567426c17f4293860248ba147c72510ad08de6f481c38406070c0068dce846b0c048be8d3713f508ae1bc830122fa34dc3f940a999de0bdc05480090ab1087606f8ea483f3097c262400f801e221a0d6c64d191505662a584de829f155417f408785ea1332037c087169e01bc40040fd821a181c25040f58c12430440d40db83b2436a037c06f16aa03f40fc88170c3e03d43018087169e036c4d18c8f10361d4426e40db81b61f8a086c9a5134632bc64782a7103503d607e81ad03120224301806f01b62d5c10e8087169e0eb45728b4b16aa27e45a6873d134a26ac4d18d17195e02946638c8f1626043491481d916a2193c0ac8b590c3e40243f690db22323e5c40d80f5070a1d443b088dd12220b4c2098223183607c41e693c3029d056603780fd02b22d52086c06f01fa2d54565810d03f32d640acc61d008104361d68ae501b62d5c39e89a5014a2c4c4d18c8f195e2d3407e81ad031202243018087169e2d2c4fc88172012187c88c8f97103603d417f87510ec219bc5a982e90d5e3b94884936b029d03f630180fd16b21894293810d169a03d603780db16ae08745aa83ad15ca2d2c4fc873d0fda34144d289a3056632bc0528c8f223240247cb8b13064603d4250410d81fa18942a68087169e022c9b440fd810e2d3c34c8e250f26137406d8b57075a2b942528b4d010e2d3c34c8e25084a0a7c03780db16ae08745aa83ad15ca2d2c4fc8b130efa2d4c3f28713134a26ac68b8caf12f63aac26480fd16a208ac914912d0d661d5c28540fd8c9e09a48e28b491fba04340ac85170265036e0438b4f051e0a4c59c80db0fee021c5a7828f05262ce41518625097a3cb206dc087169e0a3c1498b39054601bc5aa83ad15ca2d3406d8b53108e03f45a8863903f218943c082351596468437f8fd2846b0ba435787d283f3211c147806f16aa2d2c0d681a103f2336435b41f9810e2d3c147829316720a8c0378b55075a2b94565800723422c4c37f8f4081fb036c5a98087169e0a4c1828b3881b72d340438b4f051e0a4c59c82a316b201bc5aa83ad15ca036c5658a8906da1f944d28d171d422d4432781f90c4a12f42a6966b1dbe03f20fcc087169e0a3c14987f71671036e3d08087169e0a3c1498b3905462d640fc806f16aa0eb457282370ea2466c327801315fa0bbc1b187e51346323c7f18b1307ce036c16d8089034208d40a742db810e02bc5a7423785262ce40438b4f051e0a8c0378b5516b20eb457281f905b62d44009925d15f908d625d86a1221208dc11a42db80de2d541d68ae51c0a34144e483631a0620b457e42a3a4163892149c06f20d50a3e0438801169d07e60438b4f0c0620020e4cbd5098906ee41d920b1a5a41ba009c64f041a23c48f492690026039c08593ad2785053e18583c50786053c1348efc81b7193c20187bb11e207c45e9408780de2d545a590b7010e2d5c06d909300de2d541d68b4b0d32002c35b41958d0e1a2c32084a681b7036c34c819515fa3164418419580de2d541d68ae5010e2d5c06d909316a61a040ca8b510c7e2d643ad8363199a072456588851699065684983e7286e20ec20e8c2b101a3c642fa85f7051e23e206dc06f16aa2d2c85b819516a2036c5a6863700de2d541d68ae516260bc40438b57169650dc8498b5916a646643ad869903760c846878d05282e074c204840b081a181c47a419580de2d543ac8041075a2b940378b5501b62d340438b57037606540e4c6370ea611fa0ddc3ad15ca01bc5aa836306da0dbc40a8afc833b233c2ce40db80de2d540dd8b13010e2d5c1d680db174106568498b5281b73c641a383f90e86476c0034087875a2b9427283ad15ca2d2c4fc80db16b21cf44d289ab134632bc6078c8f1f2e29a40438b4d22321ee407acf910391021e07a8b2717421cf406d8b591696175c0ca86070c1203d4593808716a60eb457289f9134a26ac4d18caf181e323c7cb87f90ffa1bfc1ec87b9169a067457e88330886214442b8b50833b2d2c06d8b590bae065430483ad15ca26946578f971356303c30389f91346323c3fe83d90f722d341e690290c06021c5a9839f082e0c1c6d48d5b16a21f1456582db204a06748f5419581b603d4593808716a60eb457281950393)) (q (ReplayFast.packedGroup 6 0x13f62e6806e89ef174403744e58b5e136e530806e86b308349bf83590fbe039c25d93c30f9a16ba269c5d500dd0b7e3ef82de899310fc16b822f0652084c6758e0b1885130e32695d2897f040c54e435386a60dd41be8006823b3f8c08e89c6802300448a9447f80221f2a05cc011017111d6008885488e30044426446f80223a4a0d4c0110351017e008805e80930044024415b8022056a222c01120f110c60088e9a884f00445f8441d80223d9a1f4c0111e710f2e0088696878300444ab43bd802219b21dbc01128990eae008917a873b00446894399802253921cbc01127b10e4e008959487230044a52438d802222fa1c0c0111eb10dee0088f5e86bf004456b434980222d8a195c01114210ca60088b80864b00441ce42eb80222c2216bc011170d0af6008884a857300445c642a380222d12121c011166508f60088af08467004455d422f80222de2109c01116dd07ce00886ca8377443420f84308363460c03741a780222e5a0c2c01101f23d7a0aac0111c4e340c3f28956822311f471940d7861612fa05bc6f501261bca04cc2690852041a041c3e904c6213a03fcd5900dd00d6865806e806708bc22c4029854606ea008c0110052109c00889a0805300cc21340118106318414a832500fe00d471780b71786055400880992516332401481f10216556c2d388c528ae0d2406b4099860238bcb4980471a3647a421e8f7b096214fc08885ab1fae56d2014cdfb00522564717928b03e2556c2d3860327a65152008c0b702aa0c047178dfb18c22f0c01a9361064a28145bb8b6915a202647ba801081af189404582128023004406b840d1bf600a43898a65030a26445fc89bd2012273454086f10ec216ea04ccc61006a2ddc05b8dfb00522f0c5b4871302aa0c041c687ef1c5e0c940088f7514ca271c037809927a6180c41041859c5e5a4c023865f0cba073423e8cdb0b0e146caad84ce82ab02dc63080351bf62f0cb4990c9005238bc192801101ae0ae407182f7081205545bb8b6915a21c4c1b290a31eea29920aac3250022035c15c840905ee318401a80b71bf62f0cb4990c9005238bc0aa87d10eb63fea0aac3250022035c15c840905ee318401a80b71bf62f0cb4990c91c5e2b545b681fb11da23cc7158c0f139234ec27b849f118902de71780b680ff0a54192801100fe28c41cb838d236501fe14a832518c205546fd807e82ab0af441e407f80224fa406b93712996282c5d3807e81ab181c3d440838106004406a9051146220fc1cb838d1fa9035614a8c6101aa0e04008838d1dda0e641cb80d72c9a0c9206acec7139e32649b040838b26020c03783811d8e004406b8d4d146231cc00383ab01a9036605289c71be1020e04190411092407ca65802921d2004472286c912761114a5540839c5e020c06c806e8107318402382b90b26055404182950052004406b8325219203c4121843282ab004406b9051146220fc0d840e39e0e519425680e2828317b403740e9865203a2092c5a701c7038c2d541218fbe150206ac301146a134c91740b79faa00466308011024a00a406a8e2f02aa0dec05b883902820c94b3b89c91c4e06146f781212a8106160928029016e00440aa814101aa38bc1bd8eba824304940148141016e00440aa832501aa59dc4e38caf02423e5c26181850bae177c0378bc3024a00a405b801102aa050419280d52cee271c6578121131a130c4e48e2b1f5638bc1bd82b905de3b6c3a287d10fba317c1af856b0ad2432463a80f106620d140f984cc830b049401480b70022050419280d509862f0c295412198c202dc0908141030a38bc261837b02aa004401480d5016e050441c83252cee27247138def2a820e348e58ec71a55061619581551cf22f0c57041418022055405b883f083a324a094c59b04b9020e35e847680370a541a340118022212468680119c5e006c0aa80b7002204a404194cb07ce21143ea8ec304663c7479182d704ca37da008ce2f003605541bd82b9073e00a41958011166239d45968ac71656069c2fd8ae08023055400d823d26c20dec19280b7299e1d1401488391c5e0ae403781851e62407c8e58c5f0fa2004473c85d7269e0d7c2c682ef1ad61fe413980bf082226ec4de814110c23aac1ed8ef70b7506160c280b706f60b5c314904d0c2229841f182630f760f0a16bc37b0616364c490423d86f646c4874861d047a0c2c6c986210b5508f683991b11c4a0b04874841d034e0f2c1e191a518764daa00dc4c300361934249823d072629c44df423d8036124c2c68a3d0c9a49ec54640bd8bde01ba00dc01b2bfa3a9200dc2eb061602f40408fe71d8e1af443b823d00360af211ecba1110217fc11e86ed05ad0bae0598ea482ab0e440aa90cf05d6130a1c8cc61016e048401a8155219e130c05b802901aa1ac4037801b209a0c94722806900ca14ac02386cf04ca175c42f415589860c0c1f0838d189a1f82092c0b7024304a40374033a0a21ac44248032816f130c05b84a502a902de09283bd02aa3f6c1e08eb51ffe2f2c29186ff024213243a880290bae02dc2ff8e6f07210a5600d806e82eb45dc037415589920ef414a81550dc60f1c14d921f0b0e123c7544155877a132414a812590b201ba090c4c9077a04840928149052904962458a3c8243048426483bd024a01ac61d815502ea) (q (ReplayFast.packedGroup 6 0x25c44bb84a1089e012468c897b1de224ac44b8dcf04a206fc484823d017239fc60b80f6835b0d7c11782eb298e0ca209ac35f065208bc00881fd06520b0c0078243102e1a5c109800706f208bc31f8135139233ac3988470826b1cc41ce400f902e0b0c34b821306521bfc09a82b905821c44387800f075a4f94117801103ea06b435d835f000e58f477182ea83eb08bc15c81f50aee08f405289c719d646345e0847108060bac261925883eb205c1af800703ea07f6b1e82ea83eb1f7c39d872a835b124c40b822f05720d2433b849b035a0d7c0038f071ea6405c1ae81f506ea0baa0fac409182506b6117832b0aee186411e815f014a0c8c4e3918d14d216d2007c69704264f9409a82b905821a5c10982c306920ca437f822f0022003c15184712bc6272471581f5239636bc0d6823306be07f4181872b05d507f60fd8bea83eb578c4e3897b195e2724713832b047a3e5c83b8851116e24a43ae81f50c7e37a47b0924d03fa070a0fad5e31392389c0fa85951a11003e11782b90e1e1c4437f859304ae003c1af476b8f76244a12bc22f0c7e0e7c2b7832b0dfe15dc35d823d09260c2c12b80a1094a1e4c4e489c70ed61f723c9c81b231a180c20185cf078a17ac9b5476b8c7e1c3c3888caf12f63e5c42883bb119615b423684691f9d095e11e870f0e2215bc19586ff12e232bc6ba8f9704ae2144004800d1115003e2c9863f05721dac607800f12791e061288908801f15bc1958257001200340074257981e272c40d860914d246344b8897b0c7e0e7c12b812908da1b723b5c63f1bd238c43b542578c7e0e7c1958971181e32bc4bd89cb1036463453486030c1204a436e8dcf09b224cc27e8057035a3e5c11e4129855604a2007c63f0ada003c455892f03ea252472489710c12181c4bd82570941124e32684930ced1df611782d706520d7c1e094ed0ed707c417584171dbe0c1c261835a826b050434b82130dfe04d4409475fa7ca08ba3abc08507891cf61d6805f05e2219411e46e38be61b8a370c0e50dc11bc640685f126cd183e383870505fd0b0e378873d0c1e0eb402f82f1047a069c161810323c2136c6c2460f8de21a5c10986ff0eae0bac177823d07c20e2cb50860f0eb317c4409460f8eae0bac177823d0d2e084c37890f703ce0e2c1f082ed065e36bc30796a1057241b416047578e7a1bc462c81a68e7b1cf434b82130de20bb43ab83ad00be0bc41bf823d2326037c43c47578e7a1bc437f87571c720ae23abc69704261bfc18c82c08e7b1bc4176869704261bfc2f5873d239608f414582ef05d51cf61d6805f269a0bc411e46f18d2e084c37f86f105d6017c177823d07d21cf40d6c5eb017a01ac0f39323035a020239ec6970e2e084a378c2ed0d2e084c378871707d21cee1ba90170bd620d2398ce131b3a14f2395c375202e4e6441a46f18d2e084c378871797420fa2381c4d909f91bc634b821307d208f417883ad05da1bfc145c4170bd602f49b594b300d60f0c14581ad0949021604284a486f30de41f446e38be201aa370c84f057e1a4a36fcda9034d08d62f882348a6314c46f946d9aab237a2041cc6f06061f842f985f10ca201ac25285fb01063c8426d85a88da315bc21a46cb875e1b7409e84d909a51af612c825b00911a5e32b83ab87561a5c37f86bc8d930d741b5908d04651af642386b7901a202c2f88c9c87a30f4417f4435886a0fa2358c36b04650dce19585f90bd223dc17f85bf06e625d2356c5bf04651a862d882a28d3f47a4a0244b38966162a01ac141006a12ce34c84b30b0d1a6627e94c100dd12ce8688be92832173a1ffd41716ed07861bb83011026587c19783ff03c23c64259469786520b5c38082128243194418083792b7a4dfc09042c186521c0c16b4271858209c2339c6770cfa1b04512466f861e0dbc2be80a5157914e6194822f005e18fc96744358d5a14e2090c64902410b563d385090f59082e105869e858734941618ce080a310d416a404f80a2013a000c2f30001067e357819e85f712ec17d4539a06a14e2001c7030005186e3ef861a8ba701947f0406f8ba601ba2e7c5cf00dd052e0a5806e89db13b403745eb8bd601ba2f9c5f300dd17262e4806e828f051c037414d829a01ba0a9c15300dd139e273806e8be317c403746158c2a01ba278c4f100dd1846308806e89c7138c03744f389e601ba275c4eb00dd013e0278716803f007c395400180021ec2336c3630f8d067e1c4819e83ef103c0fb42fb8ca60bea332c6470e7518a68f787c8851b1ad4146420fa0121bc2071c20f01c5189636386648287050c84b404d85e2013229cc0c70a7105be356816e8c433b1411e461fa7060ae230cc6bb0c3115ce03488e8804300842b941a381ce068a30ec6c711cd14663608518805b1ad40164025804a1e5a30dc6491469008e011876a8bff16f41d645fb80d23cea2fbd4e30571107e20f92d4846b0de411a45f5a3d21f9a210c653084104e635a81388bdf19449e145ed860e27da226c37508991756324920e8ba3487c8a045cd8d8258ca2e5c38911910e0e3278fdc86b30e0c1ac45c7a1a60ae22d5c5f51a0d101639884048b3751ac15c458d93a20a8a0c5c18b075915f64e983ac8ab32f6411e4549aa0e084a2a0d4b9048514aea8c83468a473f14109450ba03a0d7a1acc10306b1) (ReplayFast.packedGroup 6 0x22c00c85dd02ae0d8c579821f0b2a044a10fc1b90a56022c044801906ba2b8c33389c7195e1fe43fd928f0bae0f342a0821f08a2053421b46679a6635ec2018adf26d611422eec35d047a0ae41b08233037218542ee86110b2a08bc008918d0c7e35ac4e38e850bae029426c84f7029a0eb230ac403081211449b583ac8bbb11c4151881f1ace271c1e683d3195e16c41d687f9048605342eb821e8b2b19246c14585829a173a140c6090c0e20643d682811f7608fc028451b89d613f200cc2eb02ae02e400c860f160504de1fd803c80330064175813702ae2bfc14a80b90a36152436083a90b29146e3408aff05d6195c75b8c9d0b7a16ac57c401985d62bfc2ca851b08fa0bac0ab80b90cce031c57f8137003206e414a849d09123ada28dc137052a0bac0ab80b90cce031c57f89a9003206e4581852b0eb6127475b85490a36002c23f87eb2bd6375c316914a8a370bac2ca8afe893b055c05c80450b9a1b0428c806b09ae146c5d0859480330bac0208137052a185434b8eb70bba0bac0ab80b9008a0d74411813b003214bc244c1410b0d00661ae82eb02ae02e4022813b104604dc14a86150d2e3adc2a48b030bba26a4295848900d646e420180190016161423f87eb1012246a00cc0190939122624496288d2f17741758157017201141ae86c10a32265c33388231d064fba333c04105d5185617581570172183e06380408bbb0bac0ab8aff0bb302e40bf85958b7a1502267c13b180a01bc5d792a9099d158627886f2826f02e4175815706ba1b1c09b453f89ea1b1c17482c502261dfc016413795fe011417580410b7a2be45f981368a631b1c174808b0aba2f240894131808a1234098851888ef161c5d284b5177e011c267851b0a7e1582217c9a3191e26ac75589a512f6345c2b78755103a38143018199177e510431c87010cba332c621852d08c20aac46f436d861e0db42854427a7ca02cc1dfc28906f50ebe19482d7057211c47bf439396fe176458d42898d824f9402284768167221436084990b0e175c98387df1d4a474432680b32bbe127c25895fd0b52180c1c9801b1ba60a221d3c66717150a2644286c1260e18d475291d10932051432695df093e161c2eb87df016612c4afe85a90c060e4c89783a71b2a1a144b88c0f195e26ac921957d18621f948128288874f0ae45bd8af3157a20ac1b78c8d0fc90e4e21f881b1392271c7138caf2aee39c492183cd06f31eec1e242fdabea35bc1aa42d9894a173a161c2fd0e4d095e3dd845483eb3d842f441c7881e110a0e1c3610465026e30185ce801f006c34b8213001e026c0dec3e90afe069a0b2c1a70da2090a0b0c48d007a04c60dc813082a308343cd413f88061aa43248139091a00f417583fb08120eb418587b481371bfc34b82130586003c04d813f065208bc31f8011048607f40a883e7102617cc2f8806b03c6518c2b984db04a2058420183bf231a134c4e384d90fe1058666787df0ead054634b82130586003c04d8329048608bc0fe813f1b5e08f40088349057205441758307082e0df41aa89690986042cae984db21de0054276814d096e13f4951847a82a318fc1958151138e46345348f91081e0fc422184a11266214467a83db019226ec4de8fab19ca1f744bf831f0bf206fc6e741518e1e1c441958caf1aea33d442883230bd205448c68a691f22103c25041519392389c7b0413f8d2e084c161800f01360044117824306920ca41d6815105d62f044e38caf027e0ae416085db0aee0e4a09fc63f0dfe2f044e389eb11fa27243ee8ce51c5610241a4832b0d6e211c16b87070e0a059479283a704b2096c2f484cd0c1e04fc2ee81610379059620486ff079a204c2f985f100d6078c2b98251075e0594307889d0bd213140ff92dc837b181c2a9895482a30eb434b82130586003c04d8329045e18fc00882430692054415c82c10bb615dc11e839323460f4c4de85670aca39c4723897f0c12181c20581c682a3090c11786ff03fa164c19b82190c7e0d2435b884705ae1c1c38281c30ace15940de8ceb1392271c7d58e2711fa25ec0a8823d06e6096c36e81f5081a102c29881c683eb1b2c1d386110c2a136c1e691e9085e12fc8f58812838f0fc402489332b2506f631f86030c12181c0de918d138e23f44bd86bd0d9506f630386090c7e0cac201840b0b6a16b41f880491256249c12d8dcf12fa3eac71384a71a1207c40de94211a8208f20e1c63f0fba24fc83b897d139225c430186090c0e46347e385b500f224ac45e81c31a12127c2134085860e3b7c04282bf038e136c2589138826b1bc49b2409b826a0eb41af8329045e0044007824305861a5c109834903ea0cdc20b830703fa095c16c8e49042607c404d835a85b3090c2b28567066e0eb41a4832b0c12181c16c83790f7e1b621bcc2430ace0cac1a486070aca182416c81fd18b208cc1838417053e0de412882ab23f20f0c15c83cd0bb6391a1bcc6030c7e0de4684897112f61b7426c84d302a6005425284b1073b19347d343798c0615942b383070656127c2ce9139124649ec288823d10fa1b240e793b284af18fc83b87dd127e182430389c912e2463487d87be83fb0a8c238967883eb04d41d6835f065208bc31f8011001e090c161834905d607ec0d684030822103c6558e491bd2159c2b285630c0e)))) (q (q (ReplayFast.packedGroup 6 0x10641cb87df1f35092e02286b51532193c0668f63002a0a3476b411380ce327405c80590096173403585f31025019e03480670172044c35a866900b202cc2f880b90226031c1518461009611c435a8361107614ac02282d706ba092c22cc019016608f4177847f088a40e4702424b80d238e4275824a822717c41b08067016602e402c804b06ba044c22c8470822702cc2f8836100b202e4025835d02261b0441d845b0546118471c815a88c3158c683824288b7019c22cc5ab0752112c40944499cba5a3a1d4c045255e208a089c0b3045e17c41b0883b0a5601a403380b900b2012c00c823d05de0d7422c83a9007a204c2a0864b0892112c23f811303fa022c09d445986c217c403480b900b2012c022835d250a1124409424b8c9e526c37d90d9049510062759316872f099ca7b87bb0b9204ca1b1c4f10f750d8602586b6867722b416c4339a4d6206c318881c863f471432786f309e213cc27587bb002a4dac06b42db86163f6212bc763129903769358f91129a206a066c64f0f121582044c0cd0de500b601680890a61034e3798963019b13ac03540b3819a02e400c8363052a016410c825701a603740638e790d4a02ca069c0cd0172016410c80dd0d8e2fccb1480d32a9d0a8629f807084af012c2d58141291d051e2f88e38819b00641b18146809702e402c804b06ba03341748094838702f42c84095808a1b1c9428299049d016600c8157038608f2025c2950a56025416b823d019a152437f801901720d74025805908fe1afc7918445035e092602286ff043e090c0a08d070b0e01ac23e82e305323f94127824512ca1ad40f88c551a7208ba10fc32b0ac6159c2b282a3018e08bc04b82491a2e25ec958865f1996074c2a58622835f0bbc49f8915127a44d44c889c712ca25fc3d38e051782197c7dc86d719963eec067c1d31261016605c8019019a152404a852b00960d745e580590be605fc0dc8045019e069c41184cf27c216942e7404b86921d141cc86b5018e193c15184710095061e7598d17195e24fc88c87fb20123e5c2b48057062a247c242866280970b5c15c8959047a0cac37f804b030e345c65791190ff64a3c8048f9700ae0c5448f8f2a830f1f5c4a389c70d223e446999245089e0cec492846b0b45012e3a282b9008a08f416b86ff06ba05f44c889c710361d44025824f05960b8c3d7874f0aa2148426b417d9a2e32bc3bc4095819a006405c8363052a02543078e78812b033400c8363052a26a40be847f224a427457380b900320d8c14a8af5019a152437f8187073e064c0158e05067202540638aeb1a7216f44b885411a2e05048348dd6832727244e389cb10c225ec7558dd70cbe16f46658c430f4e1e9413e8461054206fc2a982db122d061e56f8409218633c480c89c90aa621846eb85bd057505f605c801906c62f2c0bf8147a23e1502067c14d030e033c279806e819b03340ab80b9028e15040be8439084d05f60a38541019a055c05c817f22c5051e05c86c1028d05de3a381b907ca19aa0a3c019019a0d8c05c856f02ae087c1ae81470b1a04ec0dc849d15cd051e066801906c64ba209dc0451046040409d80150a5e06044cb40cd843e195c00c80b906ba08f4177836104660a54295814705d21cdc3a387390e4a0ae40dc861508fe057c119832b0dfe08640bb87bb075a02941e989d727be24044e38d671376064c12a825b04b220746778fab08861284369888d115e1f740ef85f9015a03320bbc1b905d21bfc2288459079a0f943d987fb1ace0eb44da860308e2240464781af04a2207400a91d90021051e14a852b003208f41b0823305de087c37f80b906ba0b5c27b82b906920af40a381b7037200548b182dd08fe05dc4da8c8f1f22381418f860302fa174428b84fc82ef0ae43fd8397079a1eec229414789ee0a5415e82b9047a087c37f835d028e271c65780a50ff60eb41e68256828f13dc14a82bd06920ae416b852b003208f4177821f01720d747c8817705ba005418f85d108aa051c20483ad07ca4dac8b1851708fe381430185dc828f00ac40f83290c06458c0a385ce863f1bfc20187bb0056207467783ad06521d8c1f584a107a6275c9ef890122c6228c46689bb04ee057c7d5831e82ef116c22c921f0536100c3dd881f0802180c0bb85ce863f438418f44f78e5a0a5410f84f70a56006411e8361046632fc0dc83fb2c86100c00c823d06c208cc17780b906ba01143608427132e150400a8101054611c42b1828d0a7113de14a852b0e5a11fc00c823d06c208cc65f81b90d7e0fec16b86ff06ba11542288805059635c421241018202208a212d0c3103610941d641af836e3b5c080829b2c1606ba21bc0450d82135a10fc295043e006405c835d0a5616542ec823d06c208cc36083a90a82147465f81b9086e20140d384d5808a12c47d884d52042301429d84f6886f06e41fd808b0112115421b936503063ec228ec6c1008a173437f82b9057a176c94789b5191e199c3a583af0a3a14848984667a2c606e4333881f1fc6100c1d683e508a9199e30184f11f62060c27e45dd8806174427e45d98bba055c2ec85948bbb087c4d4801906c6055c29580b9197e458c579847f00062bac35480450b9a1464542806a843f1bfc39b87470e721c9414a821f0b2b59941a4421f8a5611fc05c86bb05d2) (ReplayFast.packedGroup 6 0x7c47df44cf9d5a57f42fd8f02894f2cb456394991c063332214c007031502161838edf0c9a130c252808505b2136c21493da810b04d44038084893b1f7c7b5830a83af18e438681d70cbd121e2f8851a890b09a426d447f92f6345c6eb8623199511de06383e887db0fb44064135a6ca04d42f98cbe88d7474c362446794722c62230c4b517ad03fe32786b501fd0b1e16a82c6838b071410143f383b2438a0a5c14b0b9d0b1e1f987ac81132f2c04441518c921aa41938cdf058e054222ccf950fc9111e2c28cbe8253381401587550a5a0664094443981ca4562179c8cb05fd021e1798086854313bc15043ef89e60a821e8c5a70b5212ecb14437389d601bc025c04b02a61dda18bc5870916125418b91a526ce0c2c0c0916710250c5e18b83ef05e90c5e7d6831580ca0bd2172c2e50b1d04a60948c4285cb01bc86885ce851b0a340f986ce851b12d423b8db30d6a0a32162cfdb01020cca10dc4e70101019e19b801907ee019c40941818e9201ac78c858b0302204a108cba109323a94360888502261a9480885d7001e4c1c15c87470c9a42fc2ab95fd00d616a42af824d0c0608e478f87cf0ea220947378346827b2524024402f85ae08bc366800f052a0d1c10889c712f63fcc26c89c91c4e21842f8863f09fa180c017823d07ee204c3a082130cbe34e4b36821b01f20d7a017c5f105ae08bc366800f052a0d1c10889c712f63fcc26c806f027a13f4301802f220627247138fab10c20d242d582430c7e13ec16283ad1c721d041098e370cbe34e4b36835f039a07c41658045072a0912162c8fd0656095412d904323320dcc2f483d11e49084614a834905ae0d1c2f886cd045e578c702937b0546180c20184fd0422145c2738e3910260eb41fb84472186001ca5482ea855316ac64e42158282085464e881f0c0613f42898586842b085440f42a1891621ca14dc06f18660f1a14bc14110263eb4399814d02ea151427987bb118d085630186050282204c2e784fd042a13649bd93e5177e510474c901916810846405880f053613f42e78c292c15078e27884fc807b0d1c32486a7096a1a7426e82c50ea2003c34982a905720a5c4e482a105d608445e0881d03c60eb4201803d07ce05341e342a18c921a9c25a869d09ba0b1415042978c921a9c25a869d0afe08cc26e82c5052d0aa632486a7096a1a742bf823309ba0b141a4928f13760a5e7d5829705431a542724297839a0bac1088c1703ca08f2146cc770b4d091e0078329068e08bc0088ceb0c7e527c6f9811b0daa440c30482a908ce1b0a110c6db0dae1da426f41878d8e091a059c7df0ca6484a038c32d0fbe463c783406782e60d7c1b282331e26088202cd29f0949012e0e584a480330d7405c801900b2012c059832b047a0bbc03382e900e20a8c14a852b069211c414681a70872011401686c709ea49fc1508549250a11241178847052e0ae408e83ad05ca11fc00781872bc50a36059807108e20a542958067003208f4177804b00b202e43eb8635005a14fc27a822f1cba41dc37a8328839713cc32986f2836f103c3b78201126d04060ff81ca80e302e403382e9016608f4025805900320d7401686c70a7e13d40388101069249fc3e78e5d2a36210442385310abe14ac15c813b269600e40078011033a0eb41e384a517e63db42a086032175067605292de80731be467c83ad09e60294b1489c7007216a209dc6c70b9a10e403581b90275019e0598067003504060db810082271a9421340678166019c15c8019047a0bbc19580590172205c089800f0d7e06742a48399088a031c15183491be2061e0c389c6833b02cc08986bf001e11fc03382b905ae016405c8019084e15040ce824b1efd0676238823d05de0cac063822f069218fc92985db0c12181c4dd8d6b25821964713840f033a34220aec4d50275044e0598067057202e4025815d02261b043258d470a82092e2ed83488227044c0598067102e016412580b882bb044c0598067102e016405c815d0497092c1cc415d8226019c059804b00b2006405c86c10c96351c2a0815d0497031c238415d8c961b046a385cd0cae0ae416b8817008a08f4195835d045e1d6c9e083ad02ba207420182bd08e2092c0dc851900d63a0c135c4eb2929092e22a83e50751057617789c9138e389c657898d19ea06343fe82ff06620c5c7978f5d024616743eb85e903fe1a32089c6cd0166019c15c82d7102e006411e82ef0656016405c81130b26031c1cc822f0cae1a943ad8541103627244e38e27195e02944c68cf5031a0bfc19888cb1e5e3d741a485db08620c5c18a81230fae15942f481ff03961a341308077094d048e4a287dd090e160a089c0b300ce0ae416b881700b202e4022801900960d740d382890a920e6438986b5153209ac08987f91cde26d43a88c8f063e3f8c1d641138bae03342e781230029019e0258067193a204c0a082950a56150402c824b0226180c0ae41138172019c2f9806b00960d7402c804505c6044c12580c7089215cc0e68549016608bc31b82d70eb604ac146881b13922184976428d8096205c64e80b308b2056c146836120660052125c0b900ce17cc03582e3102e044c64e80590096011405982d706ba0a8c238856308b2092c0ad844908b70d84819839686c31f7c32984a507910a362f9806b0116)) (q (ReplayFast.packedGroup 6 0x11e020801f013a07840f9804700fe0dd4112830107ee07ac29e922f0522042c1b3808b096e369ca8441e18082007c04e804700fe0894a0d83f703d601a41488367097a0fa4aef848b0519027611a801f00fe0fdc04e83f72652506c18081e10fc23c8c3a486550dda48b204ec6b5013908d603f824f003e0894a0d83f71a6e2f2c11a80d19d62034432984f30df50a6614c82cba3d2290211ac3f7003e34dc11a8fac85270fdc07081411f5902c6058829281d30894074941a85370dd4180829923d20d9cafa93928533193c7588f132065093e00f807f2836089407483e88327105c8fc407f803e01fc0c98215049e2c5a0c9c07f003e064c127c007039307b40204193839201fc00f8193042a58dc56f95230c721c041b68dfe8327093c0e4801f00fe0a6421f8edb05362c6c380819310360aa63018da92c410a6e03f8215003d0a661ac8040849f072403f801f16b62d7c88790af15ce18e48d08acd00820d642548b5c842b316402041c980fe007c0e48215000e09160f681a6842b072400f816d03150726094807f80fe0fa20b6c41713aa0c1c7cd91f904d2024c0a9814d094a00545e5806b0ca61bcc2a6848681072aac1b78ae080ff148c03f8035003e020c28b8041029305248f482f50962019413295d48107020c03f816d000e545a0b6c0830fca268c64782150806007c0a4804082ab050424584f30d32163a0a4c37d29520c54132408380fe007c19b89fd15622c54573800706de46643f289a51a3237340a4808316b905263f289a3191e3f1c4d58c0f134a345c4a986371a1e34e408d85ad081a23d438a8e6a81070df407f407f803e0f9c20b89d5234a308403f808306ba145c8dc8f191c7219c43a44083803e105c18391f904a227548d2807f010630842b787e5134a26ac68b8eab029216142ac85c31d422ada0a4c41707ce0df448e91b908a210fc78c82cb1f3e38e2041cb5f1562443c5738c4306de116203fc30713aa105c1f38f9b1e323eb42c7848b0291007e0418037003e2d84120801f02aa006404182a900fd055600f804116c2020c0058240803f020c01b801f0106045400c8eed0fca26944d18c8f179e05b40aa80350b7a13da0aac083022a007c00c8eed0fca26944d18c8f179e05b40aa914302aa007c214801f00321f9404181151dda26944d18c8f179e05b40aa82190fca26944d18bcf191e23f48f1926b12a21284227889f117607240c5416d95fe2c54020895108122f042c980a882ab020c094c00b0081007e0418037003e04a45b083e701060064120807f82aa0edc37f807e82ab2db41ca814110261224290874905c60a64022824f048a1ad40f8843f07fd04a600f8b61052e090200fc083006e116c00f8b6b1602210c041801902522b3c8178d051356180ca208c0f29da0f445b4412996b606fc1ca8b6b07ce050440980451a0e161c3a4848b05c60a64185824f048a137435a81f102aa272200fc45b010604540948037205e269468b80b5003e16f4289401f803240bc4d289a3191e25ec1cf856f0b0a05042778b0515da478c00f4129810600dc22d8019073e1f944d28d1712f626ac75589a3191e04a40b681bf8b7a1bda0b6c3e70282085440984031e460a6c2c38db709160c2c9ac412996be443c8578ae71f72310c6fe81bf0251045e5e5864f1c7203342f8839700d5007e3f289a3191e49ac5e789ab198e1fd41778e3b03b2066c2218c1b02da240c1ef827f00aa007a04dc4db0a89020e291969b0106045c04d90150fca26944d18c8f0a3a478c2958b0515ee00ac23f892b0b6914ae0418117013640543f289a3191e1474b07860923c6269493583f1126611fc9854117ad36045c57f85c3154d0ee61fb81410a55045e08b83e8824b193c3f081251e0d045e04d90150fca268c64780830772045c10a84092a2d14ae6cb8fac822f2f3c6478ab1162a1584b1f8f351782193c59d81f10ea217bc08b43b9800e23fa041d69b0a4614ac2b9809b202a1f944d289ab134625ec6078c8f077216345978b5f0b224ed418183e7010610e478991f68b1b00ac3aa84030f02310a1dcc09b202a1f944d18c8f13563aac4d2897b1a2e14ac1818573073e15bc2c2858d042a100c5e289091d6247dc07085950c0605041dc84fc8b2b268c6478e052615164621f8edb18c516365af90af1bfa075c0e881288b0b1f944d18c8f134a25ec5668ad3199646f48f182ba8a570fa40a0852a8ae70a5c1f4456b87ce0c0c986853b0be617c403582671f36213c2208d648137026c1f441c9a1663cd463e82f7081207222b0caff162a42cc5ae44f789ee2cc22a5c69b015e3ab4971854989e6134a2a2c1e30b9e054c00a454187ee0c0c6aa86e11b1d0bee27982fb08f5116e29d83e70be617c45e5806b04ce116a29dc3e710263eb40ba84f309e21ba418587bb23f112ee32791f10fc2049625d812481370104298809b0a73050429584b28137010429880190fca268c64781410a5614bc2c5962b234a026a11dc3f7071202cc7d680e10476045a298c5ab01c7038c27c452f8d6a193c0a1452d8ad61442295c3170b150a5e1f38141052e16147d6451da28a2c5228bd65b0a15144e2898b2a89ef33fc27b4513965e2b8437b943289ef2cbc6cc802a89df381466586030e051376702802b0c06100c27e9359252d135e790858a89ab) (q (ReplayFast.packedGroup 6 0xca400780af0426019c11780290ade007c15182d7069211c46e1902b012e271c15d803c806302bc00f82d700ce08bc3ad801b04260cac0148219069211c440d89c9139621847138eab251a07c401886ff179632d40af8637009e1acc32e4031852e05540738141209e3c5c409401b803e00c400d406d803e11ba018c01f05ae019c117806d06521d4c00782eb042600a4151832b04320d242388dc31c9206dcb3684c9139207fc13a8e2705a2128c46a88d90eba00c483b40af8052069a036c01f0036007c03680af02fe05041a640af805211c417582a3046603c40a0829704760eb4313823c80db205c00f806700520a8c121856308e2116c0ad40678052019c10681390ca2068c1bd4067803e006c00f821300ce003c1948445021e1ad41a4802905460b5c6e189c910c201b41ca80450b5605fc367806b08fa0b8c7b2866280db00a41bd40678d6a007c1758129068e043c03380450b561b3c245806d015d019e1a48029054608cc0788141052e019c21983ac821f007c042c349005201fe15185b1048500a6014802f908e1adc39f8d450dc6366a014c02907ee00bc298932905e900f64bd8cca805f00a407c83e880530a54014801f001608f4017803d048607b400f832902a208bc31f85fd06fa195c10c83470d7e003c1a482d70656043c1d682f100fe27244e389cb1f561f744bd8eab2206096c12c82550bd222bc46a81df05a235040a787aa80ff1b04675881d0c06100ca54864d095a12343f085af0cf611ec768810b069e4aa4276826f09a2005411c82c8807b00a40058141010900be014801f00160ca411e801900fe00f436083e9072a00bc2e6806b037204bc0c1815c807b007c12182eb05de0d1c35f86a90c9231940f8803d1bb219ec33c8743027d01fe0448029805201fc08bc1ed07d1043e1be83e7082e2754183896923f230848dc826c80ff007c16b8213068e002c35f8329069200a41218445001e08f417581af043e1ab2014c02903da0522014c01f0426002c222834706521afc007823d05ae0bac03f822f035e16ac64e8141030200a44098065072a092203fc0c70a72002e005801f00fe07cc1c8400b80fe002c00f810982da0e42005c01f047a01fc1af821303b20d1c16b87f500320bac1c8800705de002c1218109045e07ec32d8d39140625c2084c01f00fe045c1c8400b803e0bac109835f047a0b5c00584bb045e1d6c084407f803e043c0b683ad00fe040c0dd84db1b5101fe03f83e8821f007c03f8243047a0064175810f026e1cb41f481470b9a1b8a09bc01f05ae0d1c117875b05de0d2419582130c6e116c1d68409216637644e489cb03fe21847d587dd1d56254c4ba85e90565043e23b807f803e0d1c03f800b02920bac297822f028200a62d58c9d003e084c16b85870b16204c23e83170dfe4ac41d68965191e42ca00fc295003d005e4ae883b084620bc2a6801700523e0c3cc8a21097e0b74a05810f232100a641d837d08462574417854d1dde4a743c7903f0a9e06842e8835524b211548ee86fb0a2a327200bc37d12ba00a41068016825320ec35a850480bb0dd418082990535007e00f805d28da05041e54085810a12ca044c07f084d017602e801f01120adca36405d803e51b4044805d003e2e2c5b98af502522e1431c87012342072456d41298112017400f814102da04dca95405d803e0064094805d28da11f42444129803e0224094946c828f0e5435b881307f6112c1d4413782fe0d32044c01f29a9011e327854b0d6a12d463b401f803e07ac02383f7011208ac3a08758826b0e2cb508741028d02260f58037008f0c541c78047062a007c1318429003e07ac18a8047026a02244e48137045a16f47138b2d165e395c85281a6826f1cb432581f302c220a400385fe8113011c0f5801f04c6022400382a91c0a06fcb1b84670e5a04da0dfc75b103504de1bf80cd0f8247a4520848d01cd022600f8047026a0c540f585cd0dc60224309881b0c0618146d485bd16490226396822d0c96462c1278c9d07f20fec2758089292a473451081e2826b011c18a81eb048a011c00f8263072d011e18a838f008e0c5409a813703d6007c0d3957f0b7a15fc2534047826a04dc00c801f16be0e5c3f289ab1346303c64795410056011c32484030d4e12744898678826b04dc00c831503d6007c2e686e3026a33fcb0786030b9e13f460292a9025e146421b4135826a0c540df4135826e00640f5801f16be173437187e51346323c28e8e39008f04d47028603008d04de00f81f3062a07ac09b842883e71cb429d86e30be207ca09bc64b0b9a1b0409b4397a1562b9a18ac141003e151c0f542b78282151a05dc14100fe462c64e849b09d602ea0b0c5cd0d82011433b8161091a56f2131c9d5060e064c0a68153197e38e437185c904c6005425284ab07390a3688288f4826f1b8c09b424f8c963b7c1be872d207e462c64e83f9087a465ca544241a3d20bf20f5c1eb07d108d61fb8c6b0a820c0c22083c501ca05348e38cbf0dc638e20f9c64b072e13c42e941178a7617cc08b41eb803e050438b4137826e462a03fc64b0e5a381a023c805088d007e00f804716c201fc0f583f710fe09020f5c047003e01fc0f582152c7107ae00f81c900fd078635a835080ff5a6c023c07f003e011c07c8041206a284a04ec2b72725) (ReplayFast.packedGroup 6 0x1c57392d920120c1c20b80291cd21fec2f083cd0dde0f140eb814d005e2bb2014c00b15e6009637f806d0679006e0b8865f26560a0c2cb40178016006c00b8025052a0e62012c29501620a540058017068e084c15c801b05ae1c4c12183490bb61fe44da8c8f137a3aac4dd894510c208f41958083004a0bac1778f910119009600580170572084c11e801b05ae1c4c12183490bb61fe44dd8083068e0214012835f027207bc32783ae804b3eac43081d900520092058c017068e0064109801b05ae090c11e801f137626d443080bb0162158c0f782a28177002c00c823d05720d7c1c89229060e2fbc19440b1923a04e41d6863525050236935804b00ba0c8c31485e30906159c0618582810b002c15c8713047a0f6c0648863077a24741af402583b2433487a802481070f640ed914680bb128412b8d211381007e00582b90e2657943fd83ad079a105c183801f1df20f0c4b2832904a225e4046401f80160ae448e8ef906be48a419440178016006c00b805d0036005c005829512bd005e00f8ae1002e0064041836d06b2069a00bc00b003e2cd45958ae100362cc44f88b2919f61f942ef85e1134a26ac4d182951a2e32bc0528cc7191e2f3c59b91190316478c19185130dee3be457c80171f22128200fd37d0036447c042801906da083400f83091cc901de00585f680bb0a5473a403980ee3eec163401f80160d7400c836d06de247409c8309041a03fc32892690346100c55f866f15723d1cab0401b852a006c1a3801f003202c411e401f852a002c00d823d04860fa40d3806705720d242ed82130f420d1c368822f0c6e02c417580bb06be1b1c174853f00ba011427a839524fe1124a8d81cd269600e4007885b003e26ec2ba8fab063902ee31b850303b21f0a058c1a707d2025462c8005075902be3c19156805b023c02e802c811f0df4047409d9562316458a40978016537a00dc01b0032027404b8ae0813b006c00c911f012f0db404ac3e90c3a069a047c2df0271006e00d8ae1165625ac00581a707d22cd459489f101122cb43f289a51356268c65780a5181e323c5e791191f2e062c53487b91c76316457c4089886a069a00dd37d223e02142de8b5d052a002c31b85bd13fa2d940d383e928da1f9400d89a51356268c5668caf181e323c5e7861d223233d408d957f192a1ee2042c00b223e0fa40d385bd018e2d944fe801b159901b63ba831e80cf0bc417783ad18b20baa02ec2e9072a0252027c5e30b41012e1ed85e501920f3a024c3db207a399a01ac14d005f3e84025401f922a259447085810cc5006e0ec9063134a345c6578d192172446467a858921ea0bfc0128386802f19b406d8ac28017002c00b83b90016005c1fe800b002e006c1fb802f0282007c16b88671026003c1948213088a0d1c01a87550606012426e81cd138e35544bd84410f021b5a00dd09300d9005e00583f700ba005c8c586e321ae079c232874c802f013c005805d010a0d1c00b835f00360bac1948067075a00bc16b90c31392389ca76822f0d4e386c708408587ee37e4036406780ba002c09a823480bb013c121801706be006c175800b0426017404782d708de0d1c033805f075a022404b822f010a069a04bc75b0c6e32aa044c08f08de0d1c00b82d706be0bac3eb856305460214117875b1c5242ca042d30d002e193c092854307161f844028f07076a0bec0e584cb02563a8a033c05d0016005c181930d0a7615ac402838b21ee03446c7405d852a013c2228329001e084c1218349002e0d7c00d82eb0656002c1a3802f05ae017402f83ad081233c486190190aa615544e489c71bea33944f581d102b101761fb83030092073487b832d0666039466b844108720fb2024cdf50cbe56ec2c6401d806e0fa2005c04f08de002c00e80bb003a013c1a3800b002e0d7c00d82eb0652424c16b86bf0092050421240499392389ca76875e803b013c0058017003a0a5c1c8401d809e08f400b835f042607641a3800b0692003c194844521260b5c7508df512ca370c7028c5512f20a8c3018bbf048d002e14a81a7009e002c0278347003a069c1f4823d00360bac177801706be0064194802f05ae0e442bf8048803b0a540d3804f003a002e047800a809308bc8f382430aca159c17582ef002e0d7c194805d05ae07dc007822f0efa06b40fd809712e225dc2088049089e346419f81cf10de305c87c405d908e1cdc7a0401d809e090c11e801b05d6005c00c802f068e0ca4222800f06be084c0ec82ef06920cac16b86bf03ee3fb47508df50af63e4440d85670aca25b44c88607009223ac167801d019216ea027c02f003d00f630387691a0900c61f486df1756040c1bf8357211d006e017801a805318f432f401b8052006c11281e706ea0c041fb80170dc61cc4409874108f20dea014c295003e006c00b82630721006e14a801f0426005c1a482d7068e006c1fb8225039a00a435f800f065211146fa8dc3103a0a8c2018837013a5082014c01f00360c0400b822506ea506c1fb805d00520a8c0748a13016100a61498593034d006e00f83470426005c1af82d7047a0e44183819304a2006c151800b0d7e0ca475095bb1885006e00f823d068e084c1a4801706be0b5c00d91010651006e00f8109002f00bc00f80850112007c00d8029002e0d1a014c01f0062))))) (q (q (q (ReplayFast.packedGroup 6 0x241c44989a51a2e34649ab872300a60f7c18d80bb8b86063a05ac00b17222e0ca7c810508d2373a042c00b16f60df42b88cd503e2505c18694f880f7002c5bd87e5134a345c68c805d0fb64d5c4d58c0f1346323c536863702362f3c47e8b6516423e3c1f580791146234c03d8b0b2b723cd463e918d03fe07e203dc00b16f61f944d18c8f0c6e26ac607811b14da2d947c783eb00ba164c10c856f066e4414158849f1756171a030c00b16f6046c22788bb07e224cc5c194f9046d01760058b7b0fca269468b8637208624fc59082ef16160df420b94a912d215c466a81f10216505c00a875129f20166210847d13622ec2014c00b00262dec3f289ab0c6e269468c8d1715e6285400b856f15b256bc30f8007294e383c37f850d00c20bbc5858029006a52cc2f58372805b1c7c3fd82830cbd00a60058b8316f638dc3858c85142a303c082845f08e5004e14a80128037317426a84608027004c00d800b0f4209ea00dc0170052004c05d802d00ba15bc00d8b5b16d616dc59e86b5019231740a180591efd006e00587a1299e086467d87e50036177c4d289ab1346178468b8caf014a3aac6478ef7131a478c1c2805706462374499805108fe1ebc31580dd00f5006e00587a1299e086467d87e5134a26ac4d18d17195e02947558c8f179e3bdc4c694e7003610ac3ca87d90a0e27043d7807b0ec61d840288951047d00b605d80130052005c00287e5134a268c6578c8f131a02d40428b5b162e3e5c8f18b5b0fca268c64789a5195e0fbc18580c91c1a207c20184a5078a0f3473387fb0bbe1bfc7408189005903263018bbf2881021605a8029002602ec3f289a5195e263468b80050e2602148f787fb07b60cc47ae87e5134a345c6578085002e15bc1f78f2b008247c495e40b5801600a400980bb0fca2694657898d1a2e1e8400b856f299e02d442d8ef71f2e177c1988f5d019210bc5b540c98fca269468b85850187076479540bb80261f944d289a31a2e25ec64780b10176002c297859a8177002c00995390fca269468b897b1346323c058801707de02ec8f88b468177002ca3440b180162dc43d08b83294647d46658e0500560aac29984ff033221aa03dcb1b123a2c12009c01316ce0c84005801316ce28645b98b8b172200a400b856f15b654ac0ec87e5134a345c65791191f2e16241988f5d004a3caa02ec52f008100b6066868280270174009807b16d9004e02e8029005a01ec5b0804100261f945068681134a268c65780a5191e2f3c88c90091f2e1fe458e83230bae24745838f910cda03f43628b7f0806026c3c5826923b1004e0208b61141a1bfc19e871f0e3a004c58387e505de26944d18049014a323c5e782ff163a3e44336831f08861d443038d0480f701b4020402d801601740168b8880c7102479a8cef05f2018a036c6af11c62efc25a8c5d00f6082c26d402d801600b42e3405d802e01b40058b7116da1f944d28caf00ba010201ec00b16e21f944d28caf0ff60f644d18c8f12f639a42f085df140200f408682a70c8a3a02036c00b00521a0400b856f00da2e24506934115aa2d843f281d9134a26ac4d18d17195e331c6479229223202147cb90db16fe0bfc19889851eba03d4221860710361d4418f86ff1e5501b600b804100da1f944d28caf00b901b60058007002e00a456c95af16421f944d28d170162187c86687d92a8e11f40cd806d017e070c7d040b180161f944d28d191642285437f806d17061c2c03082ef161631642e34085a0121624566405d860a238c62e885b00b33c8463d405581ae0052017c8e309ae3172006c1d921b60b4c1118207001a18f420d402980161a0400b856f15e627945748af500522b7402c8219005e33ec38987e5134a32bc3fd81711346323c9358bcf13563aac47e8d1700aa177c7c8808500ba0a0c48c8f2a805f01640148af515de1abc10c82e9005d02365e086d704f21bba017c00b15de2b7457489e515e61a043f289a51346345c6578c8f179e00bc3fc87fb0bae05c457385df1f22021413982831bce496c32f8adf15da1f643ba8ee523a60c7c03586c5029a05d420186e9026502163f289a3179e323c4d28d1706461bbc45c82f708123cd48e982f9040901660148add15d2005c2b7805900162bcc67d87e5134a32bc38987fb02e2279457a89a3191e49ac5e789ab1d5623f468b80550bbe478c7c88007089e1bbc7ae82831e5501560b8871300361f6431c863d12a2017444f88cd120a25042f3805504be0f7420484c518f901660058aef15d22b043f289a3191e26ac66389a5195e345c0148add15ea27945798681005e39a43fd85d7079a05c40038ae715be177c7c886ef0506075c86d8aed0d8a1dd4201831f1f4205348ea8174805f002c5778bcf191e2b745748af30d021bfc19e87090eea0c7c56f8eed08122544235402980162bd45748af3002e15bc0148cfb0fca26944d18d17195e323c017800b15e61c4c3fd89e5123a2b7c7e3805901aa478c107881e80b3002c579871313ca006c31a8138805f002c57989e515d22bd40148cfb0e261f944d28caf0ff605c41e689a3191e25ec2eb87a1057a001c57392d90bbe0c1c20b915707861bbc2778153029a0ad41398aed1d4601ac34f864f063e024c290805880532bbc047800b0fca26946578d1715de2ba44f28af31582) (ReplayFast.packedGroup 6 0x30dc4dd80c103b62184314405d8e3e1e72014c3d305e2178406283ce801b0a540068ae900262da40148b6d16e653445ad800b1a1e2dc43f289a3191e206c0cc89a5195e26344d58c0f1d56280453485b71f2e0a947408331055e0166492819480530a540144053806a00f41b1806e805300a4020403d81ae00d49b58133078a099c185806b09e602f40374029801a2d6c005800d16e62dc40098b690fca268c6478a6915d226940528b17179e005c2c987a1140200f401a804316024ce4014883312a218d432086430942144405080d500a500f60058b7116e6270c5b5833d1a0a182401e404381ae00d4a594029801600345b887e5134a32bc0098b6915d2005c2b78b01267200a41ec87fb050a306a014c00b16e21f944d2893f1346323c5348833179e25441f591050886229425088b1111e32bc7cb89ad12b626ac6078cc71a323a0437285df0ff2142401481df017632f2014c49103f608a43198345023206ca006c2950016004c006827b26c239e43f289a5134632bc4bd8c8f179e00a45bd8b770192029488c8f970e2633ec8f18ff50ff6175c1e684ef16ea010c04d80408087022c14f8269213e17b471d8b028053002c006827b00261f944d18c8f1356303c53686370236269473c93610052534c682881d069618241f8892700860e7c3df82ef0b3a24fa021c00b002600343f289ab181e268c647827b0c6e046c5369361002e15bc73c802929a6341430483eb0c0a517c343881d294e3fd410c805d08120a32014c00b04f61f944d18c8f1356303c4d28d1719e62f3c6579361014a44647cb89591fea0e8471d8eb700823164b4d400d8026005c014800d00f6010c5b384070fca26940528b231a2e33cc4d18bcf1356303c66380db00ea02ac56d80b5161a105c18380591b562e140f88767282d02d67c9820108e902ae31b81d913fd01d631b87e5134a24fc68b8caf005a3e5c06483851316244446983311eba0bfc052856f00ea27bc7f740758c6e1f944d2893f0b26224459189a3179e26ac6078d191a2e1e842b786cd04c202d456d8059161a01d420187bb0682374429381ff01561dcc7b984cc80eb01d420a83411ba207fc05584cd006a035c22e82da80eb1b3449286370f4201d43b996470d09016620b902502161ddc02c40db85de2c342e18c59157d032638e80998bbe39a2021c7e5134a029431b8d17195e00b40098cf31346323c4d58c0f1a32005c2b782ad023629b40218f9707420cc41c283bb05fe18247c88891117624944698ceb04c201042c98099016a441410196471e2902d63ed819b016a063a04cc0170fca004c4d28d1719e618dc657802d014a0ab44d18c8f1356303c08d8a6d00863e5c1d086091f22207c020859308060cc449288bb127e0bb4043845d013208640e28f15093e209c958833d01b65754776409985da005c40f84030132032406dc0351fb2035e2f5872906e5032619e91a10b7102661768eed211e545a021c7e51356303c4d18c8f14da269415680a50c6e345c657802d179e34642b78795162a2d7c0208043009224fc1d0838505fe062471d88d30eee2bfc130809d082e02d4566805986fa0264a548059002902d60ec887d190a1ffc23184c680871f944d280a5162a18dc68b8caf005a268c64789ab181e331c1778aff016a0f6c0218e66816b0bbc57f80a5162a105c1768a6d055a1e841988385010e237422e82d32ba640941ad83f3159901ee014800d0c6e1f944d28d17195e00b40098cf313462f3c64789ab181e005c2b78af515ce0ab408d8a6d016a1f6c1c0859300f62a042f08adf10b61ff41e6803522ae2b744a884a107d603244588919220a08640ee8b9481ab13cc068c60309a5032656e87db158218840fd834508d202ac2b640b595ce003400987e5134a345c6798caf0c6e00a449f82ed070201ec54085e115be216c3fe83cd014f00d41e282bf0f76136c042c4f109a501ee5738af50c6e1f944d28d17195e00b44d18c8f1356303c1d086091f1e341456f8c1f055a2b9c1d086ef1f22399c56e80438bae026c01a89e2801b00a40098b7d1afe003400b856f00262bac0208b5d014a2c642c987a10fca268c6478bcf008619b45818c591801010e6579119140a40247cb8323130e1f944d18c8f1a2e1f5c02180f50e123fac373925a808732bc88c8a0520123e5c1dd80a50646441445c83311122010c10287e513462f3c647890d112a1f6c07e86c508260d1405585c301ed010e3ed80bb0335003600b856f00262bac0208b5d140a1e843f289a5134632bc0528c8f179e40247cb911916320c8c17f8331130e00345688043127e18d476d86390cea00d407a80530c06181c269909f09d619b4a598b0280a734143a880a109e61bf424284d2808728141778087160611741be8417295100363f289a5195e402488c8f9706623d7419188d7117221b417f89a3191e26ac6638d191a2e07640068dbf197a0bbc49f86750182010a014c00b0f42004c00b856f15e62dec5b28b910c6e1f944d289ab1346345c68c897b181e323c5e7811b14da00a4020859300ba1f6c9ab807b073e0214585895107d60fc403c91051266234c12e80b50d9a00d402992b108c615b405380ab129e37441e68403078e028413484f309b6134a029c7e51346323c31b89ab181e046c5368bcf0fb625441f8898307d6)) (q (ReplayFast.packedGroup 6 0x13c4185837880f316b48c6406d8b7a03a2031c063005208f4036800701060eb2036c22f06920d1c19580fd00da0e7c10882a308e20284194800f0022578c31f89c7195e358403d88cb00f101ee7cb828700f501b6117834901fa0eb405289c700da0a8caf183290c961c94703406d875a03f405289c71f1e08bc53483d30e7a15bc2c9806d0652003c008863f19d646344eb819d0806102c4dd82eb071a0fc47d587dd29c242c422e888680db1aec32587250c8e124c24d806d0c32180c05e814a80c7018c02040c396ba2d7c3e28acc81071ae424c90950fbe193433284a5144a07a41f183c880c7018c01480c3010654aa061c063000e030a078c7e51356268c6078c8f0f89030e01480830185037662c8417060e3b7c145864d09860b645e889c51022136a041c4990d723a940419307147a47fc3ef84b10ed61992061cb19158a1f944d589a3181e323c3e2828f1635028635d87251ab6124c18540938b8603d2041c145147a3282031c063005101ee6b082fe80eb02f42c54063974240443a385570bd601aa028c4171ca900a614a8000803f44648048f970645006e07e83d3023a359c1758403061249a2000c00d00360a8c1a38349047a084c07e801700520b5c094806300020ca422281551b85000607e82d70e2604241518471068e0d24195856f003e26ec4de89b510c23eac71580831d56323c40f8e0d1036100c3a8807505d6037400081d90cbe17141f780a080031a4478d844f1176110c46a82ef12b21c4c02886eb0f5e0d142aa857901e203cc2f080010b8a13342b492c080eb193c16b80fd123a0c1c1af8f3710c60ad41e6845308ae455c1bf8c20803f03f416b89590e260cac2b7911920123e5c3fd87f905fe0c8c02b83cd0bae22dc48f801f1392272c4308e2b1d5601d417582ef0186235c03d87a71e9e0b4203dc76304ae1bac208834080eb193c20b830722ae0f0c0a98093094a09a4751807509f9007e07e82d722320cac8048f970646037400f82ea80eb0054087900080c70b5c2388347047a03f41d68391014a04744e382eb1c0a0df407f83288053003400d82a308e20d1c1a4823d042603f41958017005200bc1d68025007a0ca42228053137626d44308c8f24b648a4706881b03a60d7c3b4808f05d60bbc78d8915094215a42964053842608f407e80170546009401e8329225a1114195814320123e5c17f80531392271c430925b03a60c4c3ae893e80a703f41099009047a005c012803d065244b41958f9705fe24a40a183cd088a207c0a7840305d6023c183915706be0f0c252922904a211744b289790441009601280fc805f0d1c11e80fd023a001c04782ea805308f407e832b0ade08bc014839f005e00f419480112bc6271c657807a807b00f43fc85d700a500be007802f007b26d4647881f080600f2017c0fd0e3a1c7c384800f073e18dc1958f9705fe232c02182eb05de06dc130802f1392271c3ee875d03a60402017ca691e36110a014c23d01fa0eb401487090eca01d200dc00d01fa084c01782d70e2604240948347069208f41958063075a05641af81d9186e0f341ec83db00360ca422286bf1d4237d468b815d13220bac7c885ba803703f41a382d70e260d7c0ec8c3707b60f641e6834900c60eb4084832b02a226ec4de89b51c563aac647815d05d63e442dd87510035057620b830718b2455c1e18c21056a115a0a8c64f02a209a41c184f3169105661098349025203f416b83470a5e0ca422281551c0a180c5df4155a25a1c4c4e489c71bea21843738fe482a31fe42eb809a80c703f416b95e5014a3d544dd88ef138e0d7c43081ef068e03f44ac871305d63e3c7e38062829f3e44153881b103a181c0e3406f80ba53842ae8f7680db03f405289c7103e047420194e105d501761839025083e35ba017c00d0426005c037822f00ba0ca4006823d042603f401789bb10c248a4036402f801a084c07e80171c2a175c017406d80da0d7a02ec01700ba003400b821300de08bc1a3823d01fa0eb405288ef000e1abc0478ebf05d607c479a400b801619ba0a4c00b1fe9051e00585c68287002c0d44141801609ea07dc00b01f504fe0058fbc8273002c8644137801610c209ac00b207504ce0058eb6825f002c9b0412b8016517a094c00b0731049600595b88233002ca53410f80163dc2086c00b1705042600582bc820b002c58540fd80160ae207bc00b15e503d60058abc81d3002c59a40db80162e2206ac00b16f5033e0058b64818b002c5c840c180162d1a05dc00b0c0102d60058b708157002c56c408580162c82037c00b068e0d2411e82b906561a0431b806f001e0ca4008912d00ea01ec4dd89bd136a2184713897f191e3fac32f8c3d220629b4067881a80f744b431b90091c2a3e5c2eb83850646234c03c86030c0e182427e84a109b23a1461e82af2d3225f203ccceb1c92271c8ad896680eb18dc17880a507a6067476a8971138e30dc08d8de914da3e3c0e988f480df0d1c1a4856f0d9a00a402ec03d006a1eec30880848053002c31b823d05720cac1d682f1014a0f4c4b889c7023629b47c7844f00f2128444888d3005201743fd83bd186e26ec4da82770fba23ec9ff8163031d01761e982f10e3e01747cb85e1136a0f3c6a588fb02c64bda014c00b057208f41d683d3065600a402e87fb077a) (q (ReplayFast.packedGroup 6 0x2d8457f8d050fca343c1778199134a26ac4d1840f009232bc7558c8f131a010c38c878c801b009c0018157005e0092001c295004e1564013837b007e00340138517000a04240a0804d214e0e5c5ae8d050006180c5af815d079a4dac73385d70a3501362c9803f001a009c00380050282300428b8052801b009c28b800d000e00140a08b7715aa1f944d589a3181e323c3e28b7f0c9600140a08edf2c7100fe0028141004e00fc1b78f8902260fa201fc02706f600140a0803f0fca26940528039162900fe01f80271802003400280031a1e100c01c94e1072613cc326807a807f009c002969a8073105c02e94e10c223d12013c027007200fc082829501ee0db4055800501aa1f944d58c0f05de268c5e781fb068a03ac0a0813f1a0a1a2c3018bdf025500fe14a8027000a00e407b836d028204fc08c8d0518b204aa01cc027022a00e414a803d817200140038141007a27f48538b5d16c22bfc56694911a0a1f94687803f033226ac4d1840f181e323c29a8d30807b02e4002803d224e2bac57785b71a0a40bc68789ab009a268a01ec0b9007a01642db805480b32c0c56882ef0fca07dc02489a303aa323c7c891e3213e1c6404c40558172014e3f2875b1a1e26ac4d18d05009b3aac6078c8f0c0e18243ad862d1b960a0422787bf03f6016201ec0b9000a2ddc5838ad50fca0bbc0fd95211356268c0ea8411081e331c6078c8f0a6a01f201cc295004e001c01c836d042a2b7a01cc0050282009c0038337022a00f457389fd214e2d745b0809d159a34143f28d0f167618344d289ab1346182c3df8caf1d56303c647898d09461e7c0248038807b08540028141004e001c19b9639287e1d6c68785b71a0a100cacc90990c1233b414f87be804f0a540e48019043200140a0803d027e033c06a80db1a1e009c3f2403d8392009400c803d005e2b9a01ec1c9004a0014084814100320e5410c803d13fa429c5ae8b6115fe343c3f282ef081e100c4d289ab134601246578eab191e263402184fb023e0b52021c3230e6a0ce43d6403d8392009400c802f801a00142de81130ded009e4d589a31a0a3aac647862d0501009600281410032009c012812501aa343c06d4027803200145758add15de2b7c2048d0e804b00140a08025214e2c540ce8afe804b00140a08019001a16f4089957f031643cc0ce400bacb61ac411e4005852a0134013800b0032010c285823d06d608cc0128005075a17d49c2877f2b7a12e44344005809a009c0058019008608f40028346804b01341a3802700160064021850b047a0dac119834901fa0cdc00b8213071a076401783ad18b2009401e832924b62ecc029404d852a009c005801900860db428b800715be0c1c9c295bd0ca205ba021c22d011d002e14a800b06f6010c005808308e20d241178347047a03f4013801906ba013400383ad082e05dc18c82430bb60154194801103fa0c4473840558d720152026c289034d010e0058083045e0a8c1098637002e0d241a3823d01fa009c00c804d000e0eb402180fb065205f489b40838016010202ac0550c8d013636383508017002c048808b004e0d7400c823d04660dac1af82e9069203f4041857d0422090c2ed804d039a061c10484db00de16bc89c810b2ba60054276807a8117002c013808b0031024600580270032005c045823d004e08cc1b5835f003201bc2d384db083e039c04880bd04c9022e6d484db020631640dd83ac8017002c04a80270032145c041835d05d21aec037808b0986042c05795d3091a01ec27691e9002a0ecc10489b30cee09bc3d98106815f042c39287770396574a045c08b09c9020e20b808280df12b425891e929c1002e04a800b17b1007e6578a811f1e0e82005c017012a009c1b78ab3157e2ac455a80270a2e15bc2c980190d8e002c20b806e801718dc1b789dd01ea596c00c83370afa002c1788971138e29b45348f8f089e12841f58925003e26ec3ee91052c8e0ac204ac0270032040c6d48c5909b6022e00c910d03760db456f4027852a009a03dc4ad1f4d018e37f8e6880ab125c24684a5296500a656380f1165d009e013808900524f9401340458afe0fa2013c02900c601140038027047a0d1c1d68243069203f40d385bf07d216c40338c590d7201544e38caf00f6003c947405585d61ae407e85db06be08bc5348f9100aa0ca40078011035a18fc947840f258226ec2b285671c4e04f202acf9114d207ec2ed807b11de2fd473f840f07d622643d18055079d01ee2ed8caf0ffa01561e6808b00f60b8426d402780c651b4022800700c600a404a80af16ba2b9c58a87e51356268c6078c8f179e030c325872500aa2bfc4198e3b004e2e62057c063008a001c2de809481431f1455140958f422b845968b0f0fca26ac4d18cc7191e2f3c5948a69158e03a40d383e90b86316457c8dc7106638ec0ea807d88861b9403e404580c60114014408b8e4a192c04583cd26d6352c1b981cd0a3e19fa045c07b0c22136c11387bb0ef6281a022c1a707d20e5427a8045012a085c045813b092e093202ac64b0e4a105c02a80350ea252cc40d84eb01a1009e2c98035004e100c02a877b09b6026c050807a80ab1bd437980d3039609a427883e500a9020e812805d010653842618ce326d50286269851526d5020e20b8c59015d01ee01a84d309e6) (ReplayFast.packedGroup 6 0x32bc6f3801f159a357457f402380021f944d28d1719e6268c64789ab181e052458c8af716462b1458a8b17246207ec8bf8f9114d2505c3dc875102be17847d08e6703960f34783947b2a2d006e04280c5019e041409287e5134a268c6478bcf103a3e3c2e180a88013002c004801a802f038c006c5eb1a0d002600080210712086400585930fca26944d589a3181e005c68b8cf3195e0cf476d885b0a46001c65787fb07aa0f5c6478d170ade003432e865f26560bb41cd802305fe2454004888a802f000400387e5134a345c67988fd195e268c1c482190ade1b340138b7d161a05045b390530c6e0bdc0648a81005a24541dd8331070a0bfc88288b311a6077462886610dfe0e6c00b888b079a02b4b0640278d9a1f944d28d1719e6268c5e78c8f11fa32bc0138b6916b62c047d48a691f1e0bdc79a8c7d081212840ff9189113e23340fc402780021b343f289a3179e323c4d28caf0ade379c01383cd07ae02cc3f082ed00662d740c88b0301923e3c30391d3213d00ce3f289a5195e379c4d18bcf191e26ac607801f0742254457f40278fca26946578de713462f3c64789ab181e23f473387fb0a1e1c4c0138a81003e0e140c88b031316181c17b91d30ee22f02013caff0b2e059c79240218002037c92080bd0bd6172a00dc149163227b457b8b23162a2c5c31b87e5134a26ac4d18d17195e303c647802d02363e443dc815f0bc2399c42d83cd1f42005e000838901660ba43f08f07044e13cca4d81868017002c06a80c5016a033c31b87e51356268c6078c8f14da005c00d8092803300043f289a3191e0c04a0b881d03e2100c1a94017818a02143f289a3191e3e3c4d58c0f134a25ec19b821900c2000418084f9083e17ac26d851a8017002c3f289a51346323c4d58c0f0032005a00dca13000100660008d1719e632bc180837500260cf476d885b001a1fec5b48b7316b62dac1eb83d50236177c03c401380020c04009401780020c0458c8b23158a1f1458d80139fb60204ac7400b8fca26944d18c8f1356303c00580011a2e33cc6578377060213e420f84fb0bd6136c28d833d1db600343fd8b6916e62dac1eb83d5023601e2006c001195e345c9448b75170a2d7c016801e801700041bb8301162e13e420f92890bd6136c28d8b1a800f0c3c00040058496090a001c06d019d000614a8013000200640038003069200141ae823d068e042400b82a3001a0d7c1c8800b082e0c1c66a85f52bea56f401984b9024e1a9c79f40178006004c0038001003206d41af80210015004e14a800301fa001416b82130e26000400c8007047a0d1c0098471002e002c1af891d00360eb200bc003002611c41a38213002e000400c8007000a0d7416b823d01fa07841af8391085a33542fa8329054256f2009c013000d008662c83908027000400c800303de40d4005835e800f0a54001822f06920014094800704861a8400180070002006400981170721004e000801900063164005803906bd001e002800305ae0d1c3ad8349000e11c400180fd047a0d1c1518df1138e02941d68caf06f6126400080191d2a051401040078006000400c801304220e42000c295004e069c0138007008a0002013c00727ca0002006c0fd123a0c9c1d6875101b1001e0008003069200141a382d7047a0cac07e822f0eb6001c1af8391001a0a8c2388df11392271c4e585b11c56389c6578eab048625242518f97131a0a9424c82ff06621d7404387dd0c6a185c1758e950043000c07e81370ff20f3437f867300a1003600683e9001a0014001800707220d7c1a382d7045e1d6c0848001047a004c175832505de07ec6ec8403000608f407e80051d4a126405f91a50b0e175c1e783cd078e0ad42294013800a0c1c20b809f01ba4d6499f868e801b164c0028003000e0e4416b822f06be0d1c3ad80010cae04241a4823d065603f40338c5905d607ec0fb8dd9080610440098243009607ec3ad800d1392271c7138caf129238c44c6818d0c82008401e400d8eb629a4013844f001a24944dd8e270329004e001823d00ce001416b832b01fa3a9424c8ba1017e05142eb83cf079a0f6c1ec812d0af20ad47e883c70dfe0b0405b867d05224792003c00300020d2400382a30b620efc1214007800e004c1f4403d8bb61d6c01787190aaa3f42017c75b05fe0c8c19880271eba272471381f50245004e00180fd065608f400282d7068e0d24000822f000e090c03381ed00260baa013cf91004d004e02585db04321d6c0098991138e0a9493580430e360f64787827d1a95004e02585db0eb6195c657898d001a063417f83311eba004c01389c91c4e3d842f4893f024619040104027a4d629a42504013843201cc7c884110e6a27244e58e2b1d560d0c3d680eb0aa204c421b4007800608440004003852a01040138007000600641b68cc50a2d000e0018013083a000c2bf8012804f000c01381ef0031009e001801327ca06f2012c71b0f4e09fc3fd400d931a063467a83228007009c0a38027000a000c0ab800d004a2b9c4fe8b5d16c22bfc566949115621f9417781a503aa54844d289ab134601246578c0f179e0d1407780ed059a38c47b08641099a0cc438c87f90a0e4582012c00d00060a542e1803c801b0a540138559004e0dec00281410432009c00181570b2600344fe90a716ba)))) (q (q (ReplayFast.packedGroup 6 0x28645be9533170a2e2c1d38e690ff62f748818ff3004a05c48ad850105e502de02180290fca268c647803926f6100c001803700f602540668089056a0424ac440a18c9613ac397826b09a613842524091a6d6020c0d840298fca00e400180950052010c2e080908103000c03d80370f0e032a021c00300ea00e2014c0390006025404080290d72010a048c9a3191e26ac607803700060e7c55f8ab501422ada040c037051e0fa201cc03900b901be2018d3280bb00dc0a34039806e00e41f440418152271a01cc05d007201040018037011a019c62e800d0ca24dac000405d8006020c5f780388037006c0688651094a0b9201cc29500720242014c03700060e7c0378b3700522cb201cc00300ba3b6c19e8039006e014480a80370102148a053c08300f6023406e8eb106c10176053803700b9029e01b83e9000600e404180d7006a4dac05d8eb101b9014603d80511d62030a01cc039012300dc1f44063883209a406640398072010202dc083001a02e201cc29500b6038401b8003010602e401c80631cd2175c68340819cd21f942eb89a50222161a02dc00301b2020402d8003016e020c05c807b006e17ac27380a7184213f404886110f75038614a80e081b302dc06c40b39842024202dc00300b6020c03d8079017203640598081091e13a4ae040e1867a1bfc00180e1010601ec03c80b9016e036405985eb010209ac9128545091e4002070c0030106035c05c408d81061f82000c4cf0001001e003808c81bf18bc00040dd858a0002059c0b300010206040800081b7061400040d98f0a000206ac3670001034e613800081a336cc00040cf906a0002066c9090001032e0e0800081935a8400040c78aee0002062c43b0001030e31d80008183474400040bf9e0e000205dc84f000102e627c8000816f31a400040b581f20002058c61b000102be2fd8000815b5a4c00040ab800e1bba054d2890001016e02d8000814f3c0c00040a5a38e000204fd241000102769bc8000813351ec0004097a02e000204acdaf0001024e674800081232224000408f86ea0002045c0df000102265e28000810f0c040004085865e0002041c303000101f600380ca80f70f8400040798712000203bc38b000101d6757800080e7472c00040378002000c10a803680e300041f08303014d01be56383711555018e09983690271017609785c30271012600086af02e61894024937909f20ec4626819f095e065c24587bd0d3a13441388231053a39dc19a40498002157c24a85eb0091015600083010481000e00180408063000418084f90bd612542c7808109ce1a6200ec00127f6019401140038002000c018801d006e405200ec001003a005e00b80008063000c1ae8001060200c4b49800d202e4de466d806b05220d9c015c6111ef5000e14a805d0006018c02a80db018a01bc0928cff27ca03a4015810d008e025a037c00300c2018e02e805501b61f944d18bcf191e26944bd8d17018a021400180b100c604147f18bc11e6a31f43a881f108c21664060406380ba015400180db0fca26944bd80c51346323c68b80690161015602a80010006018c0b9800100ba000c037806d80020dd4036406380ba000c000806300df00dc0a3406380020dd4031806d8baa006a02cc0011d3e1a8c02c806b01c201d201dc0010c9e00ec37a81cb1d623c1c040953e802b00041ba8301002a0334165404780021a9c0268e11076a031c023406992e60002030ce1300010176030805d07d1019e0008301277e1f82030c06100064f9419e8e690bae0022031c0010602252c27c84e3092a156c2f5852480c301741f480010006193c1f78cdc8077193c0348400802b00041ba8301019a47a422695f505fa315c00a803b0356152202ec001006e000c1c583010596018402e81a680c318446d4405d800203e49f2879080b3000432496a680ab0224001405380020c04090816e80070a54001404b99a20002005c0010e4a192c0e58cdc8007002c06280d50006012c09f80db00a634146878403024a042401f812a80a7002c0018019028d012e00580850006012c03b404d8c96006a025c00101aa15dc05580c5003e0414721810d1986215a022c49b00890126292821b0b1d002e0058040803f00041ba8301003d01162f58586808700042d99306807f00041808375005a20d40349421211e329c08592611f6607947da400b8002002c019801c807b000403580bb080a435c2e784c12b4100ce0008301006100b60008375060201941fa817b271a1eda013c4f3262d008e000937900d6079c03880008017002c001401fa02e20d42f5872a80373b8c0004019843a0002005c00109322e84752800d0c5e175c031400982d20002001c0410002000c004801c8007002400180092cc20024a36800b0fca269468b8cf3134626ac6078009031655446578de7191e345c15686370032007c3a88f69214e2ca400d86ff1f424ac48aa815f09020b0c17f401b80020dd40e5853c80170004180841f09b601bc2d340098b26002c00d80090fca269468b8cf313462f3c4d58c0f195e008c0138b7d161a2d9c8298adb1bc218dc17b80c9150245fc7188bf5064614dc35540278fca269468b8cf313462f3c64789ab181e009c5b48acf1aba2c02013ccaf1bce009c5ae8b03032203245408f8f05ee474c30387e8804f) (ReplayFast.packedGroup 5 0x175c657885a803b004c03680068027001c03c804880230a540018025004200441758073075a0d1c2048013003a11c46b383cd01890076045800700ee02c447140138006001c37f83ab0eea00ea008c053000f0a540038013034d003e9b58093029a0394052806a800f000c0098347045e001c03d80710652003c008863f00330d2400bc003004a020c12185db251e35ac4de840312fe4b4c1e140078006004c1a3822f075a001c194800f00220d24005c0030052009431f82430bb64a3c6b589bd136a25fc64786d714d2096c1d285b50bf24b02003c003004a00a41d680130486001c063835f0cae0d1c11787a10d9a192c392804d05d6017c0fd840900162f046ec89c706ba0d9465788fd046629648c48349251e1c8427d8023002e019401380be8017001c3a8800a802f01dc00e40138006001c00c83490466000c0128007003e0d1c117801300ea0ca400780110c7e005c6b587f9080626f4066897f25a5005e01280290c7e0e7c2eb85e10bbe005c4e38caf12f61fec36b82790155005e67586030675004e0018007018e0d7c1758365045e07ec1a383ad00be10246ec828f0021001e0018025068e0d2400980070486176c00b89c70b6232bc151807110b5005e001807b002e00d4038808900de0a8a00bc003004a020c1178329001e004442d918d137a100c4bf83c304a2440a003c00300260d241a3822f002e0bac015835f014e0ca47678e271392000c0148025042626ec804897d045e18dc194800f0022216c0a185e1000d00ae02d8012802f01cc03d841722ae02cc028401380060d2411782130c6e0d1c1d6801305d6017c00b824300660d7c0fd80311392271c2d88e270fba32bc71886890aca00ac3b68252806702d41f4402b800600941099009005500c601280030052084c31b804f036e10247c78a69103e110c1f88927005626ec71387dd0cb2167469d402b80060094014821314b2379c17f40178006004c02f82eb075a0d241098347045e005c1af81fb005608cc05682a308e235ec0ad89c91c56389c96e859f1a7500ae00180250052084c0db81fb08120d944768dd911de38ac3b68d17195e27248bf900915023e3c3f440178026005c06d40138026069c019801380060d1c11780310006084c043808f069200ac151803700260ca201bc025015244da015c087006e023c04b800d013a01ac173802b01a900de04c809f0bd60272014c0030655009607e8003852a01740148025007200dc001809501024052014c0250072000c1ae8037010601ec04a8085202a030476f40258072009401b841c804b02dc02180290fca26ac6078eab134a25ec6578003073e)) (q (ReplayFast.packedGroup 4 0x2c003808f002a015409a861103c5003600583ef017e2fba005c29500060d241178347001a002c00781a680170024003802500061d6c16083290c7e002c1d6807b002d003e00480250006001c1a4800d0486176c00882eb045e0d1c3ad8129001e39bc6b58603080610241d680a10121003e01280090006001c094864b001a090c00882eb069208bc1a3875b0dfe1c6c38c804b06be07ec009823306ca006c03184db0136028401e8179001e0d8c269401b80060bac1d6805f2c11004e001800702520d1c117811500ee004c03180c909b60282009c003004a002401485db05d61d6c4ac83ad00be42cc6d883d7005e27241988e2b11224b74051807c801b000c00882eb000e000c0128129093208bc089800d0b0e3a941af80df147a175c0fd86ff22c605ac1e040118012001c0018109025208bc1a3875b005a033c00881a70006001c01283490486176c01f804d08060b046b540118006001c02281288013001c00182d6800f000c0038165000e016414a801106f6002403d80130022001c000c0d3011a31743288000802700240038069011a006c06886510bd602f425280af00d50026001801306be0d241d68347002208cc00e82eb06ca00248d582a28013000c008823306be0bac1b283ad0812017c00383050006009417580092146) (q (ReplayFast.packedGroup 3 0x1afc17583ad081235ac002800b27ca000600680070006003c0088009075a01ec1a386bf088a0064005800300120eb403d801300e600041bd4009801a0094014800f0012000c0088007088a084c00982eb068e1afc8618409138e0e8c6b59019195e11b428094e71bce0f5c02b893309be14a473e401380260184005401380060024008802500260a8c0478213010e0d1c1a480411b85004e033800a802300340018328801f0034012800700060b02006c0030692002c001800d27ca011c03f400d852a002c0698003001a0eb41a381a70012009400580030486084c38984b506924a3c4da8c8f001e0bac4b78fe2801f) (ReplayFast.packedGroup 0 0x2950016000400180831c21000e012800f000600340038013068e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h45 h52 h58 h59 h61 h64 h81 h96 h100 h105 h112 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3183 u58 58) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z3925,Z916,Z916⟩,Z1532,(R Z2381 u112 112)⟩,⟨⟨(R u71 Z308 71),Z3384,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),(R Z3998 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,Z2594⟩,⟨⟨Z507,Z3596,Z507,Z507⟩,⟨(R u121 Z1246 121),Z4070,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1914 6),Z2754⟩,⟨⟨(R u70 Z676 70),Z3816,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1408 96),Z4159,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u44 Z2132 44),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z962,Z3942,Z962,Z962⟩,(R u96 Z1566 96),(R Z2430 u112 112)⟩,⟨⟨Z368,Z3445,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4014,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1758,(R Z2646 u123 123)⟩,⟨⟨Z554,Z3642,Z554,Z554⟩,⟨(R Z1295 u58 58),Z4088,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1950 70),Z2776⟩,⟨⟨(R u71 Z721 71),Z3854,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1430,Z2188,Z2859⟩⟩,⟨⟨⟨Z141,(R u96 Z3299 96),Z141,Z141⟩,⟨Z993,(R Z3962 u45 45),Z993,Z993⟩,(R u96 Z1620 96),(R u57 Z2502 57)⟩,⟨⟨Z424,Z3508,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4032,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1828 100),(R u100 Z2689 100)⟩,⟨⟨(R Z601 u5 5),Z3703,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1344 u59 59),Z4127,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1994 71),Z2796⟩,⟨⟨(R u1 Z802 1),Z3879,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1471,(R u44 Z2239 44),Z2898⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3331,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1028 u5 5),Z3978,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1647 1),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z466,Z3563,Z466,Z466⟩,⟨(R u96 Z1198 96),Z4052,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1879,Z2729⟩,⟨⟨(R u6 Z635 6),Z3773,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1378,(R Z4143 u112 112),Z1378,Z1378⟩,(R Z2061 u112 112),Z2814⟩,⟨⟨Z882,Z3905,Z882,Z882⟩,(R u96 Z1508 96),Z2345,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3204,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,Z3929,Z929,Z929⟩,Z1547,Z2392⟩,⟨⟨(R u71 Z312 71),Z3390,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4002,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1720 100),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z516,Z3603,Z516,Z516⟩,⟨(R u121 Z1258 121),Z4074,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1921 6),Z2758⟩,⟨⟨Z686,Z3823,Z686,Z686⟩,⟨(R u96 Z1412 96),Z4163,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R (R Z2165 u105 105) u108 108),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3247,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u52 52),Z3946,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1571,(R u44 Z2436 44)⟩,⟨⟨(R u1 Z379 1),Z3472,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4018,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1769 u36 36),Z2677⟩,⟨⟨Z561,Z3661,Z561,Z561⟩,⟨Z1303,(R Z4115 u112 112),Z1303,Z1303⟩,(R u7 Z1962 7),Z2782⟩,⟨⟨(R u71 Z729 71),Z3861,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u96 Z3308 96),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,Z3966,Z1000,Z1000⟩,(R u96 Z1628 96),(R u121 Z2516 121)⟩,⟨⟨Z440,Z3515,Z440,Z440⟩,⟨Z1158,Z4038,Z1158,Z1158⟩,(R u100 Z1837 100),(R u100 Z2693 100)⟩,⟨⟨Z612,Z3719,Z612,Z612⟩,⟨(R Z1348 u59 59),Z4131,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2002 71),Z2802⟩,⟨⟨(R u1 Z811 1),Z3883,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1479 u125 125),Z2311,Z2903⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3341,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z3982,Z1045,Z1045⟩,(R u1 Z1655 1),Z2570⟩,⟨⟨Z473,Z3569,Z473,Z473⟩,⟨(R u96 Z1207 96),Z4056,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1884,Z2736⟩,⟨⟨(R u6 Z644 6),Z3778,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1385,Z4147,Z1385,Z1385⟩,(R u57 Z2078 57),Z2820⟩,⟨⟨(R Z892 u81 81),Z3909,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1512,(R Z2354 u45 45),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3208 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z945 u81 81),Z3933,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1553,Z2419⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3415,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4006,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2626⟩,⟨⟨Z525,Z3611,Z525,Z525⟩,⟨Z1270,Z4080,Z1270,Z1270⟩,(R u70 Z1935 70),Z2762⟩,⟨⟨(R u7 Z700 7),Z3827,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1416,Z4167,Z1416,Z1416⟩,(R (R Z2169 u108 108) u122 122),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z3950,Z980,Z980⟩,Z1576,(R u44 Z2448 44)⟩,⟨⟨(R u65 Z396 65),Z3489,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),(R Z4024 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1777 100),(R u100 Z2681 100)⟩,⟨⟨Z574,Z3668,Z574,Z574⟩,⟨(R Z1319 u122 122),Z4119,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1971 7),Z2786⟩,⟨⟨Z739,Z3866,Z739,Z739⟩,Z1456,(R u44 Z2224 44),Z2886⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3319,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3970,Z1004,Z1004⟩,(R u96 Z1634 96),(R u121 Z2528 121)⟩,⟨⟨Z450,Z3522,Z450,Z450⟩,⟨(R Z1184 u32 32),Z4042,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u100 Z1848 100),Z2707⟩,⟨⟨Z619,Z3754,Z619,Z619⟩,⟨Z1365,(R Z4135 u45 45),Z1365,Z1365⟩,Z2011,Z2806⟩,⟨⟨Z849,Z3896,Z849,Z849⟩,Z1487,(R Z2326 u125 125),Z2909⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3355,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1056 u69 69) u81 81),Z3986,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,(R u65 Z1673 65),Z2580⟩,⟨⟨Z484,Z3575,Z484,Z484⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1892,Z2745⟩,⟨⟨(R u6 Z653 6),Z3786,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4151,Z1395,Z1395⟩,(R u44 Z2118 44),Z2829⟩,⟨⟨Z898,Z3917,Z898,Z898⟩,Z1517,Z2363,(R (R Z3103 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3231,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3937,Z951,Z951⟩,(R u96 Z1562 96),Z2424⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3427,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4010,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1733 100),(R Z2641 u123 123)⟩,⟨⟨(R u44 Z536 44),Z3633,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R Z1291 u58 58),Z4084,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1944 70),Z2767⟩,⟨⟨(R u7 Z706 7),Z3833,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1420 96),(R u44 Z2177 44),Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3292,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,Z3958,Z989,Z989⟩,(R u96 Z1614 96),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z408 65),Z3500,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1144 71),Z4028,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1784,(R u100 Z2685 100)⟩,⟨⟨(R Z578 u108 108),Z3696,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1327,(R Z4123 u45 45),Z1327,Z1327⟩,(R u7 Z1978 7),Z2791⟩,⟨⟨(R u96 Z777 96),Z3875,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1462,(R u44 Z2230 44),Z2890⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3324,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,Z3974,Z1019,Z1019⟩,(R u96 Z1638 96),Z2548⟩,⟨⟨Z457,Z3547,Z457,Z457⟩,⟨(R u96 Z1191 96),Z4046,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1852,(R Z2724 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3760,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1373 u123 123),(R Z4139 u45 45),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z2034 u36 36),Z2810⟩,⟨⟨Z860,Z3901,Z860,Z860⟩,Z1499,Z2340,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3376,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z3994,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1685 65),(R Z2589 u122 122)⟩,⟨⟨Z501,Z3585,Z501,Z501⟩,⟨(R u57 Z1231 57),Z4066,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1902 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3801,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1404,Z4155,Z1404,Z1404⟩,Z2124,Z2835⟩,⟨⟨Z905,(R Z3921 u45 45),Z905,Z905⟩,(R u96 Z1522 96),(R Z2376 u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3184 u58 58) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,Z3926,Z919,Z919⟩,Z1534,Z2382⟩,⟨⟨(R u71 Z309 71),Z3385,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),(R Z3999 u112 112),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2607⟩,⟨⟨Z510,Z3598,Z510,Z510⟩,⟨(R u121 Z1249 121),Z4071,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1915 6),Z2755⟩,⟨⟨(R u70 Z677 70),Z3817,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1409,Z4160,Z1409,Z1409⟩,(R Z2142 u58 58),Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u52 52),Z3943,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1567 96),(R Z2431 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4015,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,Z2674⟩,⟨⟨Z555,Z3644,Z555,Z555⟩,⟨Z1298,Z4089,Z1298,Z1298⟩,(R u70 Z1951 70),Z2777⟩,⟨⟨(R u71 Z723 71),Z3858,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,(R Z2196 u59 59),Z2862⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3301,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z995,(R Z3963 u112 112),Z995,Z995⟩,(R u96 Z1622 96),(R u57 Z2503 57)⟩,⟨⟨Z431,Z3509,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4033,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1831 100),(R u100 Z2690 100)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3706,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1345 u59 59),Z4128,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1997 71),Z2797⟩,⟨⟨(R u1 Z804 1),Z3880,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1476 u125 125),(R u44 Z2242 44),Z2899⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3333,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,Z3979,Z1032,Z1032⟩,(R u1 Z1649 1),(R Z2566 u58 58)⟩,⟨⟨Z468,Z3564,Z468,Z468⟩,⟨(R u96 Z1200 96),Z4053,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1880,Z2730⟩,⟨⟨(R u6 Z638 6),Z3774,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1379,(R Z4144 u112 112),Z1379,Z1379⟩,(R u57 Z2067 57),Z2815⟩,⟨⟨Z884,Z3906,Z884,Z884⟩,(R u96 Z1509 96),Z2346,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3205 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,Z3930,Z931,Z931⟩,Z1549,Z2399⟩,⟨⟨(R u71 Z313 71),Z3410,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4003,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1721 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z519,Z3606,Z519,Z519⟩,⟨(R u121 Z1261 121),Z4075,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1923 6),Z2759⟩,⟨⟨(R u7 Z694 7),Z3824,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1413 96),Z4164,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3257,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u52 52),Z3947,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1572,Z2437⟩,⟨⟨(R u1 Z383 1),Z3477,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z4021,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1773 100),Z2678⟩,⟨⟨Z564,Z3663,Z564,Z564⟩,⟨Z1312,Z4116,Z1312,Z1312⟩,(R u7 Z1965 7),Z2783⟩,⟨⟨(R u71 Z730 71),Z3862,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1452 u61 61),(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3311 u112 112),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z3967,Z1001,Z1001⟩,(R u96 Z1629 96),(R u121 Z2519 121)⟩,⟨⟨Z442,Z3517,Z442,Z442⟩,⟨Z1163,(R Z4039 u45 45),Z1163,Z1163⟩,(R u100 Z1841 100),Z2695⟩,⟨⟨Z613,Z3743,Z613,Z613⟩,⟨Z1354,(R (R Z4132 u45 45) u112 112),Z1354,Z1354⟩,(R u71 Z2003 71),Z2803⟩,⟨⟨Z814,Z3884,Z814,Z814⟩,(R Z1480 u125 125),Z2317,Z2906⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3351,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z3983,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u1 Z1656 1),Z2571⟩,⟨⟨Z474,Z3570,Z474,Z474⟩,⟨Z1212,Z4057,Z1212,Z1212⟩,Z1886,Z2738⟩,⟨⟨(R u6 Z647 6),Z3780,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1389,Z4148,Z1389,Z1389⟩,(R u57 Z2080 57),Z2821⟩,⟨⟨(R Z894 u81 81),Z3910,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1513,Z2360,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3209 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z947 u81 81),Z3934,(R Z947 u81 81),(R Z947 u81 81)⟩,(R Z1555 u32 32),Z2420⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3417,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4007,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,Z2627⟩,⟨⟨Z526,Z3613,Z526,Z526⟩,⟨Z1274,(R Z4081 u45 45),Z1274,Z1274⟩,(R u70 Z1938 70),Z2764⟩,⟨⟨(R u7 Z701 7),Z3828,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,Z2170,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3261 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z3951,Z981,Z981⟩,Z1578,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z399 65),Z3491,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z4025,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1778 100),Z2682⟩,⟨⟨(R Z575 u108 108),Z3670,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1320 u122 122),Z4120,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1973 7),Z2787⟩,⟨⟨(R Z760 u32 32),Z3868,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1457,(R u44 Z2226 44),Z2887⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3320,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1009,Z3971,Z1009,Z1009⟩,(R u96 Z1635 96),(R u121 Z2531 121)⟩,⟨⟨Z451,Z3524,Z451,Z451⟩,⟨(R Z1187 u32 32),Z4043,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R (R u100 Z1849 100) u108 108),Z2713⟩,⟨⟨Z622,Z3756,Z622,Z622⟩,⟨(R Z1370 u123 123),(R Z4136 u45 45),(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2019,Z2807⟩,⟨⟨Z854,Z3897,Z854,Z854⟩,Z1488,(R (R Z2327 u105 105) u125 125),Z2910⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3372,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z3987,Z1057,Z1057⟩,(R u65 Z1676 65),Z2583⟩,⟨⟨Z490,Z3577,Z490,Z490⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1895,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1400 u32 32),Z4152,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u44 Z2119 44),Z2830⟩,⟨⟨Z900,Z3918,Z900,Z900⟩,(R u96 Z1518 96),Z2365,(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z952,Z3938,Z952,Z952⟩,(R u96 Z1563 96),Z2425⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3437,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4011,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,(R Z2642 u123 123)⟩,⟨⟨(R u44 Z537 44),Z3635,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R Z1292 u58 58),Z4085,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1946 70),Z2768⟩,⟨⟨(R u71 Z714 71),Z3835,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u44 Z2179 44),Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z3294 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z990,Z3959,Z990,Z990⟩,(R u96 Z1615 96),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z411 65),Z3501,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1146 71),Z4029,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1786,Z2686⟩,⟨⟨(R Z579 u108 108),Z3697,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1328,(R Z4124 u112 112),Z1328,Z1328⟩,(R u71 Z1988 71),Z2792⟩,⟨⟨(R Z787 u112 112),Z3876,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1465,(R u44 Z2233 44),Z2892⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3325,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z3975,Z1022,Z1022⟩,(R u96 Z1639 96),Z2551⟩,⟨⟨Z459,Z3548,Z459,Z459⟩,⟨Z1193,Z4047,Z1193,Z1193⟩,Z1858,(R Z2725 u61 61)⟩,⟨⟨(R Z630 u69 69),Z3762,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1374 u123 123),(R Z4140 u112 112),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u100 Z2038 100),Z2811⟩,⟨⟨Z863,Z3902,Z863,Z863⟩,Z1500,Z2341,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3378,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z3995,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1687 u105 105),(R Z2591 u122 122)⟩,⟨⟨Z503,Z3589,Z503,Z503⟩,⟨(R u57 Z1232 57),Z4067,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1905,(R Z2751 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3803,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1405,Z4156,Z1405,Z1405⟩,Z2126,Z2836⟩,⟨⟨Z907,(R Z3922 u45 45),Z907,Z907⟩,(R u96 Z1523 96),(R Z2377 u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3198,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,Z3927,Z921,Z921⟩,Z1545,Z2388⟩,⟨⟨(R u71 Z310 71),Z3386,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),(R Z4000 u112 112),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1715 u36 36),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z512,Z3599,Z512,Z512⟩,⟨(R u121 Z1252 121),Z4072,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1918 6),Z2756⟩,⟨⟨(R u70 Z679 70),Z3818,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1410,Z4161,Z1410,Z1410⟩,Z2161,Z2841⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3245,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z974 u52 52),Z3944,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1569 96),(R Z2432 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3469,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4016,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,Z2675⟩,⟨⟨Z556,Z3645,Z556,Z556⟩,⟨Z1300,Z4113,Z1300,Z1300⟩,Z1952,Z2780⟩,⟨⟨(R u71 Z726 71),Z3859,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,Z2214,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u96 Z3303 96),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z998,(R Z3964 u112 112),Z998,Z998⟩,(R u96 Z1623 96),(R u57 Z2505 57)⟩,⟨⟨Z433,Z3510,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4034,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1832 100),Z2691⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,⟨(R Z1346 u59 59),Z4129,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1999 71),Z2800⟩,⟨⟨(R u1 Z806 1),Z3881,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1477 u125 125),Z2304,Z2900⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z3980,Z1034,Z1034⟩,(R u1 Z1650 1),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z469,Z3566,Z469,Z469⟩,⟨Z1202,(R Z4054 u45 45),Z1202,Z1202⟩,Z1881,Z2732⟩,⟨⟨(R u6 Z641 6),Z3775,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1383,(R Z4145 u112 112),Z1383,Z1383⟩,(R u57 Z2072 57),Z2817⟩,⟨⟨Z886,Z3907,Z886,Z886⟩,(R u96 Z1510 96),Z2348,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3206 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z933,Z3931,Z933,Z933⟩,Z1550,Z2401⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3412,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4004,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1722 100),(R Z2620 u59 59)⟩,⟨⟨Z521,Z3608,Z521,Z521⟩,⟨(R Z1263 u81 81),Z4076,(R Z1263 u81 81),(R Z1263 u81 81)⟩,(R u6 Z1924 6),Z2760⟩,⟨⟨(R u7 Z695 7),Z3825,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 Z1414 96),Z4165,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3258 u123 123) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z3948,Z978,Z978⟩,Z1573,(R u44 Z2440 44)⟩,⟨⟨(R u1 Z386 1),Z3479,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1126 7),Z4022,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1774 100),(R u100 Z2679 100)⟩,⟨⟨Z565,Z3665,Z565,Z565⟩,⟨(R Z1317 u122 122),Z4117,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1967 7),Z2784⟩,⟨⟨(R u71 Z732 71),Z3863,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),(R (R Z2221 u108 108) u123 123),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3317,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z3968,Z1002,Z1002⟩,(R u96 Z1631 96),(R u121 Z2522 121)⟩,⟨⟨Z443,Z3519,Z443,Z443⟩,⟨Z1170,(R Z4040 u112 112),Z1170,Z1170⟩,(R (R u100 Z1846 100) u108 108),Z2700⟩,⟨⟨Z616,Z3746,Z616,Z616⟩,⟨Z1360,(R Z4133 u45 45),Z1360,Z1360⟩,(R u71 Z2004 71),Z2804⟩,⟨⟨Z845,Z3885,Z845,Z845⟩,Z1481,(R (R Z2323 u105 105) u125 125),Z2907⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3352,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1053 u69 69) u81 81),Z3984,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u1 Z1658 1),Z2574⟩,⟨⟨Z477,Z3572,Z477,Z477⟩,⟨Z1216,Z4058,Z1216,Z1216⟩,Z1889,Z2739⟩,⟨⟨(R u6 Z650 6),Z3783,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4149,Z1390,Z1390⟩,(R Z2086 u45 45),Z2823⟩,⟨⟨(R Z895 u81 81),Z3911,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1514,Z2361,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3210 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z948 u81 81),Z3935,(R Z948 u81 81),(R Z948 u81 81)⟩,(R Z1558 u32 32),Z2421⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3424,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4008,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1730 100),Z2633⟩,⟨⟨Z527,Z3620,Z527,Z527⟩,⟨Z1280,(R Z4082 u112 112),Z1280,Z1280⟩,(R u70 Z1940 70),Z2765⟩,⟨⟨(R u7 Z703 7),Z3829,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1418 96),(R u44 Z2172 44),Z2853⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,Z3952,Z984,Z984⟩,Z1579,Z2488⟩,⟨⟨(R u65 Z402 65),Z3495,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1139 71),Z4026,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1780 100),(R u100 Z2683 100)⟩,⟨⟨(R Z576 u108 108),Z3689,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1321 u122 122),Z4121,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),Z2788⟩,⟨⟨(R u96 Z768 96),Z3873,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1459,(R u44 Z2227 44),Z2888⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3321,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z3972,Z1013,Z1013⟩,(R u96 Z1636 96),(R Z2537 u81 81)⟩,⟨⟨Z453,Z3545,Z453,Z453⟩,⟨(R Z1189 u32 32),Z4044,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R (R u100 Z1850 100) u108 108),(R Z2721 u61 61)⟩,⟨⟨Z625,Z3758,Z625,Z625⟩,⟨(R Z1371 u123 123),(R Z4137 u45 45),(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2025,Z2808⟩,⟨⟨Z856,Z3898,Z856,Z856⟩,Z1490,(R (R Z2328 u105 105) u125 125),Z2911⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3373,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1060 6),Z3988,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2586⟩,⟨⟨Z493,Z3579,Z493,Z493⟩,⟨(R u57 Z1226 57),Z4062,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u96 Z1402 96),Z4153,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u44 Z2121 44),Z2833⟩,⟨⟨Z902,Z3919,Z902,Z902⟩,(R u96 Z1519 96),Z2372,Z3158⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3233 u59 59) u61 61) u64 64),Z35,Z35⟩,⟨Z953,Z3940,Z953,Z953⟩,(R u96 Z1564 96),Z2427⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3441,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4012,Z1105,Z1105⟩,Z1744,(R Z2644 u123 123)⟩,⟨⟨(R u44 Z540 44),Z3639,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1293 u58 58),Z4086,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1947 70),Z2770⟩,⟨⟨(R u71 Z717 71),Z3837,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1425,Z2181,Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3295,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z991,Z3960,Z991,Z991⟩,(R u96 Z1617 96),(R u57 Z2497 57)⟩,⟨⟨(R Z417 u105 105),Z3505,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1148 71),Z4030,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1789,(R u100 Z2687 100)⟩,⟨⟨Z580,Z3699,Z580,Z580⟩,⟨Z1333,Z4125,Z1333,Z1333⟩,(R u71 Z1991 71),Z2793⟩,⟨⟨(R u1 Z795 1),Z3877,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,(R u44 Z2235 44),Z2893⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3327,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z3976,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1640,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z460,Z3550,Z460,Z460⟩,⟨(R u96 Z1194 96),Z4048,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1864,(R Z2726 u61 61)⟩,⟨⟨(R Z632 u69 69),Z3763,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1375,(R Z4141 u112 112),Z1375,Z1375⟩,(R u100 Z2043 100),Z2812⟩,⟨⟨Z866,Z3903,Z866,Z866⟩,(R Z1502 u32 32),Z2342,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3380,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z3996,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R Z2592 u122 122)⟩,⟨⟨Z504,Z3591,Z504,Z504⟩,⟨(R u57 Z1234 57),(R Z4068 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1909 6),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3805,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 Z1406 96),Z4157,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u44 Z2128 44),Z2837⟩,⟨⟨Z911,(R Z3923 u112 112),Z911,Z911⟩,Z1525,(R Z2378 u112 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3200,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z924,Z3928,Z924,Z924⟩,Z1546,Z2390⟩,⟨⟨(R u71 Z311 71),Z3388,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1716 u36 36),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z513,Z3602,Z513,Z513⟩,⟨(R u121 Z1255 121),Z4073,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1920 6),Z2757⟩,⟨⟨Z682,Z3820,Z682,Z682⟩,⟨Z1411,Z4162,Z1411,Z1411⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3246,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u52 52),Z3945,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1570 96),(R Z2433 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3470,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1120 7),Z4017,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1768 u36 36),(R u100 Z2676 100)⟩,⟨⟨Z558,Z3651,Z558,Z558⟩,⟨Z1301,(R Z4114 u45 45),Z1301,Z1301⟩,Z1958,Z2781⟩,⟨⟨(R u71 Z727 71),Z3860,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z188,(R u96 Z3305 96),Z188,Z188⟩,⟨Z999,Z3965,Z999,Z999⟩,(R u96 Z1626 96),Z2511⟩,⟨⟨Z437,Z3512,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4037,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1835 100),(R u100 Z2692 100)⟩,⟨⟨Z610,Z3718,Z610,Z610⟩,⟨(R Z1347 u59 59),Z4130,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2000 71),Z2801⟩,⟨⟨(R u1 Z808 1),Z3882,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1478 u125 125),Z2306,Z2902⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3339,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z3981,Z1039,Z1039⟩,(R u1 Z1653 1),Z2568⟩,⟨⟨Z472,Z3568,Z472,Z472⟩,⟨(R u96 Z1204 96),(R Z4055 u112 112),(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1883,Z2733⟩,⟨⟨(R u6 Z642 6),Z3776,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1384,(R Z4146 u112 112),Z1384,Z1384⟩,(R u57 Z2074 57),Z2819⟩,⟨⟨Z889,Z3908,Z889,Z889⟩,(R u96 Z1511 96),(R Z2351 u45 45),Z3096⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3207 u122 122) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z942,Z3932,Z942,Z942⟩,Z1552,(R Z2404 u45 45)⟩,⟨⟨Z315,Z3413,Z315,Z315⟩,⟨(R u70 Z1093 70),Z4005,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,Z2624⟩,⟨⟨Z522,Z3610,Z522,Z522⟩,⟨Z1269,Z4079,Z1269,Z1269⟩,(R u6 Z1925 6),Z2761⟩,⟨⟨(R u7 Z697 7),Z3826,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1415,Z4166,Z1415,Z1415⟩,(R (R Z2168 u105 105) u122 122),Z2847⟩⟩,⟨⟨⟨Z88,(R (R Z3259 u123 123) u125 125),Z88,Z88⟩,⟨Z979,Z3949,Z979,Z979⟩,Z1575,(R u44 Z2446 44)⟩,⟨⟨Z391,Z3488,Z391,Z391⟩,⟨(R u7 Z1127 7),(R Z4023 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1775 100),Z2680⟩,⟨⟨Z567,Z3666,Z567,Z567⟩,⟨(R Z1318 u122 122),Z4118,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1968 7),Z2785⟩,⟨⟨Z735,Z3864,Z735,Z735⟩,(R Z1454 u61 61),(R (R Z2222 u105 105) u123 123),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3318,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1003,Z3969,Z1003,Z1003⟩,(R u96 Z1633 96),(R u121 Z2525 121)⟩,⟨⟨Z448,Z3521,Z448,Z448⟩,⟨Z1176,Z4041,Z1176,Z1176⟩,(R (R u100 Z1847 100) u108 108),Z2704⟩,⟨⟨Z618,Z3749,Z618,Z618⟩,⟨Z1362,(R Z4134 u45 45),Z1362,Z1362⟩,Z2005,Z2805⟩,⟨⟨Z847,Z3886,Z847,Z847⟩,Z1486,(R (R Z2325 u105 105) u125 125),Z2908⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3353,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1055 u69 69) u81 81),Z3985,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,(R u65 Z1670 65),Z2579⟩,⟨⟨Z480,Z3574,Z480,Z480⟩,⟨(R u57 Z1220 57),Z4059,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1890,Z2742⟩,⟨⟨(R u6 Z651 6),Z3784,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1391,Z4150,Z1391,Z1391⟩,Z2117,Z2824⟩,⟨⟨(R Z896 u81 81),Z3912,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1516,Z2362,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z950 u81 81),Z3936,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u96 Z1561 96),Z2422⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3425,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4009,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1731 100),Z2639⟩,⟨⟨Z529,Z3632,Z529,Z529⟩,⟨Z1281,Z4083,Z1281,Z1281⟩,(R u70 Z1941 70),Z2766⟩,⟨⟨(R u7 Z704 7),Z3830,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1419 96),(R u44 Z2175 44),Z2854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3291,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,Z3957,Z986,Z986⟩,Z1586,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z405 65),Z3498,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4027,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1783,Z2684⟩,⟨⟨(R Z577 u108 108),Z3690,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1322,Z4122,Z1322,Z1322⟩,(R u7 Z1977 7),Z2790⟩,⟨⟨(R u96 Z771 96),Z3874,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1460,(R u44 Z2229 44),Z2889⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3323,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1017,Z3973,Z1017,Z1017⟩,(R u96 Z1637 96),Z2541⟩,⟨⟨Z454,Z3546,Z454,Z454⟩,⟨Z1190,Z4045,Z1190,Z1190⟩,(R (R u100 Z1851 100) u108 108),(R Z2722 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3759,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1372 u123 123),(R Z4138 u45 45),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z2033 u36 36),Z2809⟩,⟨⟨Z858,Z3900,Z858,Z858⟩,Z1491,Z2329,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3375,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z3993,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1682 65),(R Z2588 u122 122)⟩,⟨⟨Z496,Z3582,Z496,Z496⟩,⟨(R u57 Z1229 57),Z4063,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1901 u69 69),Z2749⟩,⟨⟨(R u70 Z667 70),Z3792,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1403,Z4154,Z1403,Z1403⟩,Z2122,Z2834⟩,⟨⟨Z903,Z3920,Z903,Z903⟩,(R u96 Z1520 96),Z2374,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z956,Z3941,Z956,Z956⟩,(R u96 Z1565 96),(R Z2429 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3443,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4013,Z1110,Z1110⟩,Z1746,(R Z2645 u123 123)⟩,⟨⟨Z548,Z3641,Z548,Z548⟩,⟨(R Z1294 u58 58),Z4087,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1949 70),Z2771⟩,⟨⟨(R u71 Z720 71),Z3839,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,Z2185,Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z3297 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,(R Z3961 u45 45),Z992,Z992⟩,(R u96 Z1618 96),(R u57 Z2499 57)⟩,⟨⟨Z421,Z3506,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4031,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1798,Z2688⟩,⟨⟨Z583,Z3701,Z583,Z583⟩,⟨Z1339,Z4126,Z1339,Z1339⟩,(R u71 Z1993 71),Z2794⟩,⟨⟨(R u1 Z798 1),Z3878,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,(R u44 Z2236 44),Z2896⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3328,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1027 u5 5),Z3977,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1644 1),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z463,Z3551,Z463,Z463⟩,⟨Z1196,Z4049,Z1196,Z1196⟩,(R (R Z1874 u5 5) u45 45),Z2727⟩,⟨⟨Z633,Z3767,Z633,Z633⟩,⟨Z1377,(R Z4142 u112 112),Z1377,Z1377⟩,(R u100 Z2049 100),Z2813⟩,⟨⟨Z868,Z3904,Z868,Z868⟩,(R Z1505 u32 32),Z2343,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3382,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),(R Z3997 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1699,(R Z2593 u122 122)⟩,⟨⟨Z506,Z3593,Z506,Z506⟩,⟨(R u57 Z1235 57),(R Z4069 u112 112),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1912 6),Z2753⟩,⟨⟨(R u70 Z674 70),Z3806,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 Z1407 96),Z4158,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u44 Z2130 44),Z2838⟩,⟨⟨Z913,(R Z3924 u112 112),Z913,Z913⟩,Z1526,(R Z2379 u112 112),(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
