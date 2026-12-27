import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2458773 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 140754200232120) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 1089590) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969646010416) (lf 123709890978005)) (node (node (lf 1433745) (lf 3244301) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 12482723857) (lf 3288703019) (lf 3288703019)) (lf 127008023109831) (lf 12986944727638820388896)) (node (node (lf 12416458903) (lf 3391803) (lf 12416458903) (lf 12416458903)) (node (lf 12148170899) (lf 116560715481146) (lf 12148170899) (lf 12148170899)) (lf 7449747535) (lf 61029808136231)) (node (node (lf 6375596059) (lf 3457381) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 139654889193596) (lf 105015911211163) (lf 105015911211163)) (lf 52232641470487) (lf 15906676941))) (node (node (node (lf 1089541) (lf 1153060608667254972) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 15436128358) (lf 127004935774371) (lf 127004935774371)) (lf 15235342531) (lf 9298167940976811344076)) (node (node (lf 1450129) (lf 3211543) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 15704342545) (lf 15906250925) (lf 15906250925)) (lf 114912455598217) (lf 9445746396616225063072)) (node (node (lf 1269787) (lf 3195205) (lf 1269787) (lf 1269787)) (node (lf 103915996995749) (lf 128656283091016) (lf 103915996995749) (lf 103915996995749)) (lf 16040845519) (lf 6912811049)) (node (node (lf 6509830175) (lf 3309933) (lf 6509830175) (lf 6509830175)) (lf 68723570860077) (lf 53332287348821) (lf 13503516619794991923246))) (node (node (node (lf 1368199) (lf 1153061708313116862) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 442375) (lf 97318121824393) (lf 97318121824393)) (lf 125907840311491) (lf 123710025195735)) (node (node (lf 12013723795) (lf 3227941) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 125355600674856) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 15772475619)) (node (node (lf 837756402579759250) (lf 3178833) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437233557518980268054) (lf 126458199326806) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5839167571) (lf 13355938164155175485482)) (node (node (lf 87650737709102135901454371) (lf 3449251) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 15101272279) (lf 140203773452463))) (node (node (node (lf 1417349) (lf 3219847) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 15435874311) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 47834057990211) (lf 9371954918371161194702)) (node (node (lf 14295670933) (lf 3309873) (lf 14295670933) (lf 14295670933)) (node (lf 11879702697) (lf 136351522422836) (lf 11879702697) (lf 11879702697)) (lf 7315628109) (lf 130307497681093)) (node (node (lf 12684861595) (lf 3277149) (lf 12684861595) (lf 12684861595)) (node (lf 136901614280873) (lf 138553498501216) (lf 136901614280873) (lf 136901614280873)) (lf 12544200349672429731860) (lf 68726792478797)) (node (node (lf 29140078370853) (lf 3441023) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 122610379350171) (lf 140753327751344)))) (node (node (node (node (lf 548899) (lf 208915598770236) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 13422862408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441184869865881632) (lf 121510733455565)) (node (node (lf 1695879) (lf 3162383) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 14227767313) (lf 3288703013) (lf 3288703013)) (lf 8486466157489704943750) (lf 141302345490649)) (node (node (lf 12416458901) (lf 3244349) (lf 12416458901) (lf 12416458901)) (node (lf 1482805) (lf 125356808634426) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 131407143297191)) (node (node (lf 10805829787) (lf 3424615) (lf 10805829787) (lf 10805829787)) (lf 855787295844221082) (lf 12617969311018801217558) (lf 139104127590605))) (node (node (node (lf 565253) (lf 210015244632126) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 16644087928) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734143692867) (lf 9298154428528259072156)) (node (node (lf 1812111379) (lf 3195163) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 16912449553) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 972888033719779464) (lf 6778806339)) (node (node (lf 1270046982769180699) (lf 3162439) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 846777897163571364) (lf 117661971955796) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750412361) (lf 8120770601)) (node (node (lf 15100813471) (lf 3342703) (lf 15100813471) (lf 15100813471)) (lf 8389107765) (lf 66526963769431) (lf 16040943791))) (node (node (node (lf 7379454313395251101828) (lf 141304359002337) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828759099802173604) (lf 13422362631) (lf 828759099802173604) (lf 828759099802173604)) (lf 125908377215173) (lf 123710025162959)) (node (node (lf 46732801122323) (lf 3227943) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 138549740404776) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 15772442787)) (node (node (lf 1946378261) (lf 3342673) (lf 1946378261) (lf 1946378261)) (node (lf 3825655861) (lf 139652339056726) (lf 3825655861) (lf 3825655861)) (lf 5839151123) (lf 131407411962027)) (node (node (lf 15235063971) (lf 3187075) (lf 15235063971) (lf 15235063971)) (lf 1135011022429847708) (lf 123709622493385) (lf 16040960177))) (node (node (node (lf 1679533) (lf 3326211) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 16643981319) (lf 129204361732267) (lf 129204361732267)) (lf 98531217785703672605851654) (lf 9371954918370892693662)) (node (node (lf 47832446984211) (lf 3424565) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 13422362678) (lf 3691421747) (lf 3691421747)) (lf 15906480331) (lf 129757741859012)) (node (node (lf 14832378013) (lf 3277151) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (lf 121510599237829) (lf 13429720636300764741676)) (node (node (lf 88253503491431971867082756) (lf 57349) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 999920078253801626) (lf 203416228479026)))) (node (node (node (node (lf 1597573) (lf 141304224653533) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 14362386518) (lf 30239724216359) (lf 30239724216359)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 3293455) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 1785873) (lf 7315234853) (lf 7315234853)) (lf 48933703852103) (lf 141302345474265)) (node (node (lf 12416458889) (lf 3408193) (lf 12416458889) (lf 12416458889)) (node (lf 33538661720085) (lf 138550948364346) (lf 33538661720085) (lf 33538661720085)) (lf 14027448519) (lf 127008761233574)) (node (node (lf 10671579287) (lf 3359083) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 122610110881943) (lf 69826438324327))) (node (node (node (lf 1613957) (lf 1720444884026638398) (lf 1613957) (lf 1613957)) (node (lf 3288670247) (lf 17046741118) (lf 3288670247) (lf 3288670247)) (lf 55531042054213) (lf 69825498701911)) (node (node (lf 3422740499) (lf 3178785) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 98967321215016) (lf 4228259887) (lf 4228259887)) (lf 58829174300739) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3342663) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 126458065109076) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709085573321) (lf 61030211084331)) (node (node (lf 2617548835) (lf 3424627) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 66526426865737) (lf 17114718415))) (node (node (node (lf 368669) (lf 17249050873) (lf 368669) (lf 368669)) (node (lf 828759099802157192) (lf 14362001415) (lf 828759099802157192) (lf 828759099802157192)) (lf 8412670172895966150788) (lf 140202833862815)) (node (node (lf 10537312403) (lf 3162411) (lf 10537312403) (lf 10537312403)) (node (lf 16040452263) (lf 109963242962996) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 6778806309)) (node (node (lf 4093911069) (lf 3473749) (lf 4093911069) (lf 4093911069)) (node (lf 8120639543) (lf 15705260138) (lf 8120639543) (lf 8120639543)) (lf 48933972369429) (lf 1071986469458690218)) (node (node (lf 12013887651) (lf 3416479) (lf 12013887651) (lf 12013887651)) (lf 4228341807) (lf 14564368585) (lf 17248919729))) (node (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 17046683655) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 53332690051105)) (node (node (lf 10671546515) (lf 3359031) (lf 10671546515) (lf 10671546515)) (node (lf 3959873587) (lf 15033172022) (lf 3959873587) (lf 3959873587)) (lf 14832738501) (lf 129757741613220)) (node (node (lf 8117414157133615939732) (lf 3408225) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584834534455803985946) (lf 136354877866086) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 120960776315076) (lf 15906726093)) (node (node (lf 99517145063587) (lf 1187845) (lf 99517145063587) (lf 99517145063587)) (lf 139650796044462) (lf 53332555767885) (lf 8120901689)))) (node (node (node (node (lf 1335443) (lf 140754468831452) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 15033475168) (lf 56628540203047) (lf 56628540203047)) (lf 13356277955) (lf 139103322218701)) (node (node (lf 401425) (lf 3195157) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 15301640209) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 8302034753247350751392)) (node (node (lf 972878685320429716) (lf 3522881) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11363464594523139899412) (lf 14631370824) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972619) (lf 6913040457)) (node (node (lf 14966579351) (lf 3539307) (lf 14966579351) (lf 14966579351)) (lf 8389107771) (lf 118761685827734) (lf 69826438324271))) (node (node (node (lf 319495) (lf 140203773386943) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 11274616839) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926681115943859833552900) (lf 69825364418639)) (node (node (lf 10134659219) (lf 3424547) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 116559507521576) (lf 7449468971) (lf 7449468971)) (lf 129206509478091) (lf 15504023779)) (node (node (lf 102815008776339) (lf 3244363) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 139652204838996) (lf 34638307581975) (lf 34638307581975)) (lf 14027432137) (lf 13355938164705535475786)) (node (node (lf 3422871587) (lf 3252619) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 136903762043093) (lf 131407411994799))) (node (node (node (lf 1286289) (lf 1157564759124410592) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 15033171975) (lf 58827831877675) (lf 58827831877675)) (lf 56629748359235) (lf 140202699612367)) (node (node (lf 117108525670547) (lf 3309867) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719401) (lf 123157382692916) (lf 3288719401) (lf 3288719401)) (lf 6241787981) (lf 7315693605)) (node (node (lf 6241624093) (lf 3424599) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119913) (lf 125359358771296) (lf 66524279119913) (lf 66524279119913)) (lf 51133264076869) (lf 1941613)) (node (node (lf 29139809902627) (lf 3539325) (lf 29139809902627) (lf 29139809902627)) (lf 4228309023) (lf 16711950553) (lf 140753462198448))) (node (node (node (lf 647199) (lf 3211529) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 12080021521) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023060679) (lf 12986944728738600517712)) (node (node (lf 963857191810515078) (lf 3506487) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959840787) (lf 16643981366) (lf 3959840787) (lf 3959840787)) (lf 1695823) (lf 7449927751)) (node (node (lf 4228128799) (lf 3309923) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559963) (lf 138554169589866) (lf 105016045559963) (lf 105016045559963)) (lf 990910679573102740) (lf 130307900350637)) (node (node (lf 125906229436579) (lf 11275378728) (lf 125906229436579) (lf 125906229436579)) (lf 4228358177) (lf 68725987057693) (lf 17181909176))))) (node (node (node (node (node (lf 155655) (lf 2072701) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 12482723845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969646010400) (lf 123709890977997)) (node (node (lf 1695889) (lf 3260685) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 12483436602) (lf 3020251173) (lf 3020251173)) (lf 7896134315035445444742) (lf 123710025212121)) (node (node (lf 12416376969) (lf 3440955) (lf 12416376969) (lf 12416376969)) (node (lf 12550824099) (lf 117660227125306) (lf 12550824099) (lf 12550824099)) (lf 5302214727) (lf 13208364209366475784230)) (node (node (lf 4228112407) (lf 3506533) (lf 4228112407) (lf 4228112407)) (lf 102816351084699) (lf 52232641372183) (lf 15906676909))) (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 15704342533) (lf 127005338443943) (lf 127005338443943)) (lf 15235375299) (lf 8265136760400524181660)) (node (node (lf 1712273) (lf 3227927) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 15704662122) (lf 12684992677) (lf 12684992677)) (lf 972891882211819716) (lf 1859683)) (node (node (lf 32437673631771) (lf 3227973) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447573) (lf 136352864600136) (lf 103916265447573) (lf 103916265447573)) (lf 8781650092566125297862) (lf 8121000009)) (node (node (lf 6509830173) (lf 3342701) (lf 6509830173) (lf 6509830173)) (lf 68723570860061) (lf 48934106603593) (lf 16040943847))) (node (node (node (lf 1630343) (lf 140203706269886) (lf 1630343) (lf 1630343)) (node (lf 101716705222821) (lf 1105974) (lf 101716705222821) (lf 101716705222821)) (lf 125908377182403) (lf 123710025195727)) (node (node (lf 12013756563) (lf 3309861) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 126455112319016) (lf 11879702695) (lf 11879702695)) (lf 129206509461699) (lf 15504007363)) (node (node (lf 981871590655615122) (lf 3211601) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835849238) (lf 128657222615126) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5704933443) (lf 131407546245323)) (node (node (lf 11208532131) (lf 3473785) (lf 11208532131) (lf 11208532131)) (lf 851282596235411612) (lf 136903762043081) (lf 9372022478413690945710))) (node (node (node (lf 1679493) (lf 3227907) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 15436144742) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687883331) (lf 8265145767599913156766)) (node (node (lf 117110136348821) (lf 3227955) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686313) (lf 138550545711156) (lf 11879686313) (lf 11879686313)) (lf 14027432139) (lf 130307497681061)) (node (node (lf 14832345243) (lf 3342685) (lf 14832345243) (lf 14832345243)) (node (lf 16711622837) (lf 139653010145376) (lf 16711622837) (lf 16711622837)) (lf 12544182333624451366932) (lf 68726792478765)) (node (node (lf 55528357437477) (lf 3473791) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 121510733373595) (lf 811091)))) (node (node (node (node (lf 9518817198302440767492) (lf 208915598639164) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 14227767301) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1597507) (lf 139103053766869)) (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 14228267092) (lf 4094042157) (lf 4094042157)) (lf 1646665) (lf 123710025179297)) (node (node (lf 14563942549) (lf 3277117) (lf 14563942549) (lf 14563942549)) (node (lf 31339638579221) (lf 126456320278586) (lf 31339638579221) (lf 31339638579221)) (lf 7449862223) (lf 130857387704518)) (node (node (lf 10805829783) (lf 3457383) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 12617996333166656798742) (lf 139104127590573))) (node (node (node (lf 1122437) (lf 210015244501054) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 16912449541) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 9298167940976408625308)) (node (node (lf 3422724115) (lf 3244315) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 16912621692) (lf 1433647) (lf 1433647)) (lf 972891882211819656) (lf 6778806307)) (node (node (lf 1270046982769172498) (lf 3211591) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 846777897163571348) (lf 14631469140) (lf 846777897163571348) (lf 846777897163571348)) (lf 53331750395977) (lf 1621361843262521384)) (node (node (lf 15100813469) (lf 3482023) (lf 15100813469) (lf 15100813469)) (lf 8389107757) (lf 66526426882121) (lf 17114718439))) (node (node (node (lf 237585) (lf 17249067257) (lf 237585) (lf 237585)) (node (lf 792726454291169416) (lf 13422878792) (lf 792726454291169416) (lf 792726454291169416)) (lf 125908377247941) (lf 140202833862871)) (node (node (lf 46732801187861) (lf 3309863) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 139649252048936) (lf 12819226795) (lf 12819226795)) (lf 1053955576194228418) (lf 8634112179769926238370)) (node (node (lf 4093878299) (lf 3375445) (lf 4093878299) (lf 4093878299)) (node (lf 31339772813353) (lf 15034171488) (lf 31339772813353) (lf 31339772813353)) (lf 1744981) (lf 131407411765419)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 1135011022027194524) (lf 136904298930389) (lf 17248936145))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 16644104312) (lf 102815948431523) (lf 102815948431523)) (lf 98531217821735768226848774) (lf 9371950412022486253726)) (node (node (lf 47832447049751) (lf 3473717) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959857203) (lf 14227767350) (lf 3959857203) (lf 3959857203)) (lf 14027432133) (lf 129757741858980)) (node (node (lf 12684861589) (lf 3318163) (lf 12684861589) (lf 12684861589)) (node (lf 94902964506261946789871642) (lf 138553766936676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 121510599237781) (lf 13429788191944442740780)) (node (node (lf 88255274378863047984037892) (lf 1105925) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 120960977551514) (lf 1859763)))) (node (node (node (node (lf 1204359) (lf 141304224653501) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 1785861) (lf 56628540153895) (lf 56628540153895)) (lf 5033746499) (lf 123709890928845)) (node (node (lf 1187857) (lf 3326223) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 1786001) (lf 7315365933) (lf 7315365933)) (lf 5436416069) (lf 141302345474257)) (node (node (lf 14564139169) (lf 3440961) (lf 14564139169) (lf 14564139169)) (node (lf 11363464596172608782372) (lf 139650460008506) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966989007) (lf 130857387475110)) (node (node (lf 12819095707) (lf 3391851) (lf 12819095707) (lf 12819095707)) (lf 4094124085) (lf 122609976533143) (lf 61030076833871))) (node (node (node (lf 1105927) (lf 141304358887647) (lf 1105927) (lf 1105927)) (node (lf 3825541159) (lf 1187847) (lf 3825541159) (lf 3825541159)) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 5570224147) (lf 3211553) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 11274731560) (lf 7449485359) (lf 7449485359)) (lf 1486230763086635074) (lf 7181459523)) (node (node (lf 102814874558611) (lf 3457353) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772796951) (lf 128657088397396) (lf 31339772796951) (lf 31339772796951)) (lf 14027448521) (lf 59930565173291)) (node (node (lf 2885984291) (lf 3473779) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 66526963769417) (lf 17114718383))) (node (node (node (lf 630813) (lf 141304224751841) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 14362402902) (lf 1400875) (lf 1400875)) (lf 8412670172896167501956) (lf 122610245099727)) (node (node (lf 12147925139) (lf 3195179) (lf 12147925139) (lf 12147925139)) (node (lf 16040583343) (lf 116560312827956) (lf 16040583343) (lf 16040583343)) (lf 6241755211) (lf 59930162520133)) (node (node (lf 6241394717) (lf 3490133) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136297) (lf 16644784248) (lf 66524279136297) (lf 66524279136297)) (lf 51132995625029) (lf 1071986469458493610)) (node (node (lf 15235113123) (lf 3441021) (lf 15235113123) (lf 15235113123)) (lf 4228341791) (lf 16711885013) (lf 15906513073))) (node (node (node (lf 385031) (lf 3514795) (lf 385031) (lf 385031)) (node (lf 129204361715875) (lf 17046757502) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 53332690018337)) (node (node (lf 14429642899) (lf 3408183) (lf 14429642899) (lf 14429642899)) (node (lf 3691405347) (lf 15301640246) (lf 3691405347) (lf 3691405347)) (lf 15906480325) (lf 1892455)) (node (node (lf 1302559) (lf 3440993) (lf 1302559) (lf 1302559)) (node (lf 11584825526706189451290) (lf 138553901154406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 120960776315028) (lf 15906726061)) (node (node (lf 125905424130211) (lf 1089553) (lf 125905424130211) (lf 125905424130211)) (lf 139650796044446) (lf 68725987057749) (lf 206716306915384)))) (node (node (node (node (lf 1597587) (lf 140754468831420) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 15301640197) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13624713411) (lf 139103322218653)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 15302008932) (lf 15906218155) (lf 15906218155)) (lf 119311039013063) (lf 9445746397716005191840)) (node (node (lf 972878684649324680) (lf 3547567) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11363464596172608667668) (lf 123158724870216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714443) (lf 6913040425)) (node (node (lf 14966841503) (lf 3178861) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 999917878962077846) (lf 69826438291535))) (node (node (node (lf 581639) (lf 140754603065566) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 11275395112) (lf 97318121824421) (lf 97318121824421)) (lf 117111478853827) (lf 69825364418591)) (node (node (lf 10403094675) (lf 3457315) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 117659019165736) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 15772459235)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (node (lf 93694038668630720082395158) (lf 14631485526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101206733) (lf 13355938164705535475754)) (node (node (lf 6644097059) (lf 3375481) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 14564384981) (lf 140203773485263))) (node (node (node (lf 1417361) (lf 3162371) (lf 1417361) (lf 1417361)) (node (lf 58827026554915) (lf 15033491552) (lf 58827026554915) (lf 58827026554915)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 117110136283283) (lf 3178801) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703017) (lf 125356405981236) (lf 3288703017) (lf 3288703017)) (lf 7315529805) (lf 6778560549)) (node (node (lf 85837127663781805736280084) (lf 3473751) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8120639529) (lf 126458870415456) (lf 8120639529) (lf 8120639529)) (lf 51133264076821) (lf 68726792478821)) (node (node (lf 55528088969251) (lf 3359103) (lf 55528088969251) (lf 55528088969251)) (lf 8523341879) (lf 16711885001) (lf 130857723101360))) (node (node (node (lf 647215) (lf 3260681) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 12080783412) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393151171) (lf 12986944728738600517664)) (node (node (lf 10134659209) (lf 3522871) (lf 10134659209) (lf 10134659209)) (node (lf 92484965266054652776169490) (lf 16912449590) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5436465227) (lf 7449927719)) (node (node (lf 6375612447) (lf 3375461) (lf 6375612447) (lf 6375612447)) (node (lf 103916399648923) (lf 139653681234026) (lf 103916399648923) (lf 103916399648923)) (lf 1761367) (lf 139104127639757)) (node (node (lf 99517413531813) (lf 12080021509) (lf 99517413531813) (lf 99517413531813)) (lf 4228325409) (lf 68725718556749) (lf 140754200232120))))) (node (node (node (node (node (lf 286739) (lf 68726792364093) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 12483338298) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969645944864) (lf 139103322218715)) (node (node (lf 1302663) (lf 3293453) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 13422362641) (lf 4094009387) (lf 4094009387)) (lf 8486430125394151096454) (lf 141302345490653)) (node (node (lf 14563860617) (lf 3473723) (lf 14563860617) (lf 14563860617)) (node (lf 12550824083) (lf 14631256122) (lf 12550824083) (lf 12550824083)) (lf 6375989323) (lf 131407143526599)) (node (node (lf 6375596055) (lf 3539301) (lf 6375596055) (lf 6375596055)) (lf 7010609527555859234970) (lf 12617996333166656897094) (lf 16980484301))) (node (node (node (lf 172037) (lf 69826438225983) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 15704563818) (lf 127005338427555) (lf 127005338427555)) (lf 1017924579749298371) (lf 9298167940976811344028)) (node (node (lf 1204243) (lf 3277079) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 16643981329) (lf 15906218149) (lf 15906218149)) (lf 7969930299079227113608) (lf 6913040483)) (node (node (lf 32437539397651) (lf 3260741) (lf 32437539397651) (lf 32437539397651)) (node (lf 101716973625493) (lf 138551887888456) (lf 101716973625493) (lf 101716973625493)) (lf 1712209) (lf 8120999977)) (node (node (lf 10625756950164884652048) (lf 3285391) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4094074925) (lf 66526426882133) (lf 17114718443))) (node (node (node (lf 9740061023700435124228) (lf 141304359002361) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318121808009) (lf 12482723847) (lf 97318121808009) (lf 97318121808009)) (lf 117111747322053) (lf 140202833862875)) (node (node (lf 801725406134829203) (lf 3162407) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819243183) (lf 128654135607336) (lf 12819243183) (lf 12819243183)) (lf 129207314800843) (lf 15504007331)) (node (node (lf 1286173) (lf 3244369) (lf 1286173) (lf 1286173)) (node (lf 11437260579116744491030) (lf 136353804124246) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5704933395) (lf 131407546245291)) (node (node (lf 11476967587) (lf 3506553) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913260) (lf 14564384969) (lf 17248936173))) (node (node (node (lf 1417373) (lf 3260675) (lf 1417373) (lf 1417373)) (node (lf 10994736881380318609451) (lf 15704342535) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56630687948871) (lf 9371954918371161194654)) (node (node (lf 7822230220957683957892) (lf 3375413) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 797232803100295312) (lf 139650057355316) (lf 797232803100295312) (lf 797232803100295312)) (lf 13758980293) (lf 125909316706469)) (node (node (lf 10805813397) (lf 3162463) (lf 10805813397) (lf 10805813397)) (node (lf 16711622825) (lf 126459138850916) (lf 16711622825) (lf 16711622825)) (lf 12544200348022960848916) (lf 68726792429645)) (node (node (lf 55528894308389) (lf 3506559) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 122060556427466) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 1711436585126035516) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 14228168788) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 1695903) (lf 3244303) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 14362001425) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 141302345490641)) (node (node (lf 14563844233) (lf 3350935) (lf 14563844233) (lf 14563844233)) (node (lf 33538661834789) (lf 128655343566906) (lf 33538661834789) (lf 33538661834789)) (lf 100949364644900102929465414) (lf 130857387704486)) (node (node (lf 12819112095) (lf 3539303) (lf 12819112095) (lf 12819112095)) (lf 846779546229620890) (lf 12617996332616565440534) (lf 9298226494919463764140))) (node (node (node (lf 1220741) (lf 1720444884026638398) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 16912523388) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 1826911)) (node (node (lf 5570207763) (lf 3277083) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 17046683665) (lf 3288719403) (lf 3288719403)) (lf 972891882211803272) (lf 7181492323)) (node (node (lf 87421711769747) (lf 3227975) (lf 87421711769747) (lf 87421711769747)) (node (lf 828761849185206420) (lf 123159530176596) (lf 828761849185206420) (lf 828761849185206420)) (lf 12396576851988690042896) (lf 1925227)) (node (node (lf 1008894837821505680) (lf 3359091) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8389107741) (lf 53332287332425) (lf 16040911055))) (node (node (node (lf 368657) (lf 141304358969569) (lf 368657) (lf 368657)) (node (lf 828755251310133384) (lf 14227767303) (lf 828755251310133384) (lf 828755251310133384)) (lf 7822338331541218279556) (lf 123710025162911)) (node (node (lf 10182836931262867980292) (lf 3424553) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040452267) (lf 12080037940) (lf 16040452267) (lf 16040452267)) (lf 1053962173398221003) (lf 1876069)) (node (node (lf 6241361947) (lf 3391829) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136309) (lf 15302606948) (lf 66524279136309) (lf 66524279136309)) (lf 51133264076883) (lf 129207851638955)) (node (node (lf 12013854883) (lf 3375485) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 15101272277) (lf 17248936113))) (node (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 16912449543) (lf 129204227498147) (lf 129204227498147)) (lf 98531217821735768159698950) (lf 1843297)) (node (node (lf 10256632915856606773254) (lf 3506485) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187619) (lf 14362001462) (lf 3557187619) (lf 3557187619)) (lf 14832771277) (lf 125909249589412)) (node (node (lf 14832345237) (lf 3342687) (lf 14832345237) (lf 14832345237)) (node (lf 11584834534455804051498) (lf 139653278580836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 119311307415701) (lf 15906726117)) (node (node (lf 88255274414894044227608580) (lf 1089543) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 140200551866527) (lf 122060489179290) (lf 1851570)))) (node (node (node (node (lf 1335431) (lf 141304224522429) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 1785989) (lf 30239724199971) (lf 30239724199971)) (lf 6644359235) (lf 139103322218709)) (node (node (lf 139273) (lf 3522835) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 15033171985) (lf 11879686315) (lf 11879686315)) (lf 99135164195684672269221896) (lf 141302345474209)) (node (node (lf 828750302433935496) (lf 3473729) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11363464596172608782356) (lf 116561655005256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040730831) (lf 1071983720075411622)) (node (node (lf 14966579355) (lf 3441003) (lf 14966579355) (lf 14966579355)) (lf 4094124077) (lf 122060287959238) (lf 61030076833839))) (node (node (node (lf 73735) (lf 141304358887615) (lf 73735) (lf 73735)) (node (lf 3288670245) (lf 1105937) (lf 3288670245) (lf 3288670245)) (lf 97926090784102505085681668) (lf 69825498701903)) (node (node (lf 5570256915) (lf 3277089) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 102265856147496) (lf 3154468903) (lf 3154468903)) (lf 1486246156383649867) (lf 7181459491)) (node (node (lf 120407060603027) (lf 3162443) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638441930775) (lf 136353669906516) (lf 34638441930775) (lf 34638441930775)) (lf 15101206735) (lf 59930564976683)) (node (node (lf 6644080675) (lf 3506547) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 123709622509781) (lf 140203773485287))) (node (node (node (lf 630829) (lf 17249050849) (lf 630829) (lf 630829)) (node (lf 58827026571307) (lf 1785863) (lf 58827026571307) (lf 58827026571307)) (lf 1630279) (lf 140202699612375)) (node (node (lf 14295408787) (lf 3244331) (lf 14295408787) (lf 14295408787)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 59930162520101)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 3825639465) (lf 16913219708) (lf 3825639465) (lf 3825639465)) (lf 51132995624981) (lf 1062978719843958954)) (node (node (lf 8338730055520019054755) (lf 3473789) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341883) (lf 136904298930377) (lf 17248690353))) (node (node (node (lf 647175) (lf 3547567) (lf 647175) (lf 647175)) (node (lf 129205167055019) (lf 11274616849) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 14429708439) (lf 3424567) (lf 14429708439) (lf 14429708439)) (node (lf 3691405331) (lf 15435874358) (lf 3691405331) (lf 3691405331)) (lf 15906611405) (lf 7449927779)) (node (node (lf 2214846491) (lf 3490145) (lf 2214846491) (lf 2214846491)) (node (lf 11584834533905444192282) (lf 139653412798566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 118761551593620) (lf 139104127639781)) (node (node (lf 99517413499043) (lf 1187973) (lf 99517413499043) (lf 99517413499043)) (lf 139650795946142) (lf 53332555767837) (lf 141303956054201)))) (node (node (node (node (lf 1597603) (lf 140754468700348) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 15301910628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15235326147) (lf 139103053717709)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 15435874321) (lf 11879686309) (lf 11879686309)) (lf 114912455614601) (lf 9445746397716005126304)) (node (node (lf 972878685320429704) (lf 3391811) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 103916265447603) (lf 125357748158536) (lf 103916265447603) (lf 103916265447603)) (lf 14966972615) (lf 8121016393)) (node (node (lf 8191210140627843104918) (lf 3195245) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 122060220711062) (lf 69826438291503))) (node (node (node (lf 1122439) (lf 140754603065534) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 12080021511) (lf 101716168335525) (lf 101716168335525)) (lf 125907571876035) (lf 12913153249393488019486)) (node (node (lf 12013707411) (lf 3522851) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 14631108648) (lf 7449468967) (lf 7449468967)) (lf 129206375243971) (lf 15369789635)) (node (node (lf 120409073901723) (lf 3440975) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835947558) (lf 123159664394326) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15101206729) (lf 109411845445267746617638954)) (node (node (lf 3422904355) (lf 3408249) (lf 3422904355) (lf 3422904355)) (lf 139100906021021) (lf 123709622509769) (lf 140203773485231))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 15301640199) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 12147990677) (lf 3211569) (lf 12147990677) (lf 12147990677)) (node (lf 11215841098488869093392) (lf 126455917625396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755205) (lf 59930162274341)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (node (lf 11511308765289750364200) (lf 128657893703776) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 51132995510293) (lf 59930565189709)) (node (node (lf 29140078338083) (lf 3383707) (lf 29140078338083) (lf 29140078338083)) (lf 8523341871) (lf 9150593986187843240136) (lf 1153052362329948336))) (node (node (node (lf 9961593105864873607174) (lf 3178765) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 442385) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486173379) (lf 12986944728738600452128)) (node (node (lf 12416376981) (lf 3326265) (lf 12416376981) (lf 12416376981)) (node (lf 12550840499) (lf 17046683702) (lf 12550840499) (lf 12550840499)) (lf 5436465223) (lf 61029808365639)) (node (node (lf 2080595991) (lf 3391845) (lf 2080595991) (lf 2080595991)) (node (lf 103916399583387) (lf 138555109113976) (lf 103916399583387) (lf 103916399583387)) (lf 52232775721043) (lf 139104127639725)) (node (node (lf 125905692598437) (lf 12080685108) (lf 125905692598437) (lf 125905692598437)) (lf 4094107681) (lf 68725718556701) (lf 16711876792))))) (node (node (node (node (node (lf 548883) (lf 208915598770268) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 13422362629) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1441185969377509408) (lf 123709890977949)) (node (node (lf 1433735) (lf 3326221) (lf 1433735) (lf 1433735)) (node (lf 7315234859) (lf 13422960712) (lf 7315234859) (lf 7315234859)) (lf 8486466157489772093574) (lf 123710025179345)) (node (node (lf 14564139159) (lf 3522875) (lf 14564139159) (lf 14564139159)) (node (lf 837768498751226002) (lf 123157785346106) (lf 837768498751226002) (lf 837768498751226002)) (lf 6375989319) (lf 131407143526567)) (node (node (lf 6375858207) (lf 3408231) (lf 6375858207) (lf 6375858207)) (lf 855787295844221098) (lf 12617996333166656897046) (lf 16980484269))) (node (node (node (lf 303109) (lf 210015244632158) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 16643981317) (lf 783718705347707014) (lf 783718705347707014)) (lf 1613893) (lf 9298167940976811278492)) (node (node (lf 1543675923) (lf 3162395) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 16644186232) (lf 15906349229) (lf 15906349229)) (lf 936859236700815496) (lf 7181475939)) (node (node (lf 1270031589472165906) (lf 3342661) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103915996881045) (lf 139651399532616) (lf 103915996881045) (lf 103915996881045)) (lf 53331750412365) (lf 6778593321)) (node (node (lf 123705863954589) (lf 3309935) (lf 123705863954589) (lf 123705863954589)) (lf 4094074909) (lf 53332287348809) (lf 16040943823))) (node (node (node (lf 13490266249) (lf 17249067261) (lf 13490266249) (lf 13490266249)) (node (lf 6789194545579406164104) (lf 12483354682) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 1220629) (lf 3211559) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 136350717116456) (lf 16040468655) (lf 16040468655)) (lf 129207314768067) (lf 15772442819)) (node (node (lf 2214830107) (lf 3293521) (lf 2214830107) (lf 2214830107)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (lf 5839151171) (lf 130307900137643)) (node (node (lf 12013838499) (lf 3539321) (lf 12013838499) (lf 12013838499)) (lf 1135011022429913244) (lf 16711885015) (lf 16040960209))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 15704580202) (lf 102816082665643) (lf 102816082665643)) (lf 98530627489893313900199942) (lf 9371954918371161129118)) (node (node (lf 1237015) (lf 3391797) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 12482723894) (lf 1466419) (lf 1466419)) (lf 14832738507) (lf 130307497435301)) (node (node (lf 12684894365) (lf 3211615) (lf 12684894365) (lf 12684894365)) (node (lf 136351858458792) (lf 128658162139236) (lf 136351858458792) (lf 136351858458792)) (lf 12544200349672429617172) (lf 68726792429613)) (node (node (lf 55528894341157) (lf 3539327) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 122060556427418) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 1711436585126035516) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 14362001413) (lf 30239321546787) (lf 30239321546787)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 1695919) (lf 3260687) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 14362484822) (lf 4094009381) (lf 4094009381)) (lf 48933166964805) (lf 123709890961617)) (node (node (lf 14564139157) (lf 3375425) (lf 14564139157) (lf 14564139157)) (node (lf 29140480991253) (lf 136351925076026) (lf 29140480991253) (lf 29140480991253)) (lf 14027448523) (lf 1071983720075411622)) (node (node (lf 14966595743) (lf 3211625) (lf 14966595743) (lf 14966595743)) (lf 855786745484361882) (lf 122610110881991) (lf 1957999))) (node (node (node (lf 1351813) (lf 1720444884026638398) (lf 1351813) (lf 1351813)) (node (lf 2751782949) (lf 17046683653) (lf 2751782949) (lf 2751782949)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 1812127763) (lf 3391773) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 17046839422) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 6913024067)) (node (node (lf 102815008792731) (lf 3260743) (lf 102815008792731) (lf 102815008792731)) (node (lf 846776247694688404) (lf 125358553464916) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448525) (lf 61030211084387)) (node (node (lf 1335331) (lf 3391859) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 66526963769429) (lf 16040911023))) (node (node (node (lf 630801) (lf 17249067233) (lf 630801) (lf 630801)) (node (lf 828759099802173576) (lf 14228185172) (lf 828759099802173576) (lf 828759099802173576)) (lf 8412634141899923931268) (lf 140202833862863)) (node (node (lf 10182981046450943836164) (lf 3457321) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 7315693667)) (node (node (lf 2214830101) (lf 3424597) (lf 2214830101) (lf 2214830101)) (node (lf 3825655849) (lf 15436824678) (lf 3825655849) (lf 3825655849)) (lf 48933972369477) (lf 1071986469458690250)) (node (node (lf 15235080355) (lf 3391869) (lf 15235080355) (lf 15235080355)) (lf 4228341815) (lf 136903762026697) (lf 17248919761))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 16912539772) (lf 129205167038635) (lf 129205167038635)) (lf 113812943986883) (lf 53332690051161)) (node (node (lf 10256777031044682629126) (lf 3522869) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187603) (lf 1785910) (lf 3557187603) (lf 3557187603)) (lf 15906513101) (lf 1062975421309026468)) (node (node (lf 14832607389) (lf 3375457) (lf 14832607389) (lf 14832607389)) (node (lf 11584834534455804051482) (lf 128658296356966) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 121510330671253) (lf 16980484331)) (node (node (lf 95119098552483) (lf 1106053) (lf 95119098552483) (lf 95119098552483)) (lf 105015844126878) (lf 1810525) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 139104127525053) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 15033171973) (lf 56628540137507) (lf 56628540137507)) (lf 97322144410151951708749891) (lf 123709890928797)) (node (node (lf 270353) (lf 3178773) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 15033573472) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 9445746397716005191888)) (node (node (lf 972865490509791368) (lf 3506497) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11363446580124630417428) (lf 117661166649416) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13893198023) (lf 8121016421)) (node (node (lf 12819095703) (lf 3457387) (lf 12819095703) (lf 12819095703)) (lf 4094124061) (lf 122060287959190) (lf 69826438324303))) (node (node (node (lf 188423) (lf 141304358756543) (lf 188423) (lf 188423)) (node (lf 2751766537) (lf 1187975) (lf 2751766537) (lf 2751766537)) (lf 97926681079912863791333380) (lf 69825498701855)) (node (node (lf 82814444134824463330082835) (lf 3391779) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 109962437656616) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 106993846205060452603936802)) (node (node (lf 120409073885339) (lf 3195211) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307680279) (lf 138552693194836) (lf 34638307680279) (lf 34638307680279)) (lf 123709085556937) (lf 61030076801067)) (node (node (lf 2886000675) (lf 3539315) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 119311441764553) (lf 131407411994831))) (node (node (node (lf 9887797121271134814212) (lf 17249018081) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58826892337187) (lf 1785991) (lf 58826892337187) (lf 58826892337187)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 99516339626131) (lf 3260715) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 14631206964) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 7315693637)) (node (node (lf 6241361941) (lf 3408215) (lf 6241361941) (lf 6241361941)) (node (lf 8120639541) (lf 17047437438) (lf 8120639541) (lf 8120639541)) (lf 46734814781461) (lf 1071985919098699946)) (node (node (lf 1351717) (lf 3506557) (lf 1351717) (lf 1351717)) (lf 4228309039) (lf 15101272265) (lf 140753462198480))) (node (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 11275477032) (lf 129205167022243) (lf 129205167022243)) (lf 127007486189767) (lf 53332555800609)) (node (node (lf 118208171532435) (lf 3473719) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959840803) (lf 15704342582) (lf 3959840803) (lf 3959840803)) (lf 8707854109071898132676) (lf 6913024071)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559979) (lf 136355146301546) (lf 105016045559979) (lf 105016045559979)) (lf 120960574849172) (lf 130307900350669)) (node (node (lf 125905692565667) (lf 11274616837) (lf 125905692565667) (lf 125905692565667)) (lf 4228358201) (lf 68725987057741) (lf 17181909208)))) (node (node (node (node (lf 873787397950718084) (lf 139104060407996) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 15435874309) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 1319057) (lf 3162391) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 15436226662) (lf 12685025453) (lf 12685025453)) (lf 119311039013061) (lf 9445746397715736690848)) (node (node (lf 972878685320413320) (lf 3178821) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 101716973740197) (lf 126457259802696) (lf 101716973740197) (lf 101716973740197)) (lf 16040714439) (lf 8121016361)) (node (node (lf 1318945) (lf 3244397) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 1777753) (lf 13503584176538450182190))) (node (node (node (lf 1237127) (lf 140754602934462) (lf 1237127) (lf 1237127)) (node (lf 101716705222823) (lf 12080701492) (lf 101716705222823) (lf 101716705222823)) (lf 117111747289283) (lf 12913288357932668928030)) (node (node (lf 10403111059) (lf 3178789) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 123156577386536) (lf 7449600047) (lf 7449600047)) (lf 129207314784459) (lf 15369789603)) (node (node (lf 120409073868947) (lf 3490127) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835947542) (lf 125358687682646) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8265082710607389065360) (lf 13355929156955920744490)) (node (node (lf 6644129827) (lf 3424633) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 136904298930391) (lf 140203773452495))) (node (node (node (lf 1286277) (lf 3195139) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 15301927012) (lf 58827831861283) (lf 58827831861283)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 14295474325) (lf 3260721) (lf 14295474325) (lf 14295474325)) (node (lf 11879702701) (lf 128654940913716) (lf 11879702701) (lf 11879702701)) (lf 7315497029) (lf 13134568224772871192612)) (node (node (lf 10537361557) (lf 3195229) (lf 10537361557) (lf 10537361557)) (node (lf 12416622761) (lf 136354475212896) (lf 12416622761) (lf 12416622761)) (lf 12544200349672429731908) (lf 59930565189677)) (node (node (lf 55528894275619) (lf 3408255) (lf 55528894275619) (lf 55528894275619)) (lf 8523341855) (lf 122610379350219) (lf 140753461969072))) (node (node (node (lf 1302673) (lf 3195149) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 1187894) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 12986944728738332016672)) (node (node (lf 14563860629) (lf 3359035) (lf 14563860629) (lf 14563860629)) (node (lf 12148170915) (lf 109963645616186) (lf 12148170915) (lf 12148170915)) (lf 6376005711) (lf 61029808365607)) (node (node (lf 4228112411) (lf 3424613) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 139654620758136) (lf 105015911276699) (lf 105015911276699)) (lf 52232775720983) (lf 16980484325)) (node (node (lf 125906229469349) (lf 442373) (lf 125906229469349) (lf 125906229469349)) (lf 4094042145) (lf 12839366271999003951132) (lf 140754200232120))))))
set_option maxRecDepth 524288 in
private def p2458773 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b043854be7944e32b45f38d049a8f320c2b34d45868e1fea676c87712aa16125f3ccad144e33b45f34d319a06201a676c3471a5a283c3fe859f0ba617645058a171a8a0ea46764d0398f627325f3c9fb195a0d1c51387fd0b3e171c5f38a0e995b289c6568d3113f633545078027004a27fc174831711da21cc4a987f70b3e174c6814d0d8f4a30c266ac5c70fed32b65138cd5195a215c50b4cad9a6227ec65685d3141634346a2c8511455350e43b89db1a0132b63fe8d3113f6009c012836513fe27dc174831711ca21dc4d689db109628bc69f83db0b0232b441487e9041a084c3c786a30e1a287a6a0c6311a7d34361d485f31a1933565138cd5141d343601380251a1933562e38d3113f6039c013802513fe0ba418b88e510ee276c2cb862d1a7e33545174d3f87b620aa69ec6311a0234ee63185849a7327044ac4d3797e61612699c9dd12a934c61b187f91a6e34c45f3cbe7109628ba5f3c3631a661ff42e985d91416285c6618be71a0134de2cf8d3586c61ff2699c3db13fd34c65078d2f86c634b62e387fc97870f041df8bc29a571aec3f64d29827e0312693c027004a324e1748c929a4b07fc691c6bb1a431db43754d1f87320dba280c4ff0a0132ee23c84aa92cb27244b248938052009465d486b80fa21ac4494867911e219c4b4863c9a3b0e7c1b74d1b929a27444b84d198832121268bc3b9103d345609f838e9a271e040354d118eda1f6a687c79b104d23364e088cc9a1b0c6c685cba91015342622486e8978b1e145e24ba9975223a2676c5f319da330a683cba9129d34161a387f89a07330c5054d018c6220aa67fc51f0fbd33f632e8cfb8f7e20ea67cc6b919ef11e43854cf5904e33ce63d896e992f20f464b883e99e30b3c0484cef90de25ca676c953101621cc4eb4be797ce276a675c8e712211406280882691cf27444734ce98c82165a4bec9d112f93186630882899cf11e42cd4ce58f221c0a671c8f113ba243a670c86f137d337e37d8828914f27244534cdd937e27044894cdb83360fd266cc82b0a1620a266bc2fd071122a64e588a899ab19545094cd38b9e1ff2668cccb11c9333e31887f318fa20aa666c5850a12209a665c87713b620aa664c3b90711330e01480251985331e0ff86ea998b112c0354cc38a82158a660c3991015233e43888ce997f194c26285ec997b1e2c0354cbb8be6159a65cc7ab107932de4de8cb593a2273a659c5b90ff932c62dc87fa995f170c3fb4cad804e00941748317067a32ae5e488e4995316fc653c84d0fed32963168596994716d432585969943195c2ce4c9f8f1e1c3264ec39306d9326e26385ec993318042f348ef90ea23ba64bc65f0f66024264ac77f0fc1324e18b8c9191ce21b4647c9bd0fe5323643989529917158c644c98113562542643c953190b25dc4764c8393a22532640c3610ff931fe0ff824898fb26ec63dc9dd13b531e632a859c98ef172c3fb4c7593b621dc4dd87f2919326e44644c7386da23fe43b88fe98e3009c012831698b711e462d4c6f889212b2636c07d18ce222a635c85d114e049a634c7751035319e43088a9024d31962c2883118c72564630c9c113c1317e23c8710925b26e44964c5d88ca161262dc5b70b31316635c871098af1eac3ef4c15982a239a62ac5bf18a7215c3fb4c5188f2170c2cc4c4f915a235e4d288d6989b0bac1cf8312989721342ec87fa9857139c6154c498b72165a623c2ad04c1311649a89c9123d310e37686eb09e61e0c0354c418dda1bac279844c9867147c6194c3f8f82147c0484c3d84ee1d5a61dc7a30ead30e6353875b0e7130de353875b176a1ce461ac9cd132327744c84c3385a60242618c84b107530be362801e985b1a9c3a04c2b89d22062614c37b0bcd309e133838a984b0fb41f580909847211c41f4c21908e206a60fc55f08aa109c2124c1d8d8a1fb260dc6bf0fd930664238c178f6220ea60ac9d11379304e07580e91821262e4d5898a9823085c10c8bad975a002a607c8471075303606385609817211c41e4c098626075c3774c07884e1ba2602c0c10fd9300e1f6865f108530061c48bff8336179a5fec13f0bcd2fee438898097f3084c19e4bf78bb62c6a5fac5870ac22fce5f3895497e313d43a74bef8b3e16545c24bed90da239c18a4beb8d821fb25f4c85f00152f9e43b894a979b002c0f38bcc97cb183c0354be3877a2ef25f0c303060a007a5efc7510eae0a9c274806a97bb17142cc4bdb91162f6602b8bd790c221fa5eac85b00152f4e36384c70ea92f4636386c9003d2f3e0058bcd80ae216c4e4887c979726ec5e4c9dd11e12f1e422883a97832f044444bc58f0e01aa5e1c78500d52f064e48940977f211c40e4bbd8efa1dec0354bbb898a2ee632c85e4976f0f844144bb5875220225d9c4790b292ec62188b1a975f13042124bad80fa217c4e5888a9757222c03e4ba990de274a5d3c41d08361d3a5d2c479174708843884ba1808e09325cfc0e10ae92e765c287f297370d443f94b9983fe1bb25cbcb8b171a0d440ff8b9586b62aca5c9c59f170a15c42248b9197222cf42d98b16972316a42d58b1a971f2ba42d58aec971b0d1c1948b8b86a20d5c5664b89967e16a45ac4b85970a2e1c59485a916592e1e2d785a516792e1659a8b450b422d7a5c1c02d0176057c0a0807f00d5) (ReplayFast.packedGroup 6 0x2a2c5478a970b421fbc2ee8e431c8f1fcc722c35114fd390e2d08541014602744dd89bd10ee21b44aa894d17ab16145ea855e985f28dc4fa86c3185d39065458a8f0bde027c04e868310e637f455385a51c761fcc4de886d129a388c71fc0c7022d38f635c87ec9c77027c04e8e39868e047271bc7df0fc21eac3bf8e35953e38ce38b8a9a9c5f2a2c5478dfd154e169443985ef013e027408e8117068e031c3f98d551c4533be67789be9c570e444054dfd9bfa1a143fb4e079a6e388a6fec08300fe017402c86690c562fd642287f690e72a2c31685ef010601fc02e80591bfa2a5c334862b17ea2a9c422887297eb2a3c2d080e70a822fd42c380c712aa38bc43b8a7b137635e26fec0e715162a3c2a0862d0bde027c04e8dfd154e16942c38bf512aa031c43b89bb1c0e047a6feca8b0bde18b434288739c5629ec0738a8b151e1504051809f013a01fc51b8a7f01f20ba400c80b9017e030408f834706ca29dc71988f910e625742c3858d0b4611546fe4e338102016c1a0833f04260f341ed83cf153e2abc541883d071e1ed413d4e2b813e02747158e2f154e0d8c08f4e2f81ce2a3c2a080a3013e02742d2858712aa21dc4a5855f084e047c1af8e2e9c631ca453b4e2f94ee1ca4716c4ad150d38ae03f8a37017203e25fac54117e9385669989ba9bfb12ac5434df98f1e1f6a645c5410abd3226655833e93071e3c413498188aa129a4a8c5ef0cf121c630585e4866b37e455186a70b3e031c4c18aab19162a2c19a85c70bb62a3c54385410862158c4a8887113021b7c4288df4866b2a9c6fe8aa7191219b45538c8b0af617746458a8b0a82031c08786cd0b3e028c050809d146e016c4fa87250e2e385453b8a9f049e37940e18aaf041229fc31880d3003e11cc25384270ac6252c4a6887710da25544ed89bd0b0e340419a87f29c530c6c713c391103d260e353875b13062a2c645c5d30ba236fc553498393062a9c6458dfd952e175c6df4c8b8b3e17cc40389d310de253c7118c899bfa2a3a4c1c59f191632242ed8a97151e2a1c2f984311306388a712c3610ff1388e2a085609913322c54b859f0b7237a454586df0be63222710c717153d387e051809d0e4e36b2644cc890acd3876302881c991716fc6458a8e9c37132c2f64e19908e206270bcc9106353856050809d0e4a094453b4def814602843ac875b1bde2aaa708c9e71233100c43ac8751231382e26585ea9c1318c44134c8b8b3e17542e58a87151615042188c8b0dbd37e67048aa71c22075c7058a770bb637e2709c8450ff138467048aa71c220d8c53d4e1183ca383e1b28a769c1b0bc419f4e0b814202741284e098b3e1b6c43689bd03ae028404e872514ee0944703c3470fe5381619e8e03845a1002700c54710b923c61e7833e8db723c453b86db1bff1c945534dfd8b8a36fa6fdc5430a8a2f3a6f5c2ff0602007a36dc8f114ee079453d89cf135e25340eb86db1bd537e63938a869bef21443fc4deb94fe1c9c54385cf0b862a2c54785411bd537d605180a11bdb1d643f04deb95461a9c2cf85631bd6031c19783911bda2a0c1dc8aab1be71d6c4044df1814602846f7c8510fc137b617887e89bd70b9c3f448f183ae028404e88f1154e0d941284de98b8616e454384311515374619e8c6111e923c66e88a9f03ae028404e808100b6092c106822104f609443668de5155e0d1c53f859f01460284040807f00ba016c3f989bb10ee23c44ed83f507b60cf441482e705e21e3c54187db0fbe1e3440983869bcf002c463885f9396217a5f4c0a3013a11e4253486190c210b45f44bdb97b601f26f2c0a30142017402d87ab1b8e378e3c687da9bc30a3c14484089bbf0ba419f4ddd8e821cec26a84b29bb71d6c5da4dd98f2235426ebc1a107b2101a6eac36104a1374e3058a929ba31c5c38c8aa70bb62a1a6e7c393080537363028a929b970d5c6e4c2eb07260c4a6e3c0a30142211c62b4dc58caa2a4a43ec87d00ad370e05180a10fc137061a687f29b7f1c8c5434dbb8c5a36ea6dec3a906ae36cc4054dbb8bca2a4a5eac455084e129a42ec85d17a936e63208a929b6f117c2c24db5938a32342b04db393a636c643789bf0fe536be1d4880a9b5b129c5434dab80fa1e84448896b134d20b61ea882c926b272449a43c78836139422843c5878e01941e24da9903a206c30f8bc49b4f1a943538b710f462dda6d2c80b139a21dc4ed8bb69b4713bc27586e89b431ebc112870c9ad312046b44d9f89ea01ac30d878c9b3b13c42264d9b803a11fc38587110f5e089a6ccc4f108a1365e3d787de9b2b1eac54f4d93807e010c2ce8a529b23016c02e80a30f1a1f826c7cb270e4e2db26c6c02f006228243908d8b8e4e288450e8d898d721bb26c3cd85163e1c9c5614d858e32360e38d8ab69b03165c24d859c97cb18445f24d7f8f6214cc3ef4d7d8bae1a7a6bdc4770e1535e61ab87f29aef16946614d758a7a12aa6b9c7e1058e1f5a6b8c9bd173535be10f824c9adb1ae45cc4933935624ca6b5c4771ad31eb43854d678eb21ba26b2c4550e29358e22485789ac31eac3864d5f8e1a0f3c6aec20d0679356e1f08d009ab3288c3ad8a1a9aaf0acc2034d55990626f26a9c2a300d535461ed88289a9f1a8c6a6c20d0e19352e22485749307254c36f8873130535261b187f8995b)) (q (ReplayFast.packedGroup 6 0x16bc5578de90f1e0f6c1a887f318c331844df4ead8fda1d3c3a884c703a23ab276bc7051bd13b3e7678e37908e38da76ac0e70b393b3e76786290146027c427869f107616f43d58ed39d162a1a767c05900ba3b3c3154ed1803602fc70d4ecf9d9a3b2454f4ecd8e2e1c7454d8a870b6e3aba765c59f0b662ecc5434ec98c52020403f87ab1d8f210c41d886d07dd39ce3148e73107d3b1603f80591d87030c0a04ec193ea28dc6f587ec9d7f211c75ec7ab10753aee051809d146e020c25584ad0876122275cc485003600742108eb7860e1fb24a6c0a3014202040418de9129a1f8275ac0a301421d643ad87db0f462a8a759c2210e193abe38e8eae9d630bf46954eaf950e31be051809d18dd3ab65f082789aab35542af4eab86021fb26f8c8550d3d32163bf8df092a7254c64283149d530f544144ea787260bac18a4ea58722206a751c5d7150d3a8619f8c1306792236446807c9d3f039c08a4e9d8fbe1c746ca4e9b8efe308271bc0a3014238da679ccf30cf53a5e38e8dc7153d3a2e38e8a9e92eb25dc4ba486d9526213c436486f9d162a7a436caab1ce629fc31485ef146e017402c89f50c563a5c3f682e717c20bf41bf8a7b0bda0ea41a4841b1016273c4e9886d10de26f44748315018e15d42cf85d30fe62a9a74bc05900ba18ac54b8e7314fe20d431480a3013a30c455383511d2e1fcc2cf85a90b662a3c543859508f212b454f84491c653a5e55587eb0bde28dc4fa89bd10da273c74d8aa3100e202c3ad839115363a5c35f86bd071a04fc00f4e9b937a21b44e787eb155618a42f78a3713ea2f4409f85ed0e9a38ac1c64e85803604fc70d4e7390963a14314805d00b22a9c423884f15562a5c3158e731d331e944214e738c5217bc74b838705ce0bf44218a7f14f60d446d783a913a639cc43780c711d20c5274bc08100b609ec0e981d10fd93a5661a873a9d27131c5e983830bd93a4622186e89d0b205402d80590796213c7424e8b8d722a6a742c84b14fe016402e88150c562a5c5558391154e03841a886290bde39cc4214e778eb21f6a739c7ab153e202c4e7886d137a1fcc2cf85b30e2e15d473b8a869cc7027c04e83630ba639ca6e2c7590dd518a67428aab1cc6371454785ef010601fc3148685106e212c54b8663154e16a42f08a7f06a21fcc4de886d139e3a2c6608a831c56335a745ce8b15553a3e4de8e8d90da273c6d74e8b9b5e29ea314c62914fd3a2638e8a869d07028c04e84490ba212b2314c5ef0c5237145478e631d0a028c0508e87154e1f7c3d28aab06a2028c050809d0fc236443ac8807139e21b44de87f30b3e16ac7414e878ba61fda742cdc50c52020c03f860b0c2a198a73dc6011525398e6e28629010601fc33486010cd5371673d8dc51cc62aac557862d0bde39be05180a11cdd3a0e6378a869d0316e43fb4e7f9016079473ec9d911de0c4a73dcdc51cc618b42f7808300fe1a1433385e1155621de53f8aaf010201fc1fa8d3f13b621dc4e6880b07220ea41cc8a7b19ae2a0a73cc0a3013a1c942568e7788922a6a73ac09f013a0d1c1a68a7b0b7639ce070811e9ce3340c4054e6f8fc21f7c3ac8e6d8f1e39ae4038e699a06209a716c0a3013a1c8c7164e678cf6202c732ccb512e1398e314808300fe182c30a86669cc30ba41894db981b60cba36dc3f90cf51a0e07083668c53017402c86830c52192c32a86228c5318a43418a8b0c5a2abc6dc8a971c921b6a72ec749071d39263b780a3014202746f4878f0f461f8454f8851154e16bc41389db10ee26ec3f987170e3e0d1c1ab8a9b14ee29ec721c1ff04a11b6e5518aaf0db6209c3c78de9814602843ef88110fb5325605180a110a21f7a36dc0a30142276c4ef887710da25ec4dd8e43154e214436d8c9515351b6e353872d1bde1fdc36d8de90dbd390e2d78e469c83028c04e84aa9b7336e43414e2f87b634fc19e8e1393c237f64e088f4983f27844c4c9c1131125363b787c290e71b043a746298d06017402c862b0c8218a2341ca8b0c5a020c03f8a8f129a2abc334868310e637f455385a51c7625563f989bb10ee276c69f8a7e929b017402c894d0c561914314494d80fe020c72086630bbe2a2c5478a970b4238bc31685ef146e27d472487eb1c262a9c2ee8e5d12aa0c0400f894d1c8d25567218a7e929b15044dd89bd10ee21b44aa894d183e1612721caa714f60d342d0862d0bde390a72ece411c5e2a2c55385dd151e2a5c2d0862d0bde0bfc53d8a7f069a390e72187f29c2717bc4228e131cb71fac5458a8f152e16840408a370bb635241b28a871cb2396c1138e5d1536397e3bf86ea9cbb15047288431153e157c388894b08aa33b272dca870fd62a3c5458083146e27d400e81cd090631043888a9b1ca22a7a72cc05b13ea071c1014e4980fe020c72086630bc238bc31685ef1c91395e08781070189395600c801b0d95394e35c8de49c9f255c4e889ae9c931fb47248aa7108a393c5f586b9185e2a6c19a8e529c9f2a2c5478a970b42150451b89f5153e393c35e86bf003e176c543845f0b0a255443b894b1c46031c729c0c5020e1fe2727ca9f15162a3c2d08a9b1ca2393c5434e518a82117c218858517e6157a727c0a3013a3934210841d094d3936051809d010628dc02e89f5091211442534e4b908a1c6c70787f89c93) (ReplayFast.packedGroup 6 0x3c044258caf1db230943d982c51076192c77a49af935e1fa2247c48f091a19e2612ced91e0230940484eb983e61baa612c84b0cbe065c76c8f01184a3c1c6578eb90b3a121421087ed1e16308418e87f89e171dfc3fc83611e13361c5b28efb963a1c845604d939e023b64425857b0caa20fc41d8d0d1b261ecc0488193032e179c2f6859d0c1e3bea783cf011db2212c3d58ebf0fee20f432f858f0e2633c60208cf09e0b1ecc781c3eb10793c0632e8c189dff0b843d987de9dfb00b401885749df7107c2654ef994ae024277bc29f07853bd63ec87df0f0a14fa779c2eb05d22b9a778c5b90ae53b6642580a10146321454d87df10961eac54f8ed90fed3bbe53580909dd71c6458a4eb99d721672764c01b003a3ada74fc6a50d4e2dba737c1610bd522264e488889c9f106c2654e4b805a05ac5e24de98fd2393c2c24bc3943a2f0c56d4bd5805a00c42bb494f953e253c55789591d91253e54f8959155621dc5538a9b11ea2a4c2f78bd5152e180454585410b4a1c8c5438eb5100e274c4e0894f0abe109c2eb8e2c97ab256443b88f50bde19b43188aab10462164737495990ee2a9c54d88f50af62a4c31480a3013a17bc302860b152e2e1454585411c962a7c3918a871d7e37a4557878f0c62209c4f089c1129e25645ea4e4b90ee38ce7198aa6987701f4076888f134a22925e8c2eb062525360638e9e90ef2f4443b8a9f190a2a6c7258bd110a221dc4a64bd197a2174c61d8aaf1d9f212c3fb4c3b8bde2a4c47a887717a2180454b8c3b153e15ec75d8a8708be169c55580a30142027c04e80810106208c3188ecf0fb61e3c3e18e090d76278437489c10ade25642c580e7022d3b3e3ac876d15461e446988e089d8f1e347744c3b8af630ec54d4e498eb6201a61dca9f0e3230ea6f5c5ef198130ee75d8a8697a318a4051809f00b2017431588571dd521de5e8862910ee30ec4228e5a98772f4454988770c163b3c54b88f515162abc3188e4897c327d451b8dea90ef3b3c54b8bd10d822a4c47a862913ea28dc2f78aab0fda30ec5f08ec51d8e2abc31888769ddb1e8c3854c3b8d82131c2f68ec5070630ea688c0a301421e8c6884ec797a218a4040807f0f6a3b1a76bc5cf18dd3b3e31480a3013e3b5c54385d51d9d3b5e47a862917a22a4c2bd808100b628dc041848b0f463b5a775c5d90d3d3b9e683855e9dcb27044a74ed78d821c2c241801d098e1d5c2f682791ce70e0c3f64e5b8f6a20ea5e8cbd111ea016402e85ef1c1e2aac3fb88570c56396c4ef89d1139e36bc7318a7a9cb7215c54b884b155e350453f4e0f90a21fda5e8ca930c5227d402e8bd11ce61b0c35c8a9b066a396c30584511dca1fe476b8e1f1c1d3b9604f809d0fea045272dc05d17a20164772862b0d22396a772c6b91536017402d878d0146028404e85cf150e36443ed87f50e4e1c1c1278a7697a32f4402c805d1dca1a442e9862a9dcb2f4472d497f938225fa72dc0a301421f7c3d58aaf1cb6176454b4e5b91ea2aac2f786311cdd2f4647a857b152617bc302860b152e32144288de50ff22abc3188e5b0fd923d654788f5154e171c5e84ed98b861c645434e738106017461786c11da12f4647a8aa717a2214447a87f7154d2f465e888f5154e2a3c02c805d0b7216fc3154bd194fe2aac54786290bde165c0738ee514f62f447398a83079e3b2a739c5ef152629fc3148a8f0b2e039c2ca89f5146e2f8420f85ed06fe39cc5578ead87b63b2a5e8ca930c522a3c2cb8ed90b2a028c050808100fe016c02c89f5146e020c02e80f30fda3ab46178bd1084205042428c6f0f1a3b9c774c7c30fb53b9e47a8aa710da1fda756cead0fd93b9676c88f51dc7398c5534ee18806338c19f4edf8e9a17b276cc62911ea2a9c051809f00b201743158ecf90ae1a7a765c2e91b5e0d2476e4ead97a2108470d48f5951e3b6447a4df58b6e2eca6f6ca970c022a2a47dc723153523d67678aaf155618a4051809f00b201742f78a7f11ea37b447d8a9f1bea1fcc766859f0d3e18aa6fac0a3014226f44df89d11382273c4f088070eb21f743c78d509bdb23d453f86290146027c02c805d1cea18ac2e0869e91f72aac2f788f51bea201c4e989c1137e2a4c31488fb0c023ab454b48fb91ea2aac31480a30142027c02c805d0bde18ac34f859f0fe626f44e889cf1bda201a47aca7f1d9e2abc55586290146028402c805d0bde0d4447a88fb151618ac348859508f20f6c54385b10fe626f44df89d11382273c4f0880710521d646fc48fb9d9e2abc54986290c022a5c47d8ead9d961fca47dc5ef137a26fc4e889c1139e27844038ead11f62a0a756c759014602846fc8bb691f71d6447d8eb5153523ee4fa8a370d721fb4374844317c123d653f83511d9e2abc1ed88f501ce23ea66fcd111535276e7668a9e91f72a7c7678aaf15562a4c314808100b601644fa8a37010601742f7859d0b2e167c34887f30c5626f44df85b713a2270424289cf13c2108440388290eb21e3c3c88ead154523d654f8a7f1d9e2abc55585ef06a223d453f8351014602844038daf0eb229ec4ed834311f6246c4f38df91051276e54f80a1013a08341098a7706be093a47ac9d3139a27044ee88f513b6337c1a14edd93a637f419f4ed9951e3b6453f4edb923623ea76ccecf1526181454b860b1516))) (q (q (ReplayFast.packedGroup 6 0xf844154a6f96162bd417883e106d929ae04586688ccb1b2417f87ec8cc31994046866094cf0224042866894c71b1c3f64a5f888a129252dc19901f1295e361870a806b027401a4a53801a003c1834a4f8aea05b42b84a2d8c5218245164a4b852a1d42523c0e10231290e4d885a9003d27be00c830113dd28fe56c8ad50b522b8251dc02f005a0cc251bc04300821c524e4c1c5139128d60f28c4c945b177c30689cb00d527be06d832d06560a8c10249eb85d60d540f2831293bb0f3c1a7840093a31aec22184c70849272e3a7829b0ead272614b820293831b0c6cd49b98b46394200fca11003d26de50689b6936b28044da49b3945a26ca4d8ca19136126be51489ae935b28c44d649ab944a26aa4d2ca09134926764fe899c92f328844bc4977943a25da4b5c9f912d5257e502895e92bb28544ae409193ea02424a3c9f5128d24fe4f9893e807b00ac01e403393da00ca486c021121901260178f50806b00ac0244023812a00d4011409193de024200bc0170121005600a80908027004c048401f94a6007a4dbca4f003d26d6521801e936729bc00f49b194b6007a4d7ca6b003d26b6539801e9357299c00f49a59496007a4ceca3f003d25e6531801e92ef297c00f496b9476007a4afca47003d257652b801e928f28dc00f493f946a007a043c087003d0216042801e8087010c00f40418082007a01ec03d003d00ce019801e921b27ac00f40898112007a01fc03f003d015e48680568017243400548fd921a23f203ec96b00f924f64b58946910726944414869934a21a2432c9a510c924be4d2892e924b269449248df934a237a43dc9a510f50bee4dc82fa90c726e443148c193722302451c9b91145226e4dc889a926f272c4ce491d9396257a48dc9cb126d234e4e588d29133272c44c48d193922342462c9c91189227e4e4889e9173270445c488f9382223a483c9d1135d105e4e8841691232744448415b93a2056a480c9d1120122de4ee88b6910f246c44340b7923602da471c91b120d14364bb850c917b25dc4ae41c1935607023f4c9b70fd122ee4da87e8917326c43f448b7935a1fa2457c9b30fd11ade4bc86b68a1b24fc2864895927a143220bc91d082d0bee47182fa838322ec0e04891916e0702447c8b90381221e45e81c082b722bc0ad40b7912a02da03ec89100f9220e447807c80af221c02b48819102015a434c88300ad002e434800a90cb2194005486390c6002a61ec6c91879366e00b8d9a982700dc6094c11807230425cecb9d16bd2e4e3f78b9290b7009c42d4f458d763dca5e1c77f178536460508d9099cb1ab467247ff86ca1ffa6d0c3651e89332617e8cc89af31b146d04d27869a349a61fc5a91af111b60218c3e81df00dc07742dd81320b720d2c0970349033e01280ce83d3009c0f441ed804e07b20f5c02703d503b601b80ec843b00e410e421b8072086a233c03b08cd11ae01d846c88d300ec2354439807611a221bc029086d10d60148434808b00a421c402380460112296c09b0a59033601280cc9ea30a5c7a844ef814613ba68cc0431a3136760188d9c9b3300c46cc448980861222241c0430905121e0218486890b010c2424049807a012229fc0a30a7d039601680e485cb02841724c478502311a619c0431865089e020822681f300fc07c444d80621132105c02f041506b604f81ac84530104114445180621142227c031089d114e0188452841300bc1044205805e0812103c02f040d080e01782029c9f139472743c780620f1a42dc6a50d5e1ac400581eb10b6272445f4f8d82de18ac7c5c06907953e2626285e49f0f1f6428a87e09f0b1c8c58a4f83898a1b043db874e9f031b0438a4f7f8e2e2cc27bec0470955265e4d58996939f273c3f94f7b808e047a7bccc751c113d9618988e9938223a24c9c1fd0dd5222e4e8899290ff3d9c3cb807d1116272c43f8f650ec61d8402b4f77808e093a7bac4470de13dce3bb874f09ca1ba24e7c9cf13793dc60ca83889edf1dc43b9806a9edb2ef440d4889911201f27b5c29b04f53da6325883e9ecf17e41d8880a9ecb202440383b1075e17dc02b4f63857e0af419e4f6187d23d7e31b882a9ebb055c18a486790ce01f2442c05712d622127adccb512ad3d662e387fa90bf217c0054bd780ae2f5c46e49239372248a7abc2b1055e0cf27aac275070d3d4e06383149243250c4e589208fff176c3ff4f51838a08227a7c04702293d362f7881e9e9707340e583869e931e3c7a3c4550e153d1602385db02393d0e02384ac9e8311cc38549cf93a2273c4044f3f8bb61ff279ec791104d3cee2968bc1978201f279cc277070d3cde1c88f3583ae0c4a799c43d0dd13cc631685949e5f11c42ca4f2d8caa210a795c13d03393ca638e8b149e4f14f43ef4f258ee21d3a4dfc9bf138227844134f23888e1ba2790c38f070e05845ef4d138f06344a78fc07d1112236a494c9c912513c7617883e106dd3c6e305881d07e7179c2f282a702c230ac03543f187e6022c1f84f1993a625cc2fc880b02a219ea78bc3e91e2b18ec4154f138c3e18740354f118c32186c0354f0f8c5e19fc27e85849e1b019c03483c29e1716846454f0787322c32620cc411b2700c437644ef89de14fa612cd9314ae3092780c34f1deb0bc476cc3cf0679325e17387ec984b3c0476c884b192e) (ReplayFast.packedGroup 6 0x167c2d48b6b16e62c9407d8b46a0d31c7c3948b731bea2c9282ec9bd138e239c480887520a53c6e1b48f1b14622abc5658b3916fe182c40e881907e60a9c3928b6d0eea41741e14f1b9e362cd455c900f0c62419e82f8b28a0a70bac1ea839320d13c6e829835520a6182c40e8819054e2f541b48ff51f2218b478d85e70bca01740418aa717061c942bb8a9b0eea393a829c60b103a0e441758ac720a627847df900ca0a7182c5ea8a7707e618b47c8500d91d2338418a87f3018e167c2b94f599e923d6459b8b81201a18c47408b46a01b2b248068ff51f2140361a58afa9feb279c43a89df1202278447482eb07aa0e4c8064f5986d23d645578e6f16713d668298a8b141a2ae45448a4d201e18b431b86350c622ca41f9860f17ca3d648338b2f0f160f548358ff4a0db0ae4636506b87260bac4f089df13ce23a4480887520d30c541b78401080602a40a382d9019e226c4464f59868e3d62833ca8b141a403c316863116520fcc5f286110c1e419c4f08bc51feb206c14f83d510521e3c2e38caf0fba3fd42ca43f3903a0fcc40c506791d227aa807c2eb07aa0e4c1aa900f10554196054900aa0a70da48298e6f8c16207440c82a717aa3c6c73787750f1201ac82ec16102d617ac2bb90598a32393a829c60b103a2064153836900b20f0a817cfc906dd39be305881d10320a9c5ea8f1b1cde05ac0358c2b0bd602ec7b94e6f854e182c5ea85730aee173c279844f00d6106c7374f4995ae3d245a54db59b6a1fca811cabf0e3e41745ad4fc991c6279a7a4cb5705d63f247a48abd20a60d6481186370c6a2cac5098a5515222d5439285af169a1fcc4de89bb1906239c63d905917562234817890720c2418c2af85610822032443181b51b95418e2fa85f117b141861ac902585d64092817cb2b14aa284c2a1854510c607646e55023957a0d6459585af0fe626ec63d88270e4a2d345aa878f20462d443c8902f169d417e392871f0e522cbc5988b1520bb1ae423c8cf70efe1ebc38886eb20b7070c113505987c620a43c7879920462d4282bc1d903c237ea82acbab015e217a655ccab13d5414e66a8b52a0a3150c2a2885ca09f17c481c504d8e4e2c62825c22d1f753f2655e8fc91e923f047408b52a0932a745308bdaa08f1ca458e503f93ba2bf281bd03f0dd53f2681b862d1f923d2455e8b53208637d4822c71f169d410e3948b18a06f40dc5ab50418b7615c281fc1d71b9540f638f8b5aa06f3f245aa903715ad03ee2248c5b08f215d407d84a8a06f40dc7c889e119c22d4c81d859f1dfa40f42248c6f0ae23c4c3c586f10546206a81ec71f1f4540ee7df87f2a07314ac33c503787aa0e4c41589e113ce23a46708875206e1ae481c83571b961fcc20081d7046a1bb42248fa2a0730e4c56383550efe2f440eb86eaa06f0e4c5b88ac306ae372c81ac235080140ce0eb86f0a0630d643f9502f8d7233dc3858481204e40a2816c6ed0dd240ae1528202a0531dfc3eb50279b4614fa812c39b202307841894fc99d023d267e490111e922d527f1c5a10a8227844f28ee51a723f8c45c4f4996ae2cec56b8fbd204e2e1481282eb16562af45a98b510a820d6480287f3169e26ec35c8d3318f616147a4882699db33b44dd50238d761dd43a78819103630ac811502796ae2b5c7de8abd0ff20d1c175836915de366c1ea839313c2279c4748dfd10ea38145e850258d761dd440c881b0dd213c4811c16f0c454086113901f803a070c620501da03a2cb42d18b1aa03b16842d38b14a03721d44f35011a0222d5a80cc52917b540468088ad6a02f0bc41a7833ca02b0b645ed5011a0222d2a809c3e117f1404659d82eb0a962af41ea835507263404807c9e113be279c474890110ea403618a836f0806051c05481752017049c0679009913622aa803c3e1067d40163568791120e400e4ef8826a003147c2414fff8d721c2a7fec449164d3fee4f08ce1187d3fe622184249e8f3d1c2c24ff78d721ba27fac5110a7d3fce5a28ff18e4a2aea7f7c3e507c62f6a7d6c3591f59350e1ea8d4313753fb60678feb90ca22727f4c89b11013f9e04d80970cfd3f963928b529df32a4c77c4fe392ea161448f8678924f10dc0058926923f105427e85610abe032424684d7123d3f862ed87f69fbf23944f54fdd85d6241a7edc86311553f2656b8fc91699247e21b891f1252217435884389fb3228c4464fd794e63f5648389de9fa71aac35486a50076157c711843101923f4a281c03b0a063f4e21c800b12613f267de8b571f922af27e8c5f11f9f10cc2af4fcd8d4a241a7e5c72515793f261ea8cd113d53f1e4548baa9f8b3f0455e4fc3975622640664fc18e4a2d327dfcfbf06a60d645664fbf95620d3455949eb872627aa7decb57169618c459d4fbb85e20cf27dcc2690ea53ede32e865f002d3ed6289851d09553ece7ca84210b313ec61e78faf87321002790c2771e413eb63f98b891f571c9455f85a915753ea624f87da9f4f26bc4bb89b513562e6c65b8df29f4b2bdc3ad8af29f472afc2d98ab69f432db43928aca9f3f089438a4f9d84ee3dbc3a84f9b9ede1d3a7ccc08f0a323e5e3ab89cb04f13e56021803f0b313e4e28e84889b37366c7c8c3d510553e3e5bd875b16d93dce0ca81409ea32dec5b68e51873237ca6cdcd3f15cd364e0178d9294e7)) (q (ReplayFast.packedGroup 6 0x152c1ea839306aa0e6c85089eb17a22d640eb8cd5167a150485f882913c222e43518e5ea17f42fc868c6b90d762d6c867c79116b942861aa839307aa0bac47288e711fe31ec488836f06da20a4415840303020ae4285909f828e42364449035916206921cdcabf16c60d541c983d516be1c945ac839b1b9640d455f8b6316be0f541aa872516b2152c54a8a59105220ac84f8b850efe423284fcb63157e0f54415862d10521e3c5af8725152e28641b4857b213e0fcc40d909ba1362f92846c50b07261fcc85089c702f624621cdcb5f0a9623bc4e38b9d0fe616c48118b1a81f703ec1cd908d170143362a1854510bd432e35190c9884e1bb2863c88917562234431887d20c610aa862c1cb04f142f6431817d1156049a846cac906aa2b2485e8b7d07aa33545a38d0113c2277c4f3890110ea41f484650c391ca239c63d8d01168e171c57d90c191e6277c19f882b194b039c65250bd955229b42d787f3137a239c1ea83118622372a1cdc0fb07363d2285cc77511db1aec375439b87362b2c1aa90b5159642e45bf8aad14e228bc2a582eb072633545a485a10a822bf44768fc7204a2f4418a81d703b2032485e90c113d62db2860c6a306d242fe7f08ec9188142f61c982eb117222dc481891312960dbc83e90bc91db16841c982eb11ca23b44738bc911fe3234488833f067a0dbc83e8403080203a4107814705b642f685b8126a17715045a4495392a6388a85ccaad14e228bc17583590b5e1fcc4de89c71906239c48088751f8e40941c98dcb062a076406490b7216a41f4093836ea16f22ac456886310d217c421550b5879e2bf283fc729164d0e6e1cd907f216a3efc56350b586aa41fa859c5c508f21662858c71b16e142be2e28594a1570ae45ed46b78b5e1fcc4de8c8321550c462d787f3137631ec41586350c6e20a44de88e71f8e240464181d9004e0bac8578901190607840ec81e5004e0bac2f8906320ae22145d589070f321e7415c86b708220db41888562a15f427485785430abe104448350af90ca218c456888d024e0ae41ba50ad91122eac43e90630866159a855c889111a2eac43e90630856427443150a18fe626f44738fc712020bac40d8819072217bc1b7836d20da42762a280c91b6910ae2a1842b0abd41fe1cd907f214218c431a86370c5a42041ea839310524274855872521462be2855c369213d42a66708902a13f425c02c805b11ea427a84ec39b20fe0f54840909d1051428e1758a69154a428c4728bc911fe0cfc7ec80af06dd428e1758fc7062a03248514e059376271c5e488751c09428e5348aa51fb2428c4794fd9867e3d8c7ec80eea14724041b7906d06d9155e2af86a3084e1bba11bc02720ae155c2958237092942868408f90a12b140433c50938b5e1fca840c9e111d2279c43a83d50726100411a8bd0a0ff0bac53a8a39158e16bc1ea839321021fcc414882b137a18dc31a88e712023f1c18a836f06da0324836439b9a0a0e6a6e4c5a11c450e6e1cd909320fe0bac1b490a1214618b43188825213a37244819095103a0e44853c36f214b04842f350958c2242545e250a3873641fc6e489e11f2141fe83f81e506d23e4431690a1212e4272850c05900b621dc84fc3c31039425e84b83f30c222f1284ec78f06d2206c40c86110786426e14f87d8a1231e3c3ec4c4f824e313c131507fa1220f9483f50978efe2872849d093212e3aa284cc6a71685425e4f08dc991d23722849cea90736424c31a863707aa27844748fc703ca425c4f388750726100c04b8f1b0efe297284bc81b072240d64f388752069424e41389e710ea424c1f2907ca12b335450850938736209c848c9e113be24044f388752119423e2e184aca11b23a47e382eb18e237f41ea839308022f4418a836f06da0b6416d822d03b203240938fbb115622b446b826321174154842ca4110c541562a186b311710e6e6828a7713f20e6c316863115760fcc5f286110c1e0da482a878f210942266758314a10b171c2cb859501ea03cc0a085ed0a2e107c2658f95177a41ee364826d0ea1415653b89f9073618b41f98be504fe18dc51c8a7507aa41ec414439b947227dc53a82eb07360f541c9882b13c2277c69c890106de0db415c9081068e42143fd859f0b8e2aec2a088b90b0a161c0df8509082a4152840c9e710ea277c48089e111d20e4c1ea8a3914ea2f4483e908120f5421e1ea907b10550e6e682839aa10b0d1c175839306de05f43fd859f0b8e2aec841c5410b0d0e6e1cd83e5104e41fe4f3887520fb0e4c0d084028737209c4ef890113f229dc175907d04fe0e6c5f2881920fe09643b78ac4a1030e6c175828320ff0f541b6507d904e341451c8a7520f727844748fc713ce21d44ef890105d60f541c98f1b08020dbc18a807b20f302a409388ad11be0b7283bc54111713f1e175839d1eb3032c18a4f1b93ce21d44ef890113c223a417583d507260dbc1b68315080202a409382ad1f8d03ee7a48f591e3603ec5c05069802e004c02040fb96fa2b2459b80fb0c5a18c48348b46a0eb0c540a4836ea0d71cec26a874081f72cdc5648b7d06b203ec4dd8c7b104e1e3c8358b6b0e3e1ca45b98b250d721124386902b8dda1ba40e1902aa0e702a40934d218d723482838c6bb0ef21bba837c6b90dd541ae3928b7c81f71fcc392871f0e52) (ReplayFast.packedGroup 6 0x3ec1cf83d517ce2ae453a89f7215632c441589e113be23a465a89011b5e3d9c404836f06da17dc14388811136230487d50ff802a25aa87dc28721f6033c18c81b321dd43ee00280a9063243be36c81ea99630d1c3188abb1f7e32c456350ab93ee29d4175839f20ea42ac41589e113be23a465a890117a20c546d7836f06da0a0c0d980a90bee220444288691182236445681eb024e37cc03b8262a15741d451c8a7505d60e7c31b86352156274c4e688e911fe31ec18a836f06da20a4054906ca15718c455d86350c6e41d451c89f714ea0e7c6d788090bee19bc85587f31d022b1a855c2eb137a26ec473890118f62f441b68829052242aa5f3c35517cd39be05480ce991300544d74be79cde0bac1cf907521de441c001d07505d60e7c6d788090bde17dc6398003105627844ef89e511d224044ba8c71062a0dbc06380a90ae6167c7f390fc800736bc2f787ef05d60e7c3188be7000629f454685b91de243040638bec97cf2f9c6388c8913fd000e31b839f101231cc6d785f720ea0bac87f8869000600dc52088ad067e049c479890106dd41d6175839f20e943be175839f220e0bac1cf8daf101217bc2fb8c7321de440c6d790fb0cde289c693cd2713fd441e4e989cd11d223fc63d831506de20ac05486372015441644d80cea20720ac4f089df11d22404638831506de21a4054889d019d43ee6d7866f21f643fc3f98a689cdf39bc880c35505d60e7c575910120eb3d9c4e989cd11d223fc83a51019512282c175839f220220ac4f089df11d237f465a8901067e36bc1b7817d0bee437a880ca4d1512282c175863121fe2ca465a85c7218143fe31a863705d60e7c6d788090bee31cc5ec88851756268487f882913c2277c474890121be0dba87fc2eb073e1e6415c836d0ed2240c4748a3498e70bac63950fd9fd2033a737ca89141628345458b3506b21c9459790fb0fe616cc5c2871f162a39bc59850fb85d60e7c4de89bb196a239c4808c7b1b5e3d9c1b7882b0bee18dc86f50398bee40e287cc0a70a92161a87bc79116e143d6294867ea1e71ccc13150f188921bc2877c2eb073e2a945448725153243bc2cf85b321da2a12877c7f3137a239c18a80c70aee11243948a84a1db11242b850eb97a24094874c1d9179d439e2a480af0b0d43862218570a1bf0bac812831510d202a445681269e9332448304d4581f635145b18acb06aa3d22865c1790cf53d262f98daf13a633844748ee505d60e7c8498bd1146a2dfc0eb8b6d19aa2d242a08f0b219622e26a2c0fb07aa351455f8f4921be0d54175839f21ce20ac4f089df11d234e465a8901062a36bc1b785550ab605f42c390e0a1cf18ec870ccd51679437e55f90df06aa2a5450b82eb073e371487088289b8b0bac1cf87990f3a0ae45ae8b5b06da1b0448188e311d227645e88a351012075c6e28b58a1bf2afc52c8a17152a0d5486f50e585d6274c4e688e9117223fc1b7836d037e1cdc131805103c2049c871c0c90631437e175839f21be3364870c9e113be23a465a89011f8e40946d7836f0bf6425c453887ca1bf0bac1cf8883111222b486f8daf101217ec2fe887d18e740941438c7311c9437e17589d3139a23a447f909706dd3d2655f82eb073e2d7c1ac872516b23d244de89bb196a240463d880906da20a43ac873104a61e3c868875116b93d265af8abf152e28642a58b9d0e3e1ca45ad8b1b1cdf1ae48598d6919ee03d407989c10f5e005401f4d4585d60e7c2f98daf13a6273447488ff18f60dbc1b6882910560ae431b86351cde3d242cf90df14ea28e444188ad1a8a425a86fc9d3073e0d5415c88e905d62f448128315212e07642a888ad1172235c86bc73704c53d262f98daf139a31ec41586350c6e20a41cf82eb11fe0db415c836f13ae25d44e988e91dca32d444990951e9229d451c8883175622b409380cb063215840d990cc9e930d547a4508b81960c627a4cee5212a20ac31b88290572340447482eb17a23f1c812909703b222ac4568f4911ae171c13190c1211539be31a86370be636bc4e98ce11cde2b1c869cfbf212539be2f98daf13a623a41cf8e6f0b5e29a45528bab1152425c1a58af8a12f0bac7e383150192049a737c5f31b5e274c4748ee505d60e7c4498e6f06b229a45528bab1152425409380cb063215840ec90cca12b151406485609cdf17cc6d789d31dca224c4eb8975139a31ec67088e905d60e7c8498bd11f8e409418a8a69154a07640648e6e999b18e46664d3b8c7234ec6874f4994a22a34737cbc31a0b18d484a4bc39112434c5d540fb86d23d2407d8ae5156229ec5718d0515a6182c737881d10322b843928bc29a0b2b8c558909715c20f5468290d715b543763538adea1af1c9c7f08ad09a0b2b644fe8a7b21b20e4486b882b13c2279c6fe88751a0a100411890db9f762b3286cc81d10361e2c5f250d794f627f4316863115aa0fcc3fb8be50b861e2c568881b0e420a8c8378adca12f2b8c56c8ab10b5e0f543929096a13717142cb80e71c1a2b3284bca7b13fa3efc3f989bb18f620a4415878f0c5a425c40d909b103143563928adaa1a721f4215885ea17f1aac354885e873718c484140fb9e920da417580fb16c62d8450c8a97157e0e6c596860b1cde20741f98b5f072218b41ac8f91201a27821cdcb63157e2a5452c82eb06d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2e0c5638b8786aa3fd25c1c54b1f7e3fd2188c311170e2afc5af8f910c5a2e0c7de903d1bea44fa5c1cabf16c22e4c2dd872917052e4e5b08abf167a3a0430583590b3e16ac5c990131f593a063168b6106b20bac1b49031137a239c74085d1227d450636487eca27f1ca458d513d841a359289dc47f14ad44be0ca85ea970f2e1c7c8506da25e1fca5c3c31105d60da45c38ac716fa0f54836513392022442836cb530c622d143168af9069616ec74088e721812e1e318862d06222e1c2d9906d15922d1c5928df522571c7c5b9506d8b66167c318862d05d60da45c18abd1f7e2aec7d18e811bea23945598ac317920f845db86fb06792e0e31683590e3e0f545c18fbd163237d45a74b8385d60da43058e8117aa179c2f285710ae6239409084e502be23fc1b78b830722016c5e2881ea02718b41758369137a26ec4738bc91d023ef458c8df515de404c5a74e818c162f542b885730bce1794063815f0176050420d84e5062a023403f839109962ef440f4b878c6218d431b831105d62e1c5368aa915920d6481889bd13762bec4808bc907c22edc7b18fd9067e0cf403e80b3015e084c4d3890706ea1cdc3d04b879d0218d431b854b170e2954548912a970f17bc318862d05d60da42f385e5024241b41ac9031170e26f454688e7120216ec53e85710ae63c7427280c717060e4418b881f03ca1e2c54c506d8c5a179c09085e517aa18c41b48a771f7e2aec3f985bb137a2acc2b8857312023c7420d84e501be03541c88141103e02345de84ca9ebb0bac7ae4e818c6a18dc2a58e8120da2954895d133157941b6318862d05d641b45648b4706b240c42dd89bb15f62f241f0912aa0db3a04316860b0bce1794090906c9d03026c04b8e8114e941b65ea8631170e29dc7df8abb0fe616ec4de8ab30ae615c44808f1d01be13941c8806b20cf1e1c40f4b8785d60d6481889bb17922e1c01b803920bb0d045204b8786b240c431a86370a964172188c31116c22d7c7c88abf06b22cb454a8a59170e347c81889bd11ce24041ea882919b20e4c811c2eb062a0dbc1b680c9030241b25c3cb870b622c6c55f8a9514b242844f5902316b10c468338310a25f27144ba8fe6862329545488abd16562d4c1ea8310a0cf419c8978f90a2731dd440f4f5d873a3d72897c5ef05d618b48978ac71572179c0908a3913ee29d433786350c6e0f5441491371206338481d513786ea0dbc14282b920c62eaa89ac4e117b144ce1ac905d206144c64e38875080d44be338862d0bde0bac2f3812107aa0e4c1b788ff121e0d5420150a387260dba833cf9105d618dc31a863120ce29d451c8ac715722acc2d78fbf0fe60f845db909d13762f247ec50678c62428c59b90671669428e851809b012e2a942d78e80a14718c431a8637225e2be41f0834b176e0e4c851512f85d616bc81889bb17920f541889127806e00e41a28a4086230d642d79031137a239c188511b86da3d2612987509d031a0467790309a3f0d643f98c151f8d2f9e1ac8f4881f72f9c07d8ae522362b4c56c91271d0227844ef8dfd196a24048898acd05e20f8489485d31a3d44a61d08809050e0db268fc3e10bf217dc53c89fb10fa229c40082f1068e0cfc8068d1e9d032f9c07d8ae522362b4c8938ad91f2218c47408ad4a00f0bc4803512797ce03ec572911b15a644a44ef8cb5224e17bc5708ab10e4a1ca48975127a24e2b82894cbe701f644a4572512d86da0dc417c8126a2532b8488d8ad315b244a465a912d1f2144be56d8ad10ba243b2896c63115aa16ec5668fbf05e20f84860512995c2446c5698ad922523e4431686310cde2b542dd8acd1f7e0bc41f087f313762f24895c33f01ce165a894cae122362b4c893cab1100e1d64392871f0e522b6c56e90fb15a1446e88d8ab1224b0d3c56651238e522b4288ec4e30a7d446e56c911b15c20f5488e89cd196a31ec6808ad52243171c56682f12181447688e8ad8a23f29ec0098017002a267288ec5f31981446e56c91198be6445e8499115937a444e65a8cc0a22316a45a4510f8be62caa87dc6b91a11409686886ea9ffb05a408f4d459a0620aa5f3cbe7159635141a58afc9a8b35145f38acb155a28bc5b182eb01f60e7c88790751ffa23944778bc911fe27641b7836d1b5e202414385f710d222b4806833f15f940360be80af024d3ff659c8ffd16fe41d4175839f062a40344e989cd1bfa23fc1b780a9019e225c57e88a7067e05f4093500d873e0bac18a80c71b5e17bc8814ffd96721c945b68ffd11de27644e38daf0fe617bc87d4ffd96720e7c3928b6d05d60c54063900d1b5e274c6708ffd0fe540361cf82eb062a409459c9075155a28bc2f785f7201a2204481889b1cde0dba887cbe7216944363908b74a21714a422d8494a213061c3178baaa20f1c6c5ba51038ba615ca639cb3905d60e7c3928b6d18e6274c4748ce1062a1fcc0638ffd8b3e16cc7fe857498e71c945b68b391b5e17bc63988ef138e1fcc87dc59f0b6643b45934c73873e2ce43928b6d05d60c540638577089241fa5f3cd4501f62f9c55f83d506aa31b654a8a1714b20bac1cf8c7313a6273447488ff18f60c541b78829105633640a480a91b8a06046364c7385d60e7c6d7880909c231cc658814d02ae0dbc18a90ab91d2240a658c5ff10d225825f3cd4505d6) (ReplayFast.packedGroup 6 0x44868919120a24b00b40188a0d0c2a15e2891c09f014618a43505121813e028c34f5101807600dc2c450e58d5a241a86dc0571291422e175839d21152f9e4f58b4c9767172430090ec846f16f45d940fb846e2b945588ad917ce03ec1ea90db0c5a18c456a9101198232d487251018bde17cc56990f38b723bc462480fd0ff943968929120a1b70f541cc8ad9156220ac4ef8cb5198220242f785f30eb22b4c86d8ad10ba615c42b980d501be29ec4fe87270e422b6c56e86b90dd6110c225899d03ee01aa86dc9df196a33042f98ad30bde0e644f08dfd07aa434c56d8df315be43943d190daa1cb1c6c56e50db99a61b043868347041a436a86ac5f9216f0e8c405509b92e63c6481c887ca12f109c78540fb97ce200c42c80faa0af0a444044be7846e03ec571885117cd412e2f78e2697cf08dc5588ae10e522f9a81fc5af05e20cfc7ec8545014e02bc89b8db497cf08dc5708fbf046e2b445708ad915c62f9c56985af15ca1fcc4dd8bc918f60f544158d010c5a426c56a4fad84263eea7a8c5711a3f106c272844e97cf08dc5708ab121aa08dc5708fbf046e2b845728ab122462f9c3058ad697cf2b8456c844917ce40944f08a3f1b612f9e224902515aa155e1ea8d00846f000c11b8acb06aa155a477ce650cf9155e5658be716fe0e7c2ab8b6d146a23bc4ec8daf10123d443ac8b630be62ce42f78a310ba6347c2b880d50e362dd43d186c10fda2e9c3a881d1146d155e5658be716fe0e7c2ab88ef13b236bc40485ef16c617cc59c8759155e28c42e98d1f0ae2035406f8443089626b40358e058d7e07dc375455795960e7c5b18c4d1c0a2ce42f985569c0b2b2c5f38b7f0ba631341cf82eb062a031c5658d1f0aaf36bc4e989d91bfa21d457e8557079e412a68fc5ef0ae531ce2e78d4a97cf2d8c1ac8b9318e508de00180fb1702214411b4557a07e2b2a11bc00316fe3e840018b8116c62b2c5bf8e051f5a271c43a89c3126626f44738c83167216bc68f89bb06b20bac5f3862d0efe0e4c6e5831503ae415c2ab877f03ae2ce45568a710a822d2437586bd0d7e26b4079859d0b2e11542e28237164d415e338823508112f9e0018b6315962dfc7d689c512ea26f448088e7190626ec59c8a2f05d60d641c98315019216bc68f8aad17ce29c46e581d9216e075c3bf88ed16f6439433d86790342415c2abc557116d415e6e581d9072616bc68f8be706b20bac82b90970a4e0dbc1e886b6a1cb17c42aa8881116e1acc4314e0580062b2c5bf835917022d8c17583930e4a2db43bf90e5137a239c6e58afd079e3812872c7f30b661c7c59390fb16e9438e22b9148a1bf068c0ab867aa1431124812508d818e15da812c5b70ae1371605380ee98db16ec2b943118c1615ca001c2eb01f60c440018a59142e2a5455f885116c20e7c1ea835518da2cb486f882b19b220a46e2902513a627344ec88e911fe21d47e3836f08060604846502587aa285c54a90df10520d541cf8a5910121d6485089eb189a2d640eb9024a1bf0d541cf82eb13c2277c4f388e9196a240443a8fc71b5e0dbc20185fb02ea437a636c35507aa31b283ac1bf21e531b62a58c6c9feb23a418a4f1b829a32c25c3c1e521c642fa001c2eb170e0e7c0018a7514723fd455c85f31b5e274c4e688e911fe31ec1ea836f06da20ac66c882903020ae45d588a91e36425a7fac003170e0e7c18882eb07aa3fd44158d010c5a2aec62480e715660d2419f8ecb179219c448784029feb152c7fa8347210d419665a88f280072e1c1cf831105d6000c1ea91010be636bc4e989cd13b237f447f8c7b10ea0dbc4158cd91052060489390650132277453e506585d6273447f836d05720dbc4e988e9228a01f44418bab11b222b48728545219a049c0ec908a97532ea46d7500f97520c52001cb87073e0c44175854b201e18dc1ea835520ea000c4e989cd11d223fc18a906506dd403e2a5900ea293151c2c25147996a43028a2c025004e0c62861cdaf1cca19e2843c5d30ff92e1e18882eb170e29d451c83d50726430c55c90870c5a18d43188abb0b8e165c55980e70692430419f88e712023b6c7e3902313ce20a2843ca3914ea3c6c8435143823604740b281aca10f0bac1c983d51056277c480836d13ce21d44f088e917a241f41419086a1870c445c38ac906d2430c3168631157a2aec30585b91892179c2b98191017e037c0a050c3970e0f54415854b1fea3c6e1a48ab2970f0c4417580fb170e21445368aa9166e0f541c98355228618dc31a8631168e430c2e38fc715f63c6c5db90c11202408a8a1c35507aa0e4c41589e113ce23a46fe887517a210041168fbb15f544fe2a08584a25f0d1c79f50538b862eca5c3c3110a960f548978b87155229b42a582eb1056340466c862d0c6e2d1c2dc8c4901ce2bec1a5833f2182430c5e48901121e414a897c31110a203ea869c5cf21d9420628b84caa06f44bc2f2431181f60c444018858a0271db43744b938be62e0e747909286230c444f088e917062d8455f8b5f0e4a1c7c5ac8b9316b52e0e1888b8320262b1c1aa9036a0bf27243aa503786222e0c8099081158d40c6806836ea0272784670901315922cdc2d79030a02727846708fad21a62ae27d6d0310b5e417c5c24e5f8d72397a740cb770d4e2da25c9c6b90efe40da5c1c54b0622)) (q (ReplayFast.packedGroup 6 0xcf28ffd1fb028e0d1c008800f001a47244d787eb006200b4770859f1b2615d450e8a0d0e2e1c8c2d28a21134a33dc00f51fb828e0d1c008800f001a47244d787eb006200b48fd8ee10b3e47f46c98575143a283439185af134a14f450c51fba3f628c43c789bb18f6354450051fb8022003400787ab12f247244d787eb23f547f6008800f001a47244d78031005a00ac2cf8575095a28348f3c5b114111b4e65a86d3100d47963d18cf68da7320c48386d30abd3b86008800f001a47243f989ae848f18044ae41478022003c0068147133a091c4db8011001e00348e489af006200b42bb85ef1dfa167c1ab87f3137a32d46d791e6944b47944d942478a960044007800d239226bc0a3899d006200ac1ab824707220ea41c989b312be206c3b7877f1402289450e8ee1146247f43f9859f0b62169438b89a5003e12a423c8a20a3fb0f6c008800f001a47244d786a705ce1fac4de89bb120e31ec3918541105237644d2801f0f1e33dc51051f98336478a770c81b0ede2074030800f1e0a09ec770809107da20fc8f1c19507153b8602f806318321a2c32c86228d17193c60c4591805a00ac0d481970229091e007800d0022051c4ce8ee11462478c8e489af06ae017c016802b048e1a2c00f85c10b2204548ddd1bd237606b22c8c59101ea478441d468b848e0044007800d239226bc173805f005a00ac3f989bb138e2f2469988750d16045407391650c5a20fc1e6833f14011a2e0cf8403079a1a2c41f4247801a017c016802b023e046c0c581ad01f20b9c7b483cd048e28028f1c011001e00348e489af13ea00c4016802b0b3e16c42d285af134a007c50c853d023e3da432584a5035230cc41d4ee18022003c00691c9135e0d5c4da8011001e00348e489af05ce00b401583db048e167c3f989bb138e2f2443a833f080628ee073819f0229091e016802b1dc1051e008800f001a47244d782e7005a00ac17e8a3b140a28041c891e323f228c41238351028e167c770c11f0236067c0738ee0828f0044007800d239226bc1a882e713e627b43f989bd1376271c4808c7b179221d478e836d1052336419f840303020ae40a38bab115240328f2c031005a0044007800d23ca15da123c011001e00348e489af14022814015802f06a2366c4f089e71bfa21d47dd8401041a0b5c123823112d547e602f802d005647e48fe864b237a04542c891eea3fb0044007800d239226bc3f5883b0f5625e48fdcd930e2e28728fcc011001e003403191f9107e20ec3d987b10f4a024426581930bda25728fcc05f005a00ac0068a5b02360454345c68b237947863d991e0a3ef271c3f951e394020bf45028011001e00341e683e1146220f441f87b30f62478c04851f5a0a222fc0f451f38e1647c638887af044d470e8e1883aa3df017c016802b023e046c07a81aca3db1aa4355885ca3ab0d943fd51c98fd6364c50e91d5006200ac008800f001a47242e184a90ffa11e44bc8011001e00341b2871b12d547268ea8011001e00342e391c90ff947568ea85d90fee215c8ea51eb8bb21ff28edc11f0236062c0d651d5a3b60034007801123aa37dc4d951e98ede1d3a8edc00d001e00448ea89b310a2476a8f3c9b323cb182c4ae51e38cb625728f0c7b1012147568ea805f00c6200c31591df8ba63bf28eec433085a2f3a8edc7f7239b041c08991cca38b33048e251d98fd6364a8ebc8b71399475602f8011001e00344ae91d3239a296c07c81910bcd474e0d68189237a179a8e8c6310b4215044f680211a8227844f28fe31dca34e445c89750b0a19e427e8fd2a39f14642f551cd805a00ac008800f001a472e08b81150bb647261b28d8d12d5471e0c983eea38b27f417e895ea3870044007800d238319544ae51bb831a20fa625c8450ff600b4015800d189646ec2e38a5b237f04548dec18f035946ee5e3883f05a60fbc0cb818d022946e63188d9aa36f1d9c1d5880ea36b16d42b951b38ef21ddc03551b186c646be070832aa35b0e4419751ab88c611945d651a9877e0f040354d5390362064375816f1aa5469e1dd83bd1e2601ac2798818a34b04dc2f551a3883212228d0c53d0d41467e5ba871b159546760b1838c97db0cfc5f688f2a3370e2414c838e856b0ad40db82609ed7335c1c682cb1ed53b761ed82e91dba2ed28ccc7e50625465e2688434a32b2a5c00a80131361464e35582ed11712f360ef8bcc9ddb1b047765191875e1d9c404518f8d560bb4483518980762f648c4518d862a321c2b0518b8d861b144d551898a0e061c5d55187867e0aec1a051858a8e115c2c44cc58ae615d40b78cc4a307011c2544f978fd63e5a8c0c445204945fe00a8017007d45f621386f0a2f71e8c386517993a636ba8bbc02d006215e28bac5990a3a34628b9c71f163d45c62ec8c52a2df112c3744a158c0a2a4c50a516d8efe206250aca151e2145ae42a8818a2d318543008b54a2cf458c1b651658b4a420a8b1c1b30506098a8b0c1b503d5457e2d2915d8a82161c70a87f2970f2e1c5d5515b83020ae45d55157920627848ab51598cda32c28abc36d0e6220a28aac8a72019454e47189d8991b323445d515181de0cfa8a7c541157145362ec9136a17f42fc5d5514b8c0215ca85fd0bf116d451620f8517090544de42987f6a24f17543fb5123818e158a65ec7891979) (ReplayFast.packedGroup 6 0x3ac19f50e993e627b401081e183c243a27acc3a71eb148969128a08a47f27b40108339036248fa924c2d7041a00ac0178231238533763f98cdd0805491e31c845b0b0948260cf81168d2b0c242bd924106ce0044007800d135e08ac1238a0d0b4a1504500857b05d20d244f989ed005a00ac010800d0fe626f44dd89c711ce2f2469988750d2a482408b80e701f249148c383410b0e16240b983910a0e0c54189888d019206c446491ab043948265008011001e00340cf8dcf2412257a6e7c349079e373a904c1a9033e28041a4814700c2017c007800d248e0e4420183cd07b628c4424920902860e3c924884124970b3404887bb04f549263278091059a20f2904c8490c0a191440c85e50d2e210428a9208a48f06a40cf8a0105d20d24015802f248e0cf4203820d05ae092a923ca01028e017c00683cd07b60e2451881431092387234aca010692091c50685a50fe6271c43a89bb17920c24030805f005a00ac008800f001a26cc1e583a9248a1a5408b5245940215ec1748349028e0044007800d01ce03e40c8833f032e0f3c921c38912bd1a565008349028e018402f8011001e00340cf81a908060f341e783db12be28c41c4838702861914421883f059a1a5413d8f890121091e008800f001a17341239176a48300b4015800d0236047c0c5c18b01f148fe8c2885ea47b10b44315205a40a20aa91dc3cb071148e665b8b9aa46f145404850f58c5e43d291ac5b91df948ce1d29188a4630044007800d07220ea44d98853103948be2df9136a45b403c404522b8f2e2222905c96b0e4a2874018802f0e3e482a1f4c3e9067e061441552298fe638542c44a5394a62862913c031005614f42de84aca44b00c4008800f001a00bc3918a1d1b12488e38e8978a4432574906c031005a4832485c8691215487e2d287f2a43b115c5d6503f87c227cc4f680210b5e1fcc4de89bb120231ec5e48d0123f620a466c903ea24b0034008800f136e1734892521b8efe1bc290cc34d1725485e20784b2a42b32dc84952139b6e25e2865c633219548460758586a417362451052098022018c3a184caa40f04f44ae51ff916e26ea83ec3d320f947ee1f28f5ea3cf169471151d9880e054420044d989ae136464551d3a3a2100c0a9814f1c4547460ac81551c4547262e28596a387092c4fc515b8c8a20fa6c9c7c101211a461cf89ce863b1704674895c828f0044007800d239226bc173805f005a00ac0a3831d14621a444d988551432470c8ff87f3137a26ec6418bc922b628346c991d9143a28041ed833f01ce479c8fd91d10a8a03a4053801f0ac610c44d2895d0b8a474c08b51fb863a28c40a3800d001e004434889b314020f6c8ff91c9135e215450c91c30fe626ec5e482e7067a08343f5802b005e083c10b89f91442092c3e6870ca3cf476450e915b141a0044007800d239226bc0a386911366215450c91c323fe1fcc4dd82e70a861aa445b51d1863a28c40a3800d001e004434889b314020f6c8e489af10aa28648e191ff0fe626ec5e48c7b05ce27cc4f6802110be3d844148cd91ec62eaa6c9c31d1462051c006800f00221a444d98d9312be28041ed88551432470c8ad8a0d239226bc8ff87f3137a320c2f782fd133a42544e2897513762f2463d82e713e627b46828f6123a23f644144d93828e003400780110d2226cc8ff91c9135e215450c91c30fe626ec5e4831d146231ec754878f1b25456e008800f001a2894348c147006200b4008800f001a47ec50c915b136e3bf43488576a2b7481c8f389c710ea26ec5e48c7b137a24044738cb523fe0c745188011001e003417389f313da00848ad895f05fa267450083a91b5e2ed41ed833f067a0c4c20181530bf620a466c8177057a0a445ed515b93e627b401083d507323aa4660912919b20dbc1b6840302a617ec5ec915aa40f479c4dd8c7b063a28c4008800f001a47f669f89b4a3cf47ec50c91ff0022003c00691c9135e00c401687f30b3e15d48fe8a0d0a7a479a8ffc011001e00348e489af06a226d28fdc803063a051c8e4866d10b147161f38f631051470e008800f001a47244d78ee1806200b42cf85af23850c7677089bd196a0c72770c011001e00348e489af028e28041a8884f143200c40168ee12126167c8e1c575136d0c760a3884f143200340078011108e26cc529831c97ab09d43a84a538022003c00685ef0be62f544db431d828e00340078011108e26cc6d791c4828f47fc8fd9207146220ec008800f001a48249038a31001a003c00889bb063a26cc52991d9028e47ec41e883b03360d1c8e489af0fd6290c8e1865901223c141658a050732273c7d387590ea1470e006800f00222572529d1fb23850c760a391fb240e28c441e883b0336017c031920b0c96195432e80911e0a294c18e881d0c46483e2dd8efca417051c8fd9207146220f45008347079a0b9c5e4833d041a0cfc699883b0c5a0044007800d239226bc3f589f313da008450880e901d6482c521920f0b0a115438a89790432085c8d5520f806200b4008800f001a15044ae89b7241b182c2bb520ba3f6481c518883b0022003c00692098c8a2572903d1fb028e0d1c8ff89bb1792364a902ccd910cd480e0cf80e7005a00ac2cf81169b270044007800d239226bc17387eb1b26287438b8a210e1a0834500920187b6))) (q (q (ReplayFast.packedGroup 6 0x91c5088349005a00ac3f98cdd1376067c5e49245022d06ee0808a19048e28442d0830900c2017c1b483c30726280417483490022003c006846b187e28a42ed8a09037623cc6418cb511ce3d645e88315019227d44d98c4b108a0d9440e896b0bde322c217842921d106ee1238a11020228642358c3f1452176c5048a01079e0da4174834900be00c4008800f001a00bc7dd833f01d206ec4d98c4b06ca25ac1098d8a837716842a0839313e627b401085f31b5e274c4e689d91dca23a445c88ff10ea474c6458bd103760db4217842905062f3a235ca0106920e4c4de88e717a20f3c4dd8bc91f7608344e38875005600bc20082d7045a470a123c101143228041a48011001e00349078a0d178e167c2e389af0fe6271c43a8247140a0f3c1c9903f1b9e4864518819f1dc226ca123c011001e0034123920714020d241748101048e03d49078a0d0022003c0068bc70b8e26bc2cf8a190fe626f44738f59138e21d44e2897513762f244e189331906171450481730af60c24016802b23de0f340cd818d067e0cf408a8367045625742f385ef213a480c1d2846aa3df091c1848a01028e018402f838907220f2c8f783db1462197c61151ef94020d241748011001e00345e385c7135e167c3f989c710ea26ec5e49125067e067c90151c1828e0184007838f0f4a09ea892ca010692051c008800f001a100c6e7839124852f1e080824701ea017c015802d022e46f42cb4a538b7615d2123c011001e0034123920f136d27d62f98dae848f28041238a3107b6040450c82e9069227cc4f68011001e008400689f50b3e171c52989af0fe626ec4e38c7b179221d47b0882b105233643388f6308062eac50ec3a520c527d6006800f002227d44d98a01048e28c41ed81011432017c0d682e9069200b4015811701ce0cfc6fe8edb13c2271c41588290c5a287484989ae943b04048f78a3114020d240a38011001e00341b287ed0b2a25ac5e389ab1a561b0450e871b12f12f1e3c88a2110a248da529c57b05d227cc4f68011001e00342cf85c7135e1fcc84e89bb18f62f247b0882919b23f624faca01048e28c41ed810100be06b41d48a5310163b2c91389d8848f0044007800d2382091a497c389092b21141e54247a24a040402f81ad13ea48d41c88247092a28a42e38845178e20fc6198594892b0e9c1d2920f141a040450c8a0105d20d24184802d005600bc3f785af092a1fcc16b89bb17920cfc19e80e7041a045443dc24b06cd12563f7857b0202286450082e906920c244f9802d005600842d787f3137a270c4dd89c5138e320c4738933179225d443a833f067a101c07381a1022e04542e28367141208ac23580050a8a032484e8563062e17c42188881118207aa235c9f313da008407788a1114a418c5ec887b125e14ac827842f0856008c42f8495042e141c2355235a24a040402f81ad1dc20f346114ee1820228041748349005a00ac008800f001a3b8419f80e7022e167c2e389af0fe6271c913c87524053b8650c8011001e003476d89c7184a26bc77087f2a40728041a4840308020ba4016802b0022003c00680e72406045c2e389af0fe626ec5e4924906794496080805f035a2864500830900c20044007800d13660f2c12391250b3e171c2dd89af141a2e6c747c5f31d1d44960808a1914020ba41a4802d00560044007800d23de045c0739125135e0cfc76d89c721263bf677e89b6a24b0ea40808a1914020044007800d246a0d94506896b0be636bc701c2e90692274c4ec88e91bfa21d41898e030675364e3df8d92848f28040a380610022003c00683cd079e257c1c3924b108504060068011001e091c00f81011462192c2e089f512ba33a42ca80f5109e20ec6198f68820300340078011020226cc1d48247003e170450082e9069227cc4f6802d00560f6c18e833f01ce045c0cf84031226243c4748c7b062a20a466c83e9014e3f6218ec3a913e627b401088f31bfa32d4473891313c22ed46d78313244a100c415882919b20a442708153056605ec5ed410190aa28040808a3107b644940068011001e091c00f85c105d20d2418e80e7067e3b6c4e387f7135e478491389a4a46f11e450491e10fee28a28f0c5b10fe50c760068011001e091c18e801e994f232410e469584ea1d5a2c8c2d307e904060068011001e091c00f85c10c96212441d883f05a6164434a810101ea48dc34f46958b8227d4016802b022e166c0d48c328b2316448f042478d2a17641238ca7146148c613a83eb071d45362ec8ca6970f0ea40178913122223a445c8cb506261a8c5da81e50eb21bac50e4247a4620044007800d0d2a15ec2ec924106ca25ac1238a0d0a82280417483490612018402f83db229a26cc1e592511052336478b8b8724a60cf25c3c9f313da2eac49b83a9004223cc65a88e7120e2ed440583130e5e2e1c14885fb0ed1494e008800f001a15ec920836512d628041098a21041a0f6c92888290f1e0ea42a082e9069200b40159245022e067c201891311721a8c386525187520f6c174834913c2279c927c8e91bfa21d4189833d045a48928a6d14d0d2948c6008800f001a1a542bd85d924820d944b58a0105d20d241eb82d904220cf46fe8913244a26cc4ae860524621002912c3a908011a56008800f001a26bc34a85d724494936174834907b2) (ReplayFast.packedGroup 6 0x45416282cf006301140188a08808b0c24015802f0bb621ea018ca01004628c41ed82470202122c01889f906ca11ac2ee403189163632011c24702020c24016802b0022003c00681bb12be008c0188063008a0fb407c91ca80c7477c0114045808a0c24080800d0022003c0dd895f004600c4016802b016e045c0318114816f0114045800d0022003c0dd895f048e296c0c891c11085018e0a3806100be1fd441e883f00c6065491d4045808a23e445e830902020034008800f0376257c0118031048e2844016802b01f2045c08a859f0ba6176c3fa8a0d141220f441f85411b2618b49094045861204040068011001e06ec4af8023006200b401580452395018e0a3806100be003c031808b0cb60654311838f10321d1413d4045804600341238a110612018402f80f914b6065c9228495107d00c60a3806100be06b40c68189125e46ea011c00d0022003c0dd895f1402091c508810114320d24184814700c2017c016802b135e16a43f989bb138e2f2443a8023124a0f3401889b7008a312c08b404580460034008800f006226dc8bb8101143226bc5008247142216a41a487f313762f244e38875124a0f34184806100be296c92283cb102a20fa018c00d0022003c0dd8101143226bc5008247142216a41a487f313762f244e38875004624940188d33137a239c64182e913e627b401085411eb204a41a090830b12011488480b710f20324645923f085e48cc1894129848e28442a0800d0022003c0dd895f020228644d78a010b520d243f989bb1792271c43a8023124a0f34018924d138a25d469989bd11ce0ba40a389f313da017c016802b0042039c0748339022e04a40cf81ad03123c3c33d838917560e441fc9062924b280408082e90692017c016802b067e039c5c38116806328041748349005a00ac1eb8f57230e101c0739208804728041238a1102022864008800f001a26bc2d483490fe627144ba89bb1a662f24174830900462834018822b06ce249449983d704220cf2499ca0106920ba41238a11020228642d487f3137a239c0488f5913762f2492689c512ea320c0068011001e06ec4af89f313da00845d586b720c62f64002820f09b20cf41a081290cf124962a085a9005a00ac3178f0f14764592048c3a5202100c61238101004617745068a0114222864008800f001a26bc2d483490fe6271c43a89c512ea26ec6998bc905d227e404883d71eae0cf42008219006102464fc8a0106920ba41238a1102022864008800f001a26bc2d487f3137a239c0118a0d1eb217744dd8bc9249a271c43a89c512ea34cc048833f067a03a414489250362085c189803194420ea44d980310c5a3afa018c5410b0a115401849258a8216a43f989bb1a6627cc4f680210d6e18bc2c291ab08c2379c10e4289874a0c4c14484008123091c08080230bba122c500834905d2284450c8011001e00344d785a90fe628342a089bb179249344e289751a6606ec4af89f313da008402280e9067204a42c28455006225e48d58a190022003c00689af0b521fcc4de85410d62241a018ca19006200ac008800f001a129c29286790be626cc4ae8ebf0cb619646c980910823088c3894129879a16a43f989c710ea270c4c589bd11ce320c0a389f313da0184008800f001a18b42c1910912ba21e464581291442210c6c987c10f6a04f413d838e825327b401081290d62104442f41298e061e3c421404594020d2417482471422040450c85a90fe626f44738f590a8226ec5e4924d138e21d46998c8313e627b4010834121061624884862f11522234094892d008a21e4645840d182210e243cc9f3004219c483183a507f3378418940b78b5227cc0108315143a388a022c0c9016d008e50082471422040450c8011001e00344d785a906921fcc4dd8bc9249a34cc17489f313da1744504846b07ae2fd401180050a9203a41a085870b1218bc22f8ca71119008e2a585a90fe6271c43a89c512ea26ec69989c3126626f447389f313da281443c91091756008c294845b21ea442c33c858507f21c8c26e8547113a24940224a058a9627cc4f6889907f243d478f8a0487f3068c1fc8d8b819e0c52502c8990a960044007800d1b16033c50283149b1701441d382dd08112fd6500800d0022003c23583d7048e28440808a19135e16a41a487f313762f2492689c512ea34cc18489f313da00b4015822b06ce2fd48848bab08b643d451d858a97eb0c241158367001a004400781bb12be11ac1e68101028e018402f802d00562fd40738115189706b40c4838924420f2a5fac00d0022003c23583cd1402091c5088101143226bc2d483490fe626ec6998bc905d227b40108341230a084c1078a2110be15242c3862d178f1eac421446b8022003c006846b135d2e1e0cf81ad031a28960c4912488d70044007800d08d628161d48a2488d7091c5088a0105d20d240808a190b521fcc4dd8bc9067a271c43a8a04837728041a48011001e00341e78393037626dc235859f0ba626bc3f989bb138e2f2443a8fbb140b4924200446b801a00440078efd037728041e782471422040450c82e9069200b40158011001e00342a085a1037649042358a2906ca25ac50289b30be63b2c5c380e72412373a502c2470376040450c8a110b4211ac5fa8a2888d70c24030805f06d20f0c1c98a01079e)) (q (ReplayFast.packedGroup 6 0x1fcc4de88e71906020403f80830dd21bac21381d71c62447c71f8a8b1ace031c2b78e289c7f027c04e85411c7e158a718ca87198e38c26b3c31115251c3e3878a8b246615ec04f809d00fe359c91d921e9acf150454f808100fe020c4de89bb190632d469985870736490477c8a970bde253c302855f0d722aac4dfc4271ace201a387c0a301421c3c2f78a930c02182c54b8aab0c62490c4de89bf196a1e3c73b88068e1f25545439233153e490491a85870b161f9c22a9243137626fc5e4878f0af61c8c54d86b90e1e29fc106923f0681490e2bd923f0fe548d645e89c51c8d25569199235129e49042bd923f12a94906051809f0c5a18c434c8a96a47f027c04e807f24770d1c91bc11d023e02e407c52358146027c04e8c6f095612b45458455084e150471c8957117a320c4e285630fe6031c1a3811e9c731504051809f013a16142c4862d0c62039c54b86990bde157c64189bd1c721fca919c57b0de6028c04e80830e3a484c54352278a5a19fa910c0e10ae54876110824aa42712ac8d184aca41f0ee4899c2fd070d27761e782f113ba44cc1b6520d84ee1d52901c32d065205ac901520b85fa0ca4904c3b5076e01aa903c2ff0d7e0cb419486eb0dda05ac2799203854e01aa284c631104e16142848438a3df1afc37751df8b7215c28e7c4f502de01aa8e6c2fd235d472e23c8c5b19ee1c4c52b80f30d8a01028e1c2c30fb536a68dd861b1b522f148e0c3bb103546ee40e8819077a2f128d9c53d0b921a5a8d4c2230e19054681c86790cf614a40a88bdaa34f29fc00a8013002e26d28c2c6bd0d7e26d28bfc6a70ebe096439f837111c626628bbd177101645e6338866f19b945de4e989d919c221d43f98673080545264148cd9016e0acc5d5512596223b6457d510b86021b0417f8a3705fa3e5c20f870aa1eb00b41798862a1d3015c4d18768a1b31b548cc5069a39e179a81fc5a101963ecc68d8e22a0230ba41a4833c9f67068c2fa867a9f5b2d047d68b029f3b028404e824a9f3710348a44f9587221022006c00d234d3dbe00691a89edb00348bf4cbd801a32f2790c00d23653c7e0068f6c9aa700346a94cc5801a33121f9c00d07e53c4e00690d89e2300348344f0f801a3e7277ec00d1e41021e006808694cf00345334ee1801a3e6a516c00d145902160068084807f003401f4089801a0222020c00d00813b2e0068f94808700340214a37801a28da6f3c00d1f6537860068f129a2700346894da9801a3c426cfc00d1edd364e0068da89b1b00346cf4bc5801a2f125f2c00d17c9310e0068c4280d700340354bdf801a2f7a5dec00d17792f8e0068be29aaf05bc0b1838a989713cc2274bf5888a2f362e885709753174408b4b8789ca132251dc61522d528c614b827894530cac19783610409289631886789443212440c4a1d8752203a50cc433085a2f32508c00d0082010c38b8979141b1b043d1870e941316242838586940b067c34e41db83c6076c5e74a0185d226d24fec1df05da0c5a4fccba9189927ce36087b917a927b63da883c93031f1c34e493390a6449a497c6570b2d2496242859c90f70f3441f48798c72343a27fc7911051125629282d70fb511ae29284a687f30b5c20043398f1e1d4218ec6d917690aee7729178855f26042c2424787be2f6a0ddc5f3191505ee42587f8828f15042c441298bca14843a741018f76196442140b782f205ec41540619012017e65a8910805f0aec0174031837206c4189402f855e1002016c2f50a8a241a015c68109fe14b2010c0a7179d00461dc832e801f10b42af400d8022003c006802b135e00844fe8147005a0044007800d005e0cb41af920a805700844fe8147005a00bc1b1832c804710cc7f480cc804328040118a3107b60084015803113ce21d449240319402091c5088023146204046a08a188057008401882471422040450c8023146218c450083db05d20d2402f802d00560044007800d11f237f418e88bd122626cc4ae920d141a168484180e7016e045a010c2471422040450c8023146218c450083db05d20d244f989ed005a00ac010859f00c204a461f8a290ba6176c5068a090a8206ec47988f91bfa320c47388bd12ea244c4f091d32106491c8278289105e039c0758bd9022a2eac0cf8d5683772804174810100c2008c518803107b60d2402f802d00560cfc0738115033e06b40c481bb13ce21d489241bb8202017c030802d00562804174824714220d240118a3107b60cfc0738115035a06240cf80e9067a493450c8129187e28a42e98a0d0a82176c504859f006218c40a389f313da00440078021001a356c417895f1ec60e248928391122623a469c8313248e16140d8921c825300c4500802314620f6c08082e90692017c016802b1376271c5e48875067e039c08a80b7833e28940d640618b3e091c50881011432008c5188a0106920044007800d239a02da022c9e11a8100c6500802314620f6c1748349005a00ac008800f001a01140458197031a045c08a859f00620834113833d06ca3b6c8fb89ae806301140c6802b005a065c08b859f022a022c0808247142228040118a3114320d240308011001e003401882e506ca02de4d787f31376018e63d8d40806301140c6802b005a065c08b80310229011608082470046017c016802b001a06b407c83f5022e) (q (ReplayFast.packedGroup 6 0x1b8c77c4c2f855e179c3f682fd1d89260e17e87ec92b30e64404494f87561002383c8550e0d23ee26385e48e0f4484383894f154e175c543877f11f5253e2ec912090df31ec4c147079b9a2062382c5cd15151b8e051809f0d3219043878a8e855f253c4378a9b0dc62a9c02e92431c5a01740418e1f153e1b0436184cb0e0e2aac43789590e0a36ec15747059c3e2a7c4378a9b00ba253c92186e3154e1c1c55580a3014202743918a87094e1c1442a87de855f167c4378e1f153e38a46178a9b0dc62a9c15790b31b7d0abe3718aa710de38a42cf87f3137634cc02e894f24862a2c051809d151e17742a082ae985f387c54f8c2f129e2a2c3718aa701ce03cc8ae8a8e9c531b8c7228aa69c3f21bc7194def884212126f6c421091136b614684009527212440e494f9b5a0174437894f1e8e1b8c5538a9b014602745498a8f095611e47104a939b5a1b8c553870715561c3c5494dad80ba21bc4a785d11e8d2a4e71b8aae929f1c1c555886f12b215dc54d8571066a1b8c55386c11c4121be35c86bb0e0e2aac3718aa70146028404080831c6e1dfc77447078dc62a9c051809d01061c1c2f788f50af621bc4a78a9f1bda2a2c6f786bd09122a4c4e98ee51916109c38e8dac952737bc35f86bd128e1c1c3148a9300ba020c35d8e851bd62a0a6f7c707129e38cc54f494f8de61ae44a74ded8dc62a9c54f8e890e0e23d42bd8083153e37b454d86bd0912028c04e8449094d37b63718717154d364609f838c90df2a4c47a85a90b4a37b2383c86f0dc62a9c401805d0e0e2a2c2b88d9115363d1c38b8a9f1c5239326c8c6e3154e1ae47578a9e8e0f1c1c040807f010601746c8886f0a961b8c553805d1536490c716486f8e0e020403f808300ba21bc6c8c6bb0d7a132c91f4be991360332437c80315361b8c55380a30142027402e87230e2e2a1c54f86c11bde38a46c887db0e0a129c92185c910b11c1e3718aa7100601fc041805d0e0e21bc70f8a9b1c6a38a43918dc3150e1a2433485b724862fa271ac6e3154e1c1c71a8e1f8dc62a9c05180a10102020c35c86bb153e1f0c38e8a871c761f6a437c6e3154e387c543871d0e4621ba70fce1f0e0e028c05080810106394c54d86b91c763ba2729ce1f1006016c02e86cd0f1a39363718aa70146028404e87170fb612ac3828a9e9c3f1b8c55386c10d7638d2383c707100638a454f8e1f150e38ec719c6e31c6538ee051809d0d7a1b8425384ad0b1e3e4a714c05b00ba1b0435c878c9c3f1b8c38e8aa69bdf1b047294de3a1b614b264ac9430a591c1e05180a10fb620cc3f046e3814602740418def0e0e2a6c35c86bb0d7a1b8c54385c30912129c3708c948dc737bc37185c7151d1b8e3838a9b0d721aec64a86e3153e37bc05180a1013a378c3ef87f504a238a26f1c70715361ae454f845f0d7632543718759190a2aac351808100fe020c3c787c51a92447c5da89d313121c0c390820d1cd9325605180a10102020c3ed87e110961f0a383c6cd1bde017464a85cf150e3d1c38c8707153d32563668def0146027402e92430e0e2a7c38c8a870b863932383c6cd1bde028404e86c10d8a325438387051c3e29dc71d87f5049d325605180a100b6017464a8de29c9b393421084a69cdb3e7453b4def90ee37bc54585710fee028c05080810106212c7368a9b0d721aec3708ee89cdb21dc6f78a8b0ae639b406a8c2e9cdb017443b8def151615c420e86cd0fee212c428857301460284040805b010603544a386c91d8d37be3fb88770146027402e854b1e622a6c92188511096215c2568aab155e2a5c54385f3248237bc38c8a9e9bdf2aac54d80a30142016c02e86c115461e346f78e6d0fb5490e20e8450a483020403f808300ba18b49208a8f0b2a165c6dd84211df2132c2f386c9017e251a91fc5e51df13cc635d8aa30d722a7c35e87f70146028404e808101062144425885715562abc3e187db152e1e443ac86e10be612b44038485139a31ec70488271e622a3a91dc13f0bd548d6114824a9e8f10742274e3f883a312a71dc05b1c4a08247ce4e298e4229da6e3c70f1b8e2aba6b3c70f155e371c3f7857b1c52359c1b3809f013a01fc71c8e3f1c76038418080f9022d38e63878e39155d38ee71f8e3b244138fe555857b1c520d1c54b85a90fe626ec699805900ba2a2c31585a90af638a41a3809f013a020403f80830a8217cc6da80c7022e039c07c8587017e18b42f38ef89c771bcc71e894e9acf15ec6b38e289c73213c8904e29813e027403f92369acf1c3c557808100fe020c1a3835f223e028c05087ab1b8e1f6c3ef8aab0eb2213c1d48a970b52273a387c57b0146027c03f8083104648cc54f870f0b4a16a42d58a8b152e2a1c8908c6f1536253c34c87f11cf219ac53b885515563ad44aa8a5b0172452a4aac09f013a020403f8083023a045c1af80c7223e29fc17483a924591c3e4aa8a8724662a7c38786b911f51c3e4aa8a8711f625549198a9f0e1e039c71d87f3137631ec6998d672482209c3c78e2921c215ec0418e3189061c2a714ca8b0a823d1a6b3cd6715561c3c0738e3b0fe626ec63d89bd196a028c05085ef100e1d647148df9104d38a66b38aab0e1e039c71d87f3137626f465a85ef100e1d645498d330c62160c54b86011516301c71c4d678efe255438780e71c76) (ReplayFast.packedGroup 6 0x2a5c7298a8714fe3b5c4e98ec719c221dc55385b31b813b5e041808100fe2ed488f4ec7939a3b1663d8d3e97c3008c54d8be1088635b26eac1ff1ba93ad61cf880899270d346494e83855e1fb273cc5d312a9394e0118e831535315e18287ec846729dc1198aa70e522a1c2e88e78846729fc2e98a771ca62a7c62b8aaf10ee0abc75a820d0e1a1e3c41389e710ea08c4119808100fe020c3fe8363223e0f6c9124eb594ee394c54f802315363b5c62b8aaf10ee0abc04080831d8a1e3c7ff870d044e00742418d3f0b7227846fe8eb490ef21dc3718a970c5a18c48798a8e9d8b29dc7298a9f18ae2abc41389e11bfa174c75aca771ca62a7c62b8aaf010201fc04187fd06c6447c757c3db2021394e0118a9b0e3e1c845538ed7150d0cd60e6822680470cd455780231096008c19a8aaf18ae2a7c72980231d470d943fc4e378b8e03e26f2c1c50409242e48583b29acf17442b94d1181c215da407c2770ea1008e5538335155e1b343718a97055e024c4f887170e4638dc3928a9f150e2aac53b8eb51bca3bb43d28d6114fe11e4239822106a22a3c5088d111ace16a405289bd0ba2320c65a8a8b0be6203c8db8a1d1c463c2c1d680229d3b0f3c7064e8b86be17440708f7a9d13100c20482b105b939f617483409cf7274c6fe834098af212c62b4e538e3629da722ce71105139062f988069c7318c42a085f30b0a3d6c4034e2d851a0a4c2044dff85160b721cdc5a10735276e0e18204866b0cd453b8dff13b60cd453b8727150e35462ed8e0e9547278469c908293b70cd453b80a301422aac4ed8e2d0eb635445514e2d93b62aac19a8a7714fe0f6c040882300fe0fd47168a7b1c722a8c3538e411052277c65a888b10121cec1c8839904a644cc5414e41814602846fc4e39866a29dc4ed80a3014235466a887da93b72aac53f833514ee0d3c1ed86e3152e1b34519809300b627c402e87590f1a35444ed8aa71a2226f44dd89c7196a31ec43a880710123d8469f8cd902b217dc33883ab202a101a4edca7f066a29dc3ac8e2d14f6354405180a113b61f7a716c34f03ca0ba41d48e7d1769276e03f80810106276c77c4d518f461c6c54f49db8f8a276c43b82af00b2006c26385e50eae17ac7398f7293b70abc760433594fe1b3415780a301420274040805b00ba0cd43c78d51154e1f7c3ed88510eb21e3455589db14f60d841278e2d0452442c3f649db87b6276c4e98bb49c5b028404e82510386093a710c251049e070c1044d5194fe0cd43c783511a2226ec5e48d511c4136ee20f84849aa30abc386820d192e4802688c6e3152e0abc3f987170e4616a454f8a8719ee2a3a19aca7f0dc62a5c051809d066a2a9c1a88cbb13c233843f987170e46167c2d48a9f150e12ac23c8a8e9977354453f433594fe0f6c19a8828985f1dbc40c433594fe0f6c050809d0102278461789db14f60d84128824f03e208a465d8a8f1cc60cd45454c2f87b6020403f80830c5a3be461789db223d30be43b8c2e866b34e43718a97013e02742a085a113b616142c38a7b08aa039c64083611dda0cd408a4cbb94fe276c53d85c71901276e6fe80a1013a40441068365049d011669c804492ab0d943fe4705817a1fb2371cdbb12aa32ec5458705150e1724688809f01461a64716808300fe2abc371866b1c7211e44ed4e3999762a2c3828a870b9239025ebc15308051c1e5eb82dc8e0b36ec72987050e0e2a9a387c1f90dd51c1e42b8dba8e0b1c1c55587051a2232ec54580a3013e020403f80830e1e2a3c2da8e450d3218b441389e111d229fc8da80c701c2447c719c3a919bf0ba418a470f99762a2c2e6870e8e0b36ec382895590ae2a9a382c7071556337c551878f1a220abc05180a1013e1c1434c8e39151e38cc7228aaf0f222a7c3948a770fb61c2c3ac859312a9394e4278aae8e0b32ec3824cdf8f1e36ec42b8aa7014602843918cde9b7732ec54585cd2241344665d8e7b1515060e41581830b0d32ee3838aab1b76167c2e085d7151e2a1c2a08cbb137a32d47238c83085e3442723c3ad1c5317f44054d119976271c43a8dbb0b822a3c2cf85411c5a2abc3838aab1d122a9c4dd8ccd18f6391c3368a33012627c47298d1110d22f6444488b51c52069441482b31c8a101a65dcdbb0bae2a1c7448aa719763a2a688c3ab1466024c4de89bb196a31ec666880911121d9c3b183dd15362a8c4148d110f3a2a7a729cdbb0b822a3c2cf8e89154e391c3838aab0cda024c4f888b110fa069472283ab243e273c4e3828d10ea1022217c5fb085e157a6ddce2d155e3a24553808100fe020c38788f51b75391e7168aaf07be020403f80831d122a9c729882b13c234e46708e469d13027c2ec87071556152c7168aaf10ee028c34c862d1a6a020403f8083223e39341b28a7f14ee39b69288d3e9c9b027c04e8059023e047405c80e49c8f32ec54f8e4d0a8216949198db71d4532ee65d8a8f0b4a391a65dc0a3013a170472291e119762a1a729ce2d155e020403f80830c76393654788f51df217043714e3b86a20d0a716c84f1c5938d610690109c67028c04f8a8f11ea192c34c4e2da242176455385d7150e028c0508e9c98af028c0508c56999b34cc63d8ccc9c5328cc04983dd07be2eaa70fc1f9065d37361ee879d105136fe4f089df1dca32d44df855e9b77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc31889b90b4215044f089df13ca3b9469c8cb512ea322c7118585100e202c512843302aa11943b38de29fa70a0416e4f9f8a1e44727cec9df176d3e6607880849f0303ec5674ec79d8e201a7b9c29505c93db62a08ad50caa2b5a798cea91a062562788c22104993ba63c78e689dc70f8476ec90713be20c2734ce691c913b5e2d08e389da72564766cd031f213b061788e749d772b3c1788acc9d2f139c26548f1869223c2741c5411ceb475c4034e639612079455a4e6186920d545594e59832e0fba729c5ed0bca058c0a04e4d80ca18aa721c0bf028138fe01180131ed938de8878b4a9c4f0f1c2f685e502c613c43154e0381ea165a6e9c16b0795371e2a085a11bd21fa423284631db63a826e0cac90ffe2c926ddc023002a005c00989b29a1f12a425584eb08a133c6162824e990b1c6c55d4c6f85a2016e011805a923f1f8c48f4aab8a823f4a001c30900051896011815f00d5188631080670c492a9e3f290f483b7009c0ed4a19804e286254fc03b2355000e411800295370d2476e4a97943e4122048c35501212a3e3c0916e951716b482745038826140a543c5211f3129fe3d791a894631b147cf49f18d9248324a3c7b51f01103e207919691eb0a1c83a48058d7a3fe2371c2c921891b8628b8dba8c531b8471f42af838a28c2051c6c12315028625485110959027e01180150026005c4bc409d9af6020e0118013002e005451b408181aa031203fc02319e1016e00a8f1080b32cdc5c0839b168d008e02d8aab0106020403f88f5223e2014543802315361b8c54b82af14fe0d241748c85154e01642cf87f3137a320c473809d1516171454789f1084e3c2c2f786290106020403f88f5223e008c54d81d70dce343a04ec083010201fc47a911f14fe0d246428aa700b2167c3f989bd11ce0ba402d8aab100a2a1c0118a9b055e11246e986ed03ae423418b4059990a2a9c02d8aab100a2a1c051809d0956016423c8dc7151d01666428023153620145438c6f014602742568dc114fe020c040807f11ea447c1a48aa70dc62a5c54585af0fe626f4473843d09560ba4050809f00b2468c4a38117018e039418b801903ae48d24a3c2af01e6251c54f87ec9b8323d41b38e4c990b016c5558023190a2a6a02dc083010201fc47a911f00462a6c3718a97055e016c1d487591b821bac54581d70be629fc6858cba9bab274c4054dc386ae2e0a6e0c805150e008c54d82af1a11365631785848c5318a43754aaf87c23eea541c5f31e1523d60118a9b055e23d40118a9b100a2a1c157843d1d8129ee1b18f3e94ef0ea465d48058c520abc0118a9b0dd6075c53b8aab00b61b8c54b8aaf13c223a454188050be62a2c53f8cbb1b8229ea65dc3491cc12a0e5578a8313bd2abe6ca8aa70c52370c4258aaf0142028c3ed878f19752a0e3718a9714ee2aac65a8daf14f6370454585ad150537066ca8ee2950736545538a77155632d46d78a7b19822a0c17e880b0722320c4f884271cc60d8c545832b018e159a6caca770c521b8c05180a10fde365442c87e09b2b18a405180a10e3a36543ed4a7780462a6c6428aa714ee3a5c5574d0f9c4e0c4a53bc0231536321455386e3152e16cc31482af01460284040807f01061ca43ed8a770f1e331c88f83570fe626ec63d8cba99270c0c3f64be186260c6c17780ce94671d845ed49f180462a6c15788f58dd218a60118a9b0eb21dfc02d8aaa8a4f171425644a58b5e36c2119c5f3242a201a05ec3630651016e02d8e8280bb26f465a8a1c80b708cc54586e3152e17cc040807f0106016c55385af00ba447c53f834d0fe626f4049ccb5100d01761198a8b0dc62a5c2d785f300462a6c050809d14fe201c4e98ce10fe60d1c1a98e4314ed016e119805d0032006c05e80c10602008c54d82af013e027402d8115022e0d942ed82031881017602e86e3152e08cc54585f305fa201c4e68c7b1a920d8c3fe884b0b8e2abc8dc8a8e80bb020c040807f223e08cc54586e3152e17cc50e89d31dca23a4119805901ca23d472c8083010201fc88f8a7705ce2a2c3718a970be60174401862b00462a6c157809f013a29fc1a58629075228740488f5906260c540ec80c90126045c2e38a8f212e1bb2049c9d712ea29fc0118a9b0dc62a5c51980a3013a024c03f89f101ce041c07c8e0307ae0f641e78a830606251c205885f10ba2eac43e852717c219e42d68a87087a11c42524be1810201fc041862d0b2a3be420f85e48c530164072809f013a01fc31448f58106020403f88f5223e0ea45da89d311d20d9417380a1013a09440eb8313069229fa314ce4d1c6e0452119c2330c5239e45534a9f80462a6c050809d03e6073412548f580462a6c050809d1ba921de31a8d0e90db0384382c35f065918a63148a9f1d9a18a438285d11d751c1676986298466008c54d8803055e394c43b8be10e0a006c2218d6d1cf223d431487ed060e1eac436883a91eb1b8c54b8a87154e16cc041808100fe008c54d8d6d223e0abc37681d70aee031c6498a7e8e0b21dc72982af01061c1424187ab0e151c161198be1128e0abc2bd88f50e0a370455347058e0a3bc26e0ce5314fe2a1c3718a970b6639d43f989bd196a0abc5da8ec114f52f860118a9b014202740f9921c9747120c5d14877955e3a0c041808100fe08cc5f0911f0dc6) (ReplayFast.packedGroup 6 0x2de43c88b72a6b30d7c19553578b5a2cf29aac35706922be299cc0bb26714d4e59085b116654d465888ae313d62b221e4c06700d20f229a7c3a915b5467e8cf8b6ca69b07d4154534b8752273a9a4c58f09054d1e592871d16e54d1613881d4a6870fac1f68014a6832cbc598933f8e362ae299ec2d305961d4299dcab50e4a2c2299cc15f02814cde07d8b10a66b2e445918b450b4e2d7a999c2eb1a394cc638a81cd0fd9039608d811d02ca0392997cb330d5a2cc2895cb7d22562b22996cb030a822c0298ad315165d43de87b8b76a6572d9c3c88b64a653213c34b529986c24a62993c36106514c965b58b7326471c6c564532197022d1c3188b60a62f4c5c59f531f96b618c45a0531d9d3e2d9c3568b64a6372d245b18a8316714c665a2863116bd2e265c48b68a2232d8c8888b7ea62f18c45ac53158be62d62989c35f06514c46174833ca61f127c986c4eb08993046608833ca61701ac25f8ee0a6130bf43a887711b3e443e904910ea60f064405f80f8a59300549645305877e1e1c40d401185fa0042981c3b916254c068348e4f0bd54a9e953832e992315dc2b880c70b3e324418a52ff8f4e1ea471f52fd99162cea788c1f11e2135f629e8d7ca5f70be445b52f98f6a210a97bc7ed05fe0c0402152f58fd60cb2979c6c10f6a33da978c5bb24414bbe2dd92e901c215cc2788de11ede4bb60fd8330a5d716542cb848101ea38fa974c0e114a54b9e079859ca5cb1ae438652e388f21c4a970c6c50d8626d294ec84725394b7e2188ee6a5bb1ae404e52db8d72462a96cc39f1d6a4b5e8a9836e98171ecc60550f38b6e43ca96ac1d713f149d63df9274a5a711fc02152d18752100a967c035022d4b366378710a59711fc38a52c98026005c4d652c78f5a1ebc71f52c58fbe1f5c15082e4a587230444052c19a261f6a95fc4c724654af623f84810026010a95dc0170026005400f50a599820dbc2f790a4a57301ac2258570a56f1b14361803ea56b144424152b38b9a49142b952b1806a177408d52af85460f228aec64722b94ab63d492ab85c21f6a67accf50cf94aa60e681c704954a9e18082ff135948ae2a08de899e71d4c3a781d304f1205e3cc922a87f7205c1fd46db8772345c1fdc32b01ba2f121fbc5a90c6217cc1fd880b07ee487c4dd89c518f625d41fec6db1a010fde31883f707fa33cc68043fb8be618c44e989cd13ae338463d8975243e34041fd867aa54b3bc48ef816b09e601aa846c5e70bca04dc25f806a8dff0ea4017840106260a24116821d211a07aa010c3db0dfe1abc01051358752244c4e989e1244a100c5da8daf051a45240a99134a54737f445c86af1d4133ae6758312a54316e42ca4a938c2a2a4a94ecd93252a4a7294fc5cf1d9d4a7640d88190c3a3dba010c3a906920ba441489e113be279c4748dfd196a21d419e833f1b5e2ed414483150062055c2708020a53707cc376529983e20ca294bc81d10324a563c28f6ea0031c34800871084e709cc00a5293833e3a2a948c81f251f0ef4946c3bb00d54a2e40e8819077a32f2944c3bb1bc14a1e42391ba8d070ca4341832e9b5321546d44e958d4e37cc3ad8e94a50b2aec3928b3e9b5720a466c8daa9b5b0a4c6d6420f869e0bcc1079200a507277c940c9011e3949fe3d387a9002549f606a8d66a4f749ec560871f16c949ee38b87251585473e5b587251591008e01191cea417008c9054da9804636a28ddc0232375481e0119206801b008c0064f6f80463dba65ec02319793c860118f209e3f008c78f4d538046354a662c02319890fce01183f29e27008c7894f0f80463c3a77ec0231df93b860118ee0802b008c00a40138046004a00bc023002d3ede0118fb69bc3008c6f04d138046344a6cfc0231b3d392e0118e4a9b27008c6c94d8d804636325e2c02317892f960118be488db008c2364c438046310a619c023186501ae011806a97bf008c5ef4bbd80462ef25f1c02317c547fe2a091ff243d49e62a18545182149de3d6927588ee1c4a939c02300b6004c00b801500861c4a938c7ab1ac21c2c23b807ea4df1dbc3a9526d80461834304806aa4d70384934c1690ae54986070926082472204091888ca4cf0a8c10452658d7a1afc4d75263854a0cba644c023002e3222777c0230cb2196c7775203804607fc66386ed09e6480a904c023241149868d7832d24bf0a8c92ec16f0791437e02f89589bc719e486f8de2a4b717cc7245259879a210a92bc023177a1d424c0c7c5130143fe011801721fd495628d85ed18f21794929c1631c85492e1f58387059a210a7b8c19b1ee149263f5871114ae0b4411352458046184c30b806aa4872a9c44052418b4e36da91fc6090bd548d61ed882ea4671d543a782cd04f1487638f8ab4a42b008c00a8013002e257a8d1c74f23461d4a906c3cf23730d4475051ab80461e947708753107a468e36482cb04f1465e011877f1e46354a8c5c023089243b437486ed149e13d4152806aa2df145c20f84c889870074261827aa2bb008c25f806b0c0e04c42f35155860a0c0c4ce51338f82210a721c1911c85448634d87cf0d31443e09b838ca1eb1c5c56e50f388ea165286dc79115bd431629e86989fd73fac0665097808e129a846c8c5117d41d62148aa6a09f455443e40f781ee0212824c197018940560d4869e9ff3)) (q (ReplayFast.packedGroup 6 0x2ff48cd83890bda49b49d4816f09ce18aaa69c9c929a6080aa76c013191153ae00a801700264aec2d589a497ab1ea45ea4f55a67a3d529d4c603275153a6370859c924b005c71f8924a9cf13143d3874ea9cb1d8c5e754e38f3a2222a70c2fd003204fc5fe80db29b618241009390a9bf466c93654dd89820222a50c4c1002d39360348e4ca92b52842d79494a9b717b4273920929b3335c1c682cb04f5535e15183caa9ab25e44d7871f12d5534e151838aa9a31af435f803ea99f005c09e85eca99b4c5ca4b54cb8b821652a64c3a915c1531e3188b28a98b0f5485a541f806a507aa61cb7f289e2c3aa60cab904262baaa5fcdaf15bd526e9c882fd052e526aa5ec7a5174d52ee59085b316b952e6021803f0b3552de1cc8b12a96b0a643aa54b395fe2adc58f8f0115d152c65b08ecd160d309e1dd8c26a95f0c0c135838ea95b4d5c5888b2516e62d1c5b08afb166e117c31882f1245552ae3298657002d52a657885f315d5519ea338b5ca94f1964a468016a94b209c3c8948ea9471a9c5bc54a1962a16cc596549f89c220229bccc7b1a66510c5938b4916ea42ec9bc8db6a93b17cc7665443a886209a946c81f087e4a32a49d4931641526e9048386a9330f6c57c54979a7e2bcaa4ac5b11635524e5998b6f16864d4ca48c5411b6d2e561a88b94a91f34fc57b4129a06e04a4a068016a91b212c782548b9d96299aa44c3830ea939ce73987549e730c0c79c548782d60312a36c30328d9521656187911589520e2a09004a90317942f384e5026e01aaa3fc3db15ed51f609e838ea8f71b14649547986061b149a28225002951de1dd881ea8eb2dd4a39cacb0e422c9a9e5d3cb159151c61ed8af4a8df2c7c6ec8ae8a8db09dc1c7546b88964e42a34c32f021e0ca2a33c5f3166551965bb87251589518e6428b40a8c32cc42d28b40a68b4d1400a545f963e16ac5a053298c8a4ca2a2ec7a52615516e5848ab50e362c2a535c08f14d551667098344a8af4f949808e4f28ab023499c5065a0ca33029abd01d162e4d5c5945453a2b62cc2a07d417168d456ea078b72909b21348ad545196be2c8c5bf9335168a4c646808c631b6d3b367668cc0a89f33046818ea89e03084c780544d90160e646d78acea8970e641d48acea8930f5457f54478b9a4882a22cb7916862d740dd8b32a88720ac9e687912879510605f803ea16b42d4589543f96222c1c2f98b00a87b0f545855319a6322dfa85dd0bb16714ec675493b1160d50ee1ed9176a873037c2b9543780d650d606f92b2825313140945433960e18c4581543186ae2b92a17d2151f224b22a16c4c50c861792a15c37306da05fc09342b786e60dbc15b8262a853505c6d75427802604d4a12d3ff00d5508e574871d15e9508663889faa83f0d9c08a4fad96062bb41e78faca83b2ba46db8af4a8372cc45948b2d24822c52a0ccfe71529505e59e85f3165107a696181e8a82b0f3c575541385e22be2a08c083146228da05cc0b9007d503e2f98b5aa81b1d3c1668754a8172c245db8af2a8132c2c5398af4a80f2bcc56d834d06295016009809f002a1c5c4bb540383de0752a00c1ad17514ffe3de82690ea14ff609d8084a7f72dac9fcc71716e54fde3e082230e294fd642185e527e7146c72753f185320cba9f7c3d51f223f241b853ed87b62b9a9f5cfc906d94fa61cf8372a7cf1b241398750a7c704c409d93e300d54f962f293db0bd54f8e83d8084a7c32d1c5b98db716493aee7798ebaa7bf2d0c5ae93cd1a014f761f08aeaa7b7065499c53d986a24d5456649ef95fe16cc583418b823e27bc0c5811aa7af2da49eacb230e4e2b1a9e9c3d516114f4668f844f09e217929e7c3d516214f361ea8b0ca797079457153c98c1636629e3c01302814f163008d98906b4e4c4058e491e0d148e9e288350a454e7616582c50551107620e841b0eaa4cf45d383810bda066c9ce53c587d6196400b53c395e60d3456d53c184de1d529dfcb430c622d729ccc19b27314ef63f693bb860a0c0c7655099a1322cfa9dcc4ff263d4ede32a93b5186620ea9dac6550b294e4617e9390a7672f941dd8f12950f00749ca8a870336005a9d8ce091605454e1cc91531b5d4ebe2ef88390e9d4eb66d78ae0a7571fb4332830101094e5600d84c727294ea6303806aa74f2cdc2a08b46a74b0bfc1808ecaa7432ccc9d08b38a7472cd45878b77168a2dc4570854119161ab41758c8ca74313fc598539f82da05bc197539d8a42005a8a9d15306d94e4e6608b0888a713c42298d1f089e18342f6801b27254e6e5b085a9168d4e569ca85eca73302340c98e4f0bd94e5e17891fea72b058c9c9c19302814e46904832ea71f3e24009538d85a63ee48d14c1f983e13fa9c5cbfd26ca17929c4c0130a3248ea9c3c0310dfd4e16593871d16e936e61808db8a7070bac96c53818b8e16529bfc5ab0b4a2c529bcd37916714df6272841b08993eb65768fad15754dee5878ae105d60dba9bccb270b462d229bbcaff16161c8455a50a385d6428a9bacb35161e2ddc5a28b7115c20bac2a093738d5a3f5427f537196722c4c5bd8b4916ea2b945bf82eb26df0d5c9b6c6ad23fd4dae07d8b12a6d3023c1f753678f2220c29b2ce4f083602229b1ce63159d4d7e9af85e8a1b7436c56e53618eb6273a9afd3390ae54d7620c8482a6b7) (ReplayFast.packedGroup 6 0x58d660c94eca4ab495442052538bca494c2f6563391f64ff42f355bf819656fa5f6c0e901922fb2741c5f31d054b5e178839912b20f3c96b5077a0ee2d12b18c78b03ee1bbab17cac3158a1ab455c8abb15621504ac6562d8a36132ab15ccbd103e1bbc15183c2ac53034c0424eb7803a1af475b562786a22bdab12cb01265a15829b4c08d26d1588e046801b098205042f65621a272179c151961f82c201aa627c40108060ab40ba8c4eac3b2b6c3528adcac370f3c8d3542796161c7457f52558c025812768c51f24a902fe05f8ed10bda139c2f353e7a7ce509c04350718c1a49b47909071052e1d42b0cc4c513954836178920c97e312fc5f8561796222cdc5a38afb0a820bc445b561589ea1792afad5f516e14ece3bf93b2ac270fb4aa98084a767211c9d955d58f06344c09b950ca9cf1aeca7351ab8f4a1db48d595d50fad5846598915b2ac94f1e0c4815d278d583e100926d1a21583627385ecac172c04a608fbb15d5582688f839f2429581e3d2876d2c0558162f3857703264ce2b01c6bb267a1d4415786eeac032f943c391c0abff0c14a6f551b898a57e4a8d8bbaab431314ad055fd859649bc2ef8c2eabf7211cae955f99b3e539aafbc39915f20bc445c89d31be6574c5bb55f59e022be27a4c399196a24044ac836d0eb23d22af9c2f1120d28d61ac8a34a487118c92155f1966e16945a355ef802a005c4bb55eda50e2f943c383bb1841578eaf18b1ca9bf1784a6f55eb8036132aaf4cbfd1c9a536aaf3d46716f157967248daf15b5578e5b28b2f29222cfaaf0cb0b16062bfc9968db6abbf006c00e84231d6d386e9e380171c35394641a943f262a3944a3355dd87260d5c1758c90abb70fac77e8086abb326f465a8959137a32d45da8acea1ff004c87f872512ed575e2f393390aed572e00980172b955756ae986590a7d46ae03380692355574e3d2883a82531b1c26381289dbf04fc76f8d90a9ef0194a7b55cbab9626caab1cb252a16558aae8c655107546ae8d5806aab9f2d1ca078cc1160557364d994ef2b9733044af55c987da4d0c00b8013136d571eab18b24ab8b03cc01f51ab897e46aaae1ccc1160d570606f8d66ab7f032450c55bd82ee0692708ce1109fd56ee3f38f58ab732ef43088be31039400e2a09002ab6f0d441ec8ea0ab6b0b240e58228a0073f7480155b3827e0222ad8c60f103156be3189234ab5b12fc94755ab977a207aad4c35715b9569e1ea839305d65452ad2c5d706be03740d58f7aab4707ec03555a19396553aacfcb5b0b522d029d2c34d1bbd3cbe79793a49c97392c40c559d815a033aacdc545019956662e89220a5f7414497d885c93e31dc44f8553990fa2f644448943034254e2acbc00505ee06cca15559586e60f4c09355939b3e55aaac8c3030719563e1658388ab1b0bac45b558b84ce0e1aac4c60b1b2630bc40c8bc51c9605849808576ab0f15045755195802e4652ac2cd9f0f523ee26a3cd471379315e72a8c56ab07234415a5581856a3772abfd23b136d55f609090a2aaf70e4c1ab8400aaf32c1c1758ad8aaef2c5c3188b1aaaeb026c04b8680aae73e445675543aada550aab8c5f70eca201aab7c78f1b4937ee2b3855f019637eaaacc7732ab1538e31a863721aa550c43e94e3105155b63b383a1101155ae36494e72ad6005295fc01d0d8e4afaab5c7a927cd55a60f7826d0551559e36384c7139555966608b0aaac7330457f49f1897e27c2ab0c4bf02da01aaa77c9b70be626c2824c30529de4124009555f80d648240b68330aabb1e3c414555b826e17b2887c2fd221e01aaaacc3b505c609bc0fd82a8aaaf3ecc33c8bd909fa19f64a1867caaab04fc18294ef197e0e3c32b827500253bf636483031df9554e18294eeaaa3274c89a824787ba091a33ecbab0a5a068433e554fa4da42329a6c26d269953d636384c729e954f617e92092a7955363b884bf0a72111430484f6aa97025c04c8406aa9303ec5845547802643faaa2cf6f103d550e86a8feeaa832504296553fa8322a242d78a94aa7b0e241c381372a6954ee3b383ab101154e62968680aa6f18d431b8bab17b217e41d6880aaa6b09bc0354bd7938e21d44de8cb5075a2f5c405494f97ca423216dc2db129d38a61d88e289bcb0a5c6f242479c8e091a8e8c5fd23a2202aa99c505242d54c61d38402aa5f0ad43a0552d8c0246caa78c88b196a3924a788c389bb72b746ed8b64aa572bfc2d88b00aa532c2c3c88b0caa4f549c1008be52271549e15187750d7607e47b784bf246554967548b00aa47191c2f349e3932e278a8b5c77f0c0a45aaa90c5d1173d547e06e8330aa3b1534872521da43a2c2aa8dc1630bd95466568834d15d1545e75589b4a9ef038ca7b5515920627841b688290673094c19c5513873e0bac1b655118c02511aa87c74707195266a4c8b7eaa1b49b42f3550baa0a2c92644c3ed07d6004c6445509899648eaa83c1370795541658a85f31635540e174950195a21c845584c8987d60fb464454dda9ba2ee2644c09f19121c7c87f54ff9bfa4042a7ec659182d4ece9d98818a77f0eec5f24ccb98f6332c98f84ff277d53ee181838f05aa04f400a4d91860a3642a7ccd1704022f92698cd31105153de9368576a9b70bf409f94db17f953d62388424a9e702e42ba54f18bde12bc2f254ef827e))) (q (q (ReplayFast.packedGroup 6 0x6ea8abd6812d32455c08856a596c6592c5ae90e513bd5a8e1cc8b2d16522ce4569968707aa18c42fc85f720623404769828713be2404a895157a6ae455c5838b03265a2c4c57f8ae707b634f28abc0fb2836455cb50c6bb0eda1ba4375937d03fa07cc9195699ad325a7e4258d48ad3b2c346d7969b8d5a475ab4cc1111a1a30c442587b30f6220fc1f78eb783263adab4bc1f918815a569be9693a81a0abc3aa568b90963a8ab12cb030c6216849968a811406366c4f089df13ca3b9469c8cb512ea589478585851016289426b84650756378ab40ca7b2d015a264e6965518f60bc4b258afcad03429cb409683960e50fc5818b13289a18c44e68c7b1b355a0685393c501f5455e75d83992caa2024a2695cf0be652a4a33854116c60f3c35688b922ad59564e989cd18f6592c85d8b7b0d5a22e2a0dcb2d16525a0c2f7941aa9d327e477381d721913b9e773944ca9674da442154ad8fda071c37553c586ca3cfa853c5db1d9d3bee425883f0ff230c43d88d0d03264e642f385ed09ce132c35e87ed063e1bb275bc5e70bda139c26596751d6d347622a85250945044668e8857022216fc3fb41119a3a52b477d8b650bb20d940888d869df73474a5690a70bb20d940888efaa14f3474a5694e9214e0d940889655162d429e35290a70a820d8c1b28ebb120e23cc08887192965044642b853d1afa1a5c08884ad095610649e254e98bb23472853cc530baa429aa58cac316ca1c9c58f54ada3d63472853d68b16613c6e8948f1b06dd37062ed8b1e9a3b3474425883f29fa30c43d98ecf124a343498e90a716222dcc59b8b6b168e2bec2a082f10fd23b6c38c8f011b81429e68e884b0ff20d8c68e884b107e53f461887b31d9e24943c78d0d263a429c72849258b8624940c9819729d217b2853cebb07de429c0c984af0bd9429e4e989d51172265c8018541167e30e45a15003965e30e45994e6397022d1c99090029a3b52c48538e631a3a2c1cb4483612cd5398e1a38b7316ea514ca1e9565196a171c1b18ebb21822bd268ed4b11a3a2dac731932386ca4cda731c3612645347685394b1295a0d8c68e8e6306ca4daa731c5f3289a274c6fe83470b8e165c0738e632cc32b3c8038acc9a3b347459c50a7a9620d1ca56967f214e2d8450b8a59152a2d645968b0716c62cf435283d50a820d8c56c957929c722e489a50a7acc20d8c85385f306ca03ecb408f809feb3fd489a54b18ffa52c45ac8b5b0bb61c6458d52d98692430268ecb0114162a245268b2f15a60bac1ea85e70242347496c890111c61d943b389df13b2538c7c8567fa8a659fab48c5411fbb3e447ee89dea14f5a445808b2915a60bac1cc83d51a02277c48090a6ad232c4c59c8b6d21762b9417585f31b5e1a948eb568d96022cbc5949687073218c42fc85f71da61d9c81854b1a9622dcc5ba9453287a55944e68c7b1a0234b45a054b19a5a52c2b36d68d16d552c6a58966196222cdc5b58b81168e4c8435285411f22278445c964f85e22beaa58d64f287e503c98a85f30bf217dc59c863107323b4c3b390310ff9506e2f38121296140c65058a8910fa229c59c940f0c623e444ef890113c234e41ea859f0bb6503ca85941b08be1f9c818858aac9f1ff42ed96612ca2593aa58c5f329522ce4a0a82f11a820e6481754ad8bde59b4a568b6114b22a545ac8b2d160e2d8ca5895c30d4a0e641ea944f0a16274c4e6879d11fe5a441788af0ad230dbc45c81810a82219ab36c5ef2cfe34bcb36968f8b8e2552a56c5ef295a1ff4b478b092d22398c567569186c2594ab47d4ad0ffa5a2469a94ad8b8e52b2b30d66116d95a3638c8b24981b0b9c3f38c0d06555a2e7758b2ead035a1c5018a8116062c4c588932d161216843188ff9289a209c68089d30f3a0f7c7728d3923264254b24ca9f0b0952b6a5685ef2d0e59245018a8116062c4c5888b090c623fe46cd5649ac921ff2b3dcad52d022b8aa56c5db2cf617bca564e63868e5a24588944d0752274c47483651d76398c189568986ca03eab43d68316015a164dc8b24aca71c6c55a564986ca0d8c07d54ad8b3e176cb41967f2c920bc4a568b6d21762c9c3528431191952b6b3f965116d61a94a565651aca21c64b295683966e2ce459496818c623b32b3fcb0b16e62dd498f8eccacfb3fe46a0567b9626593eb278b08ac932bf45748aed2c922bcab3cc4f509da1f82b3bcd871df55936b268b1aaceb006cb1685ecace73c4cad88f6eace32c9cb37c727159559b607d8b0a991b32342af566b96b21c6c55f4e2f85e2084c1a78e2eacd321449828be5252d4a5694a881caccf077c627528182424a02b32c01312ed598e0f2835513f1598638c8b26a70317943709380a81731eca05565f810a02240438e1aa817502c5b6565d8c02172c2b8565b86c647aab2cc431164d57be00995eeacaf322c6839564831703841b185d3031559563938abaaca74c5c7665651aa0a55dc7664d3d88be34f2b27cb0316022bfc583943f2c9159363908abea29f453c55d5647ac8e165ab25d3df0f224ec2b24c63113714f769ee8b00ac8f16543709252ac8b2d243c88b42ac87436c572564196421e44593563fa6562db2b1ecb330f222ce261acb0b16ca2dbc5b9875b187230d44ac563b964a1c845645639962a1c8455c56378c160fcaad8c7892b61) (ReplayFast.packedGroup 6 0xbf48aa4b8788362e1a011c2a700454ee617585f321d7475c6d743d387a6068466e4d43812e02642044953819617d44a94675834219d4b2448ed8c66068433d485b82222e1442d90eb2bf61dbc6a18a0315022c2c5878b01160e2c0c9968acf162630fc3188357137a26ec64188e718f634cc2c293a311da0bb41778d0107be2a7a476c71716121aec47686e903ae109c189904b1e154e8e1ee879d105d4db641386fd23fd350e088885b21d657ec3b78b8522fa03ec6a1936d167a2b64abc8b6306ae1fcc8ff8ce10d46569a9b6d36d15ba1c5c56d86bb11da1ba40fe844717ca58829b6c357212626f44dd89c719c2239c4808c7b10ea372c0eb936d11da4e8c9b7d36f16e94e8e1ab8fc707260bac1ea8f911d5247fc66c954b14a2408a9b7c71716d94db635195a716ea1a943758b6c9a872cb45948ad31672350c61f517d970a289c5348b71166a2d7c5a28ae116fe4c642a082eb07260f547c889e113be279469c88b9120225d41cd86af0d624dec7d9900d21ce3f6a875c85b022243ac5858b0f16022c1c5818b0d159e30fc4de89bb190631ec90d8b13108e1c5c584877f1e2620642f78be51e160a8c8be521b8c623cf2875c85b02224db49b7811121d62b7456f86ad24354dc616e8404a4373aecb5250eba43604445c283570fe626f44dd88e718f6372c87583d51f224ee49ef50eb83ae04449b88b411692211c60c8717167e1dfca7486f10d7a1afc41d8c2321d6007a9b8c2eb23fe4dc4351931d108e53a290dc111170a2dc45a28ae116ee150417586ad120e277c50c8b7f0f223aa250cc11115c2211c9aa8b7116ee1ab457082eb168a150448389572b1a23944878393154a29a4513831517a23d640648a19274617bc90d916d16d1486e2f882eb07260c540648f5917a215044f581e703be418c43e88dd10ba3a2423186710b0928660eb8aa514d2109c50c921b16d14db642d8111166a2cc45968b2915a630fc4dd8c7b26da2ce41ea93a0a6db2ca461f89bd11ce372c0eb884718321c5c597877f232e1bc435e86bf1076308c4db90eb8f664e64009485b82225abc9b686918e5a04445c296b327b22d7c5b08a1714b22a545ad8b3d15b255e41ab8399173a1a448ff89bd0d5e32d44738daf1c8e372c18a85fb05220324875885aa9cf1db4a7353d9ad6a2b8457185f3289a274c67093d921255ad6b5a83570fe62e4c4de8b7311ce372c0eb87171a462daab5ac2eb16e22d145be85410be627d477389d3084e41dc35186a520262da2b59cb85166a2cdc5058a89165a2ca45698357073230fc17589cf137a32d447389011b5e435418983150bee0a44434887d115a22744689597019e5ac605482b6a6db04449b696af961e2c44583943f16062b3c6d796a7996e30fa9b6c1112d4e4db49b7cb5f16b62cf45ae8ad92af24dbab56d1d728994db69b68add15c62b7c56a85f30d5a1504b55d44d2d53274cb4dcebb11714db6175969b06ae2e4c5b98b4726da2de2b4dc2eb16e22d145be8b770a825a6c4fa56a7970a2cd459b8b3114162a245968b2915a62ccc1ab8c3f0d220e6417589bd0ec21d8c65a88e721ca435418a854921f95a965708ad527b247fab50c6bb0eea5a5637496950dd55a661c98cbaad131aec3ba95270dd53f261ea8ea91f92428ab43d31d120d3dd64098f751edd59c628b84aa9c3b59c45b643f390a230bc30296868223044442883f30c0a387440c8bc502c2179a987c8511e261dfca7488190d7a2f94151829f0de24c3c3f043f3822221441f996879fc25a021f9c85107e55a06307861117ca2f1440d829f2bc1592eb358b5aabc31f847c3853ea9d356c43bf8d52a40f2bcc559872715d104460888c55240d4de63908b24924b24943fb5323ac762dca903d32306c6481a991d20702224c8c9bc87f52c8d4de666a8110924b20ec41f94fd0f662492991c1110b861fdc903884b26f24c8aa0dc5970d761db43f686eb0182071ca5c5379a40e04442cb80e706ca4dac7c080fb287e3ab457352079a5a04428abcc6f049d44beb1c8b309c031524700512783f2481a75bd6a11d6d42f60ff83612123481c126c251049a0b84114505f87aa0e6448989d313c210044ac882905ae1d648484efb8bb22552088d17102213ade35d876d0dd21bac9be905e9d43215c8934111a2ae2c445b98b3716c22d1c2d0854102222e0499093cf1f2234f44f08b251bfa34e42c2846308ca2bec5548a6d14560bc48978ea0822304448ab8eb718621ecc3d88efb1b753ade8ab8b37168e15045b98b6114da28ac58881110d9a2b8c1758eb717024c849e78f9113c2277c7f18d39117224042fa80590d5e1ac485180af21793ade8ab81111a1a30c442587b30f6220fc75b8dbaa2af455ca298b3116b655944e6967f168215042d08b0b0222212cb4f87f915ba56341a386a329d1455e8ab96992d024d5c08895cd26f22c1c5818b130c62592c63195e0a6f30444b4091572d32506a818d357165a2ca459c8b1507320f54318964b1a7a4de44ef87e7139a25bc480968721aa40e48949030a83757349ab941b03762cf4578854105e25a92ae6c6bb0eda1ba4375937d040207e491941bb8be657340dd8cc115da274cb448dfd0eda3c046638abaab9b17cc3f586bb0d7a1afcb44880b2b9a0d8c1c880d3065506ee2f98cc113a65a24772876d180e)) (q (ReplayFast.packedGroup 6 0x6fc32386430c8a18b4175866d082a2aac5468b49141e29445a38ecd07aa0e4c2fd85fd1f2227844ef88e9117232d448085450a861554894836d063222040d98862955715041758ef3117622dc48388bd139a277ca488959285e1d64348896790ae14f46b946919f222c9a20ac2eb1512282c59c8b3707263b341ea8ed31f2213844ef8cb512023c6a0dfc07b0c5a1a443f187e512ce29845ad8b31143e2d0458585a115560e4c95f8b75287a3e4481f89e113be34e4480839b0b0a0dbc1b6841521ce40340df8fda9557259c5a08b310c5a2dcc8ad8b5b0b42287c3f18daf13a6430c48f8ee51a72161427e8aaa92cf259c35283091dce2c24775968316214ebe3ba90b9055e1d42773c9670d5a1a943f287e31dce3bac1f9931c9dcf0c2477380fb1b424ebc75b965516f227d45ae53af96d62db498a96509dcf2c045948b2d167203ec1ea8da11a7a2c5248fc7e3061216842f9944d1dce430c4e980291dca34e448f858492cf196c32c884b0d5a1a944b393758f6646ac1628fe1267f1f7c277c4ef0fb1259e4258013002e00544d5896712ed4afe42586a31dd64c743d28c2f0ede4ebc41e4bf797ee46aa348c07b0d222d045988541161618b495f8fdd16e94c3e4ef8f90a57f2d045858b310a822d6c9dc8b731dd622bc85394b09f5b004c00b8faca357212c3d9883c9b43176c0238fb50cd206640c78da0a1df155418a4fed8026005c00a89a49f5b00544db47ff869232ec18a81df1fd91a4603d86910ffe2c447758b11115e516a7bec6bb17ef1db499e47ff80f61ffc348862d06122fdc07d88af1de72d1cb488b8097ef01ec348884b17ee3bac76787f90bb60d94b1d4bf780f61a44853966d115e59da3ffc691166e3bac5fb87fe9dd7214498787f68fff21441848b2f01f61ffc7754bf797ee4c3c7674bf7965e429c77548af90a23a8a183c01b003a0c1a348c80306121a44581932d160250fcb41862d10963bccb4e88af12ce2c22457c9b915fe1ffcb2946918c5a0bac34888af12da150445c93b913c23e445b1496d9006503c7668b48915f0bac3168b3915122ca45968a0b1d9a3e4476983d50bde13842fc89e113be22e465a89010a924ccc894812110fa17ac4538519024e05cc33446918d22196432d88af10961e9441e896712da1504a148b3f13a61c644748b1713d61ffc8a7496d85d622dc9dc89cd232a2ed416287590fb122be42587a5107a0fbc16288af12cf3f848d548af965e1f643ef84ef0ffe4cfa348c2eb100618b418486912caa573c07d836512ce22bc3fe496790060c24b5187fc8d2318b44258ecf0ff20d1c34888af2852274c6fe83651f5922be2cf82eb0a824ee46f4845f17ed1a463fc8fe106ca58e231fc2a30de101ee348807b022218fc8b58b688c7f1a4403d811116e2181442a871916460ce629e85d70d2d01ee0888b7100f61ab45bb86a516d21ac435786a316fa2c3c1c9869105d62cd45348aa5144e1db431f88af16fe569c47483390bf617f4420433987aa513c19c9152915f1db40888b0f0d2218fc5bf95a711d2539c175830904fe024495f8ac709123adc42dc5d70a7a3df2420c87d1102217446080c9062a0c641aa81ea8c7f1db442787a510821f5c3a796030a7a4df203dc111161e2df41c982eb168a2cd42a08aa5144e22dc3f489cd11ca238c4048cc11c8e01ec270855b062a0c641aa829110d2220445688c12b2e43ba1e8c8ad201901ee0888b7d02222c3c1c98b35168a150417588b7139a202466084e10eb2391c45c89e10d222dc4184885b16d201ec5bf83d526ea1aeca8a407b8726150417588b7139a202466084e10bde391c472890712ae22bc4c587e911c6243c3368a69154a289c4118a191646117ca488589030a1c841e8807b0a161c0c31f829119762be231fcbd910d2015c45988c7115a268c0d2900d0ed2373c9f4825f04350f4631f896712da2f6443583d12251286629e85d72651216e5348aa5144e1d9c5ec885b16fe3aa47c8879d0c7634ec5d5485b909e57da348c11116e228643568b770d4a2c3c184885b2d4a200c34856af819617d42b04a1982222d7c5a28b350a822c3c9dc8111061228645be56a596fa5a845b44a1982222c3c8be8b8516be2cd4afd8a18aaaf00ecaab4de3804a378a43fc79910fd0f4e2d483d28a4713042915401808e5002b24c66d000557463b78e18a5df0d7c97752a580464a9267ec7b52ba21b044f68cfd1076197cb24568190aa4c1450a9296ac9301fc38a808305961d5c99e84e922dd304619f80eb01d23042aabcfe72aad408e28590228ceb025c33a4de39fce378a0a8cfe702a114262d48508a80b005ca025049827e4122291c3ed0a45008601c8020a29302648a4491f8076247a69ec5a71a79454e17591529a77119469d49538b42254ab18c6052d0147d601391f4a9b30bf4a6c53318d8a4cc236dc2fd0db540fe2fa903e9ed70bf47b550718d7641c2a8dc6592a35588630891baa93701a4a4d54578ade515a543c6c7150d4d161819344a493007492448f185d223c2ae0c60d2b8156160329584a923168ca4855db8f7a576a9f4c2eb27d14e269c48bfca72b4e5447d529985fe4a62952c2a725493c3e3648f0ea98b0da4a6255338d7e58c29ecc60b0ae113462689532a69314749a444c3811e130a90bc4d1242d2a3e35c8a8ea2ab) (ReplayFast.packedGroup 6 0x16842f985411b5e274c4e689d71dca34e48c98c7b12ea224c84a93a30cf219d433d4d45937e3c6c3f7807b16522cc45978ee716522cb43188aeb1bc60f6c2f78d4517fa23ec3ac94ef2ad60c0c7154f1b96ea2db43528f1a9edb56fc1894f1b96722d8c2f990bb1b5e274c779c8b905d22bf24dfc7ef00f6523442594fd137e18b432d94a71b76004c04f8fad002a4aec4bb94ef1372429c7f649bf9096523441f83ed223e26fc6dd4d459a8a2ed2773cb2d2c7a2ccc1d48e091a0637ca75bc4c52ab657e2430cb3916c642ec5c08afd1f1e17cc1748e748cfb18c42d085f30a8236bc4e989d71dca34e44ba8fd11506330c8808fe710c219f26e3cb4716c22dcc59b8afb145629b4554932107b60d241748dc69c5f36ec009809f1f5a005c00a91952576469c4bb890d127e59f2715c08b027a179c2f684e71f1a3934315838d02da412470c84cb003a09ea70cc4c704ee02126f1cb29165a2cdc5758b391a82340c6d749bf9096523441f8d0d26860fb498e80131f5a005c95d8a0112ee26aca7785410eb639d24b6c2f11fad06ee2f98c83196a26fc541407b837601ec587896d15c22d145bf931916e22cd42a08b851a760f54a288f9113be27846fe8d390b0a118c1ea8b350a822dc45528a2715f257d41788c11158e0d1c0238d731f9a2da26b9c1ff212125b60dd807b15c22dc45a2896d0d4a1ab45b48b772d122dc43528b690d462d7c5878b3516fa17cc66089d31dca37f454195f5084e2e64563496d837601ec570896d16fa2fde423930517ca2aae94a8e1892db06ec59a8b0f16be17cc66089d3282641da45dc6bb202506fe3a882af0dd506ee03d81bf0fc606ec56e8b4116622d6c2d08b0b022218b4b34915b16e659fc660884b2cae274c4eb89d91c4a2bd47728d3912ea21d456183cf1c46161433c834f05b6123c26c869189fa378a0ddc07b0d2206fc03d81ba896b168435886af0d4a1f8c1cc85f31016274c4eb8ee51a7225d45418cc31c46524488090830cf2029c26c8926837704443168aab117659a425a81bb12da2d1a0ddc6a517ee1ab43f287e30d4635cc66381bb16c62bc47178abe837753142d081bb14562aa45368b8115f62b247c88d3b069e4a8c4f04d738eb21db45bc8ed316f52fde5b58b6d293a2d6245dcad311763bacb0e4aab8d5a044432c865b2d3e1a8cb0e8adf17ee447a0dfc1110c5a01ec0df8b3116822c2c2a08aab16ea3e444ef95f315e92aae5988b5b161604443168b4115ba247c5b988451a9106fe03d81bf0d232b3c5738b0316022c1c99681112cd22c44a1f869116260f6c69e96248d23196432d884b26ea48520dfc07b0d2206fa4b3cc83196a241c7158c0c923f16842f985411982274c4eb8ee51a7222e44ba8cc31506388c8808f9b05f20bdc7d98fea90a7225c0664691822218b442986912cd22b9456a95730a825a6c4f04691917618b453d94c50d222d1c5b08b81164a150469e469192da1a441788afd29523b3245dcae515b22b8c2f9967a90a7044431686590cb6214cb3489fb14f228f456a8ad9223e46ac1e68ebb159a371c1a788af1561214e088969f15b23db457185f32d5506fe03d8ad3037e59a425ac111096a2cbc42986bb2b9a1db4a7386e90dd619a4223843d03f208040cc818f010a01ac1b185db01a20462429cb37167218b47c889e11bfa2bac1b18f011572368481887fc896b2cdc59c8b2d0d9a5a3469a41bf90963894853963880f706fc03d84b50c8a2c3c59a8b450a822dc431688530d4a1abc3588b6922d62dfc1ea839305d629a45528a2716fa3b4c7668f9109c217f44f089df11d232d448091291081214e7ee8b7e896b06fc5b884b50d5a2ddc3528b690d462c3c59a8b4500f618b4184917d1dde20b43ba93ff17ca5742416cb5f123e2df2400cbc91a6649348088585042e2a7a25ac1bf166a2d7c5a28b0f00f62dc41758a69154a289c3168af926aa0f3c6e34415abfa302a0dfc07b0c5a06fc32386430c8a12d420a8b0b242a1a943568b09161a2c04184882d1175105620a860510a63bac617931c882b1f9432286430c8e19b431684151002287c54e809f16ea2dcc155943d1d9a3b4c41585fb0bfa277c65a89012252544c44288d911e92006316866d0c8a105418486a50d5a200445dc8bb15563adc9e68b4312ce2c82555d3d3167e2c744b3c82b18c6524245dcb6d1d6e2dea400c62d0c8a190c32385d50d5a1a94351830910ae200445d8aab12ce1d643b68ed316f1259e2ea8857100214f44b387e10dd6005414e824304052aae1a386a50fca2dac54c8a1b20be2bcc6fe89338042480245dd2c916da2dec416c76d12cd12d603d81bf0c8a18b425a8b3116822c2cb488b74896b01ec0df86450c86191c316882d16064cb490a8b13160212d44998aff1dd61c6458444b585562a045018a45162222ec57f845f0b4652449158d3b12ae34e417682ef19062784217882b1e7a0f7c4358bab1276217c25a8429082d22ee588830912ce1d64b548bb4905b01ec0df86450c5a2aac4298605103a0c2440c82a70786059c0a2839105d63bac3b78d731dce20b458b8719167d20b62a088bb120e22f44ef9491164e590441646918a8222ec48388bd13be52443484ee78baa46826b9c2eb1652282c5268b39165e58f41ea883113c22bac47488b90a8e15243ff4aab80f6)))) (q (q (q (ReplayFast.packedGroup 6 0x542c4b38b249e272bd4559872115d13bae0ff90bd021a1c125ffc5410dd2139422084f1088e48ec9ab89b5136626c4a778bfe92f31fbc03d8113017a0bf435d94e711761db45ea86eb03f208044bc953d241201ac20e83f51ee2021406b904892f3111c25f844109e248ec4db89b1136a26b44d289790a820f6c69e4cc986c60bf4904920b0656080406e806a97ff36fc6a040bd85fa59cc1dc8f130cea2ffc40894f901792ffe1dc8d17197a1e243c58137221e33247b5827117fe0fd233ac6bb0eea53e437541138fde01ec08986751a53523442594fd279a4aea33ac11315aa2d0433a8b492462503c5a38daf0752274c4748d292c8a1aec3b686eb03ae32ec5764d29968e503c6d78701939a31ec41483db15d9124e2f1838a822719d43f7807b257e124c56e87011d9e523442587f929fa041c089809f0cb60fb4795470196b616842a08b750e023bac5b994531b5e273463d8ccd1a020afc6d0470196ea2d6c7758b7328a64682249c6750fde01ec249878f1dd61c046948b63291a212c61894fd0cb64652694c78f0f2243445ae876d29ce1bac5ea874f0ea2465414b813d1c324c2c1828e2b1ee20664a434ba7a9fa36ea380c7ef00f619d42498eeb0f1e4afc5d38d2927fe3f9c380862d18611c0617483a90be616841a4878f0a8237546fe8d390b0a1c0419e83cd109620f27f3cc310cb2196ca4691a69a531e3ca46884b186253f432d8dba974f4afc3f7807b0cea124c2a08d29174e2b941d48afd05d227d44e98ee511d22a0c65d842703ae1bb435188b8974f1e3c3cd879d1b42436c3b688bb174e45546954da18c6217cc2d085411b5e274c4e689d71dca34e463d8975212a44041cd8d3f11da3f9c61d4d298fde01ec33a84931dd61e3c5c0935b1e8a1aec45d876d29ce2f543758ba70e9e1d446dd844d139238641828da11c55124e69489e109261fbc03d8ef328a22d8a779c82907b62bc25f9d19b04f5124e3f7807b17e64ffc3f7807b0cea2fcc78984931a52274c95f89f5285d2fce69489e11de64afc69489e113a648c45f989e11c122bf2918ceeb0ce9124e69489e10fde01ec24993ff1de7382457244938cea34a44f089d312e64afc779968b1dd6124a5f9c9f52469124e2a0923124822fcc249523193ea4c82249c5a1246217cc54184930cf148c64138b809de734a44e986750fde01ec9188d2913c23bcc9e28ae89de756bc779523597024c8491a52319e264f14592950b1b5d3bce9e28b269a5334e477292bf0a8219d43f7807b28523bcc56c8ae50b423bac1cd8ae301ce17cc7048e231b7e031c3f586bd0d7e34a44ce4ef3a8524afc33a8ef30cea48c495f4ef39bfa1504a2d83a91dca15042f98a83084e22ec40589cd18f638245bd86ad1de548c69188eeb16c148c677285410b42330c918545b942e296454a8b6312662bc2a14d2bf0cea1fbc03d8f132d1650bca149451a91a212ca7e93cd232950be5648721214e2c92a14cee527fe150454184271d9e212ca7e87f928521a8c3f586bd0d7e22e4a178a00a4633bac69c8dfd246150be09f8e56a8531bb4374902d1392344c9a18303026e0e3a499c2e9069224cc773523195522e04990858508ca118c9188afaa7ff523442594fd223e4f3632d93bf87da20fa95fc7ef00f619d495f8b309e27211478995b1251d4ee62cf8954a57f2b4c59692a316724afc4f093759a822baa95fd2a31dd62cdc1d488e9257e58f435d876d0dd6075c9ba52bf965a4a8c59c8eeb166e382495f8ab924a22baa95fceeb166e4a8c59c8e0913be32d46d785f71ece2ed447486cd257e0ea4148937599762baa95fc22b131234e43188a4d1512282c3f78bd9110a21f44c789a10e561da422f924119ca380410b8aeaa547523442594fd137e3eb432d883ea52b068433f523185d20f6c1a48c10a45720649df881aa34336bc6818e08a2fb0fb480950c39fba404caf78dc79b8e0c1409f9230a02704f4a368fd69fbb0fac9a183ed002e59927ebc08b0cb6584c78dc4c7299d371e3de82752bb61b1c6a2c4c70ead26fe1f595c88ceb1fbc03d86750cfb2144b0091ba8ceb26fc80989bf1b8e26fc78d8fdd137e3c6c33a8d450a8219f45ac9317262a16846d789d31dca34e454195e30b0a109c29985db08aa128a33ec54109f219f45ad8a1714b22a543528fd6a06313143d38a63187a022233ec5410be616846d789d3139a3b948c98c7b0cf935164df90311e3519d64df9013137e351431686751b8d417e1828f712336374c06246759e3619d4a078daf139a31ec7edcd3f15d919d681885410cea3f6c5ac503196622cbc35283a9165a29345448a0b15d6378c1748d411dce17e44f085470a921ffe47487fe9a8b26fc6a2901394f227ec56e8ad515a62b6456d8ae315ca3fe46a08acc9a8b26fc6a28dc796d62dcc3528dc7170135164df8f1b1a8a3f765078a8d14a2503c5a08b3d167e36bc35289d3139a37f463d8aed05d20f6c1a48ee71ec20cfc4148cd901663f626a2cd45137e3c6c2a0867516b24c5c7edd3150b4236bc4e989d71dca34e44ba8a832bc6161433c84270bb6347233ac5410cea2d6ca2985a11b5e274c4e68ee5232631ec666867d95064254680843107ba19f233ac5410d4a19d450b8a59152a3f5e7738af09f9b20ac41383cd0f1e3bf2773c2e907b60d24a7146758c62) (ReplayFast.packedGroup 6 0x32d46d78add1b0a2b6a6c3cd8715e54afe05e85c7270216542cb8e4d0dc203cc07a92ff007e17b4363813726152a8e4288aa2a5471d6c56f529990162024af3875b262949fe170824ea1df0ba41d483db0692430465a88e7120e43bc405514186064502126c2090499490e4a4852ca47b201c6d794bf0eb62b6a91ad4a528e220aa915c20d03ae092a8d0c5c3117634ac21e93ba9ce71aec45d876d26fa2f5473985ed0bd652ac6ce50d19a261ba27f3cafb1b5e2b327eec3db067d3f5e2a883149e57377c5694edf84f60e2a74bc5ed1d2e179a734cb6f0e362b12720c349069e2ac26efc3491bbd38e620c902c932718445f28cbd132538be2ca86e10bc934a615383ca990b5a3c05e4aa3ab7248aa514c815251e12fc91d449389264f024b3c4410dd11c06807880a89a32a8c79e42fb8bca17b4089c1370c5502f63f7807b017a34a40894265a0263f5c95d4113817a2cf45a08b29169209945a1964505f62d1c0898b3f0e02496a089c0bd16520bec5a3940f169209945a18b410d5a2cf45288a8d141e1fbc03d811305fa0c2457683db09fe27844ef8ee51bfa262465a802d1c82202c72387610ec60e44440887d1136134455d8213041e33944319051081a03342b244d183fe4c9a17dd6690225099605e8b491682044c3f7807b2cd2503c5a382fb167e27c46428aed07b62d0459f86a516521cb459e8a51151a283c17e836904560d84aac82650e3239047638b1713a6273431b863512fe37f463d88290f3a223445184d111720bd41798863008e10b412681d70dbd13461ed87e70a8a49e40778344883b3b9445c855f05ea0bcc91e42658d4a1d943b3841d13c2277c7728cb5005a202c7238391110221f4514832911a2031c0eb82650aca22e42168aa684cb228c6fe83db0fce150c4318217068a223c132807701dd10761ed882919b23d8469f879d2a6e2eac03e89d917b2238443a81a3075a4dc217dc0bd0fde01ec08986bb29ce22ec3b689f123424aec17d92bf003d0bee220841d2a7902f605e84d12682134405e87ef00f60beca46884b29fa4f3404f95ef0e36551a17dc4d1017a044cb348edf0fde01ec1b4932505f62d945ba8b6f12ce2bd217dd66b06c60bea268c0bd022659a476f931d0fde01ec17e8c5d09a22cc45058a89165a2cbc59c963d16662cdc3188e090eb639a44f089df0bee17e44bf8cb511161c64404953b20060e4444093271246075c20786de98bb212c71244d1817a044cb348edf09a22d945ba8b6f15ea2dcc4b3d453263e1be63ad8ec689a3044cb348edf0a820d8405e931d0fde01ec1b482fb142e296454a8b5916c62d745788b6107b61e443ad882926e6277c17a82f3196a222c40388091c8e54ec39c85ef0bf60e4444084af24764a64431840b1c5d0bee2a0931d0b423cac17d8e390be63a0c4b3880712ae25c44ef89d313aa4404772899719863f445418e23085a02ac37c8aad16f62bf447682f310c624e42688c390f261e5444644d18966134462e4e398b4215045158b81264229b45bc8afb1a824d6c69d900513c2277c7728d3911163f442c2873908c612cc553893885f716847958541263a0bec71c8f8f0eb617cc3188fe7291d38e62d0854114562e049908aa914da2de46a090050ebe1d744f089df13ca34e44ba85851f66490a37cce390df2382217dcf2b05f62d743ad8b6085f73cac2a0931d06120bec7c7875b0eca1d9c2f9863114462a844b389b91ff2255c4b893a32aae161217dc54114562e049908aa916f24d6c69d8827200a1d7c3ae89e113be279469c888b12ea0e6c2c28fb30162118c440887d05f624d40de8ddc9e57150498e8b5916da2dacb1f85f31fce3822791c2f510c53b7e05e87ef00f6044c17e966913e23b7c6e392a3109634343d28a6329fa20f4316865b1fba004c6dd809f29de26e485389a493e30bf4364827723424c243d38015027a0e344f892089dbf044cb3480bd0fde01ec17e942921a23b7c53587ef00f6044c17e80bd2cd250a479190d1257e49fc76f813f07ea004c9c4919b0712144c01182e50fb53b7e09f8edf1e5617b2791c1132cd202f43f7807b05fa5564868813f1e4629ac13a85ed097e443a791c7ef00f6044c17e80bd2cd250a4868813f06c21ff42cf86c7246a49fc1fa8013271254f4aa983890bde3664011852f0c5a3e4c1c887db27fe50bc791824ca85f1a8c1938245018a129c07385412106255c4b38b732d0a2daa91ac7ef00f6044c17e80bd2cd2434409f9234a853044c3f7898300f5381e2a08e06a7ff2cb459c8aeb166e39c46a052bf827e0bf491ac0d301e20312918c3911ce146863d48275261138be4d68087011238ba868ca63206226b40438e2f810a38ba809cdc7002a4d0c80950bd97e201aa795c4bf24113c8e0698105018902f6089969f01793c4e3c08f229dd701945ffc201188525e6904806b026e536205ec11312f21fbc03d83631992449c3c080bd16622cb459c8b3315d635044f0898917fe1bc40ff8a7b29822c5422f8ce497ff139422084f12afd02f63f7807b022633243c08363224e02f45ba8bff0de207fc53d947297ff139422084f1247626b205ec7ef00f6044c664878106c6449c05e82fd17fe1a8c3fe8a7b0b3e3bac789964d16b53c4e2a08f131e562dcca298d411fcf259c4ef4f2b8a820f6c6a08d3d13be)) (q (ReplayFast.packedGroup 6 0x66c7b8946d05f501169ba804485f7260c7c68f8b1c1508f69c480e5299a19f43168983047a1e8c7768e2b0e1a1154985820d026e0bec323865720be569c2638473206e1d3c9ab85ef0eb231bc5a490bb15ca2e042c28f5b1439400e1ed8afa98df31bc4f089df1bfa34e465a8687100e576a637cc6f196a34fcad84c6f92ae34fc343caed264a161217dcc332ba249ca11ed389130619f407286870116191c09e905f2b4e08f420f90371c9a3e3413d91f8847b4e240728687011604f40cd86570cfa260c32394cd0c5a1c2c3888c6f0f1e083411385eb095e416411e8861104e27844ef8dfd196a222cad895db20064a6417d934f15b230dc5ae55db9d5e2b8a343d4cd18661a1cad380132b723452343d4cd0036005caed87af2b92215c34355db8cd24b4caaa505f8332066c82f4bf397e60e3aae8c7b904ea1d5c68a84c70085573600995a6ab930b1c161870cab730b24166870ca99b1474290870a861f25fc36f830f11713a161ed83df148201f2072d17101c938ae13787730ea103969c4867d01ca1b143608041027e2ff464985ed1c9a023c25b95b88083561c0204c93827e3a145fe40e5a712324c0728d791c5602341fa4e2ba7120394181867d192638ac61954a39e26179c0fc862b02da4e429bad375166d51467c685e69f17019c7c5537596c216845a34de395e2404456c40e5a71203943d695150e1617b423e95b281cb19f464993891866065c09e9375079a260c71593990bda179c1738305095e17bc042841f0e1649243888ca10f1e378c11e886128a2528c2cf80e5203921865728b7b16da1a9c43054a390525144a6689e113be150445c86d3294508f66c486e9047a1f143fc53758cfa3adc9c49375186556e6315827b02de3642742d60d1d0956c657d94a91fcd38ae4c18e2aa6eb04f49ba4c33aaaa01fc619870ca6eb4e244c185e70bda3e3427384c70c56569c0b68305254e4122966c73913c620a2649d3890cfa554c64995871ad251ec9664c938cfa554c9c480412b621eb4385847d19260222774cb2926ea2cb2022d32116c22d1c57d80450b09010636186c50d72028c4d689b1136e010400f8043136625dc2f986311dd21c4aad8c67d27124b3400e83031af2005409e919b07120e3c0e58711090656c40b785e6ab6329ec1e552cd8cfa554c9c492cd2b4e56c4637841f299e17b43d781370e1a18ac16184f509da1f6aad8c5e50bce04f4aaa95af883e010a966d553259a1e8c6cf8a37026e326a637c67d1c9a4e24388870b0f5e31bc13d813d13063e341c54baf88fa2ebaad3c04100861c42ac7c017002a0fcaac3c6c30d8a0fcaa66cb2f167e2d6498b8a1b14ba2b6c7f194ccaaff023c04694a10bc9504656d82e915e54b36aa9908f13e6005c00a80432599378e6f18ad2a59b4b34a08555b88e64922a3ec70d044a072ca3e92728927183c9478be50c222ef4137849298531fb44a78c290efa207aaabcb2f167e2db498b913eaaab1c44637870aaa2b146c28b870aaa0f1c3428f8710aa0317b409f837f29561fb2a7dd641163d53e63c78e44a9eb145c25140e5808e0d9407254e3860653ec1c3838f053e541aa14c59128520fd214dc29b1b215346356873aa98312ec27b54bfa54e364418180869fab0ba47ea54b18d7a1afc04354ab8d7a1afc0444d15860a3452a53c25305a952964158d03101152761ed8fa4a90f59bc5b6545b8e4e2b22343c6870fbd514e1528208a8a32d0c56a8b3f186e2d1aa17c29b1a520e32a14c2c50fbd4ffe00e902c8d0f1a1c3fb53bb8eda1aec5ea5389a2e202f29c0c6bb04de3c843aa5337a6fa4c9e8d086e909d201aa992d58715d94c8e9d4908ca57f008c375523d816e100a8d0c6ed054a1ba28cfc2e906921c02847c925027a554ca368084924b022c0468f1a817b02f4081865510962492642d63d16612f6e5118a6515422f6a551ca1b14ba2a645ed43f3808600fc2ce4103817a34bc0814111ac222dca081c0bd02060444329862d154621441f98caf2c62207440c8f0d178a05842f595df09952a8eb47933726d603ec7c08ab515ce49446cd4103954602f42e187fd06c62a8c05e867d190a468495f93252c96467c081862d246a277c65a934105f717cc91e41038b861ff433e8e270b2e1654081847508e2423c29c84cb05f54afe33e85c32462194c32b92bf25fe3b2c35e843d20594bfe35f8c92a57f0c1409f80f3002603140688d13254e3e34a6b923b1c9e1bc2953d58f071948c62cb859501e611c4a688c931d95468605e8aa30b86321433e91a1228244bc31686530cae1a54765919f2aaa0f3499292ff246217cca54882b1572494456946958d8e131ca5587a90d2948c6aaa8013079a09d441592311b2144be713859729ea5712739c391254d39b63f087d7058e0b926c1cd8316392a8e05e8d2f1545360e6c18b1e9547321455194749b0f1af435f89b6954732148978c850cfa2a8c05e93230b8e361c5ad8af115b22d7435690ee9b0f321433e8aa3264617cc6c3862d246a277c65a8daf1ce5361e642867d154602f499185c7270216542cb8e4d0dc203cc2f6813700d613d42788e6d263a361c8778e73aa022b72736d4d10dd136163938b2495472a8c05e8e732282321499292bf0c5a4bfc6c28ab915d639b456952ff95e22afc7368ad89b0b17cc6c38d3f13be) (ReplayFast.packedGroup 6 0x57769a395d90fe60d1c7df821f05c20922a56c7b30fb60b7c0358135296252b404353e59a2215dc9f280df01aa4c9c35e86bf12be57744ce569b88a65932b48c7172bdd5936b26968aad1b1c5c5b7568b96ca5a2638e8b1cac9b1c5c3918b1e849b114cb08824d134a196cb088659049a53b497f922320b2110c91d8086a44715dc06f80d51a2626c693286e8934b13ac591462996461c645b844eb96e2113e38c8b68849b114c1269059260248ec227844325fe488a227c453089e0bf43f689b11e8e18a43d984eb0fb60b84784444f826e114cb08967d0caa191499a865b0cb22e2c3f989bd196a59149a389a50a7e01ac227961d05be1f6c3ac8ddb0e2e2ed456d4ddb9bb62dba4d2c43f1f16581c4bb872313490936229824d25fe15dc06f80d51a261ba435e9223a4462692b22c7b32809455e38e8b24849b191468884532cfa196c32c85770ae2037c087810d049a14fc035927b05c6455c1718251054a1f6a126c0691f16581c1268f08ac0f0c0c00a827126860e1aad0c71716d5506e1af92029c632b741cf8b7299fb196c32c8a5388da027a4d8c65b0cb2587400a86ca88db1c747f6445388da195422992f913624e5467e8a532c0e15a4a0d4cfd88da114c67e86c12a36213c32a92f913624e543da93d11c62183493686091b3e14fc3a89019852a1f6a718d60525f1294e97c86c11776179c0c98c3293631ed436086550cfa5684601927288a711b432a84530d721eac7968d692cfe30ca229c46d0caa1eacb3f846d0caa26c43d58f2d1c62114cb2290190d86561c74b80bb14a5591632a9630a0333cb403f860d0caa1c5423f8e971d861fb2718c9b108da1eac79686550bca347cb0249b188da1eac32a867d180649cc24085bb0b2904ee09d8e9688db11b43da86c11362406497c93952a3638c280cc46d0f6a1b044d896110cb659145168a7f20325932b42d2d715f111b63d5846d136259fcb41c8432c625a0c3618c32991f3efc647568390860fbcb1882cf09061c4ab3fc08d2c7159b6b3687f297474f5c5d18084acdb546439193c2a7af1b0c362808494631794047808b1c9e575a236c46d2cfa1eacb088645266a196c32c862d136249cc1559625146217bc936827f0a564f5c970d6650fe62b041a98af29463196c32c87ab24e65844322967d2c4a28c44d8901909061c4c161966d089e312c27587daa03300d400d86c325c2295c9f285eb083205049838d1106ce057408a452b937a271465a89752b8e20d4a0c8a2b14da2d845a3867b0cf223b40d1852b20314d464738cb5106a4d445b5567d908e5622b12c7c104461c34b12871288db196432d8a310d7211b4221964cacf73bd45784a37a1462c424d8ca371361591632c865b01052ebe3618baf002d57fe1f595ff010d26c64d896771a3e591432c865b18de4d743d5955524e6295c7a38087027e48fab3bc6b908864bfcb3b87ecac8b19f49e88d1f2c8926c64d8867d0f56210c1f6927301ca59ec2f28bfd1e0559ee939926d28f60a6e044813f0bda143c28b8713044e0b8c3ed82a70535039636180e4acef0c14ad34f03aa2a1b14a6e49b1ac22196432d8645136211b43d58f0324e6211c41b83232cd959be29f87daacdb344499a8577018e035404386c30fda29fc173966f2cda59ce5bb8b690eb62df2b37d6552cdb2e2c3f989bd11ce5994a03cb6b269e501ab32c7232caf1c9455b565595f22df45708e41299248b2191d26d0c12178413382df0a7e0c8c1c5446d8cb6196435c91a10dda5934aaa960f04065874236965384464b927d3cdbb223e0ea47d3565188e6128a78dd25309963a5c0338e42946f2fac3da86c12282371c18295b3146e587478d564d8cb2196ca28564b9cf240b2b22c6c301ca533ab20c1a308053c0e7819272ac7b0bf49c883b5052e0e32b1cc84303263a5c2f6841f14ad58c63df94b2ac4b1b0c24156238f5630c2b09c2e90752584ab0ec6590cb6005a8cfc3a9233d403e1d48a1d05d20d2480755b38cb21eec26295a10bda1b1cad9561b8026005c01e5269835a05949345613a01e2872b08c84b1d0d583635d918aac07586c90a4cf1a6d20fbc03f8cf0ac0303542ba47ff86920e6475a922d25ae274c0a487feabfb174c69a55f7a7ca15caaefcd1f2bbe1d4aaf9c72115fd577e68f86290ead576e19f8ce325a120e61f78839032617b4aef8e96aa131c8404f547da99a54542f651a98f7246a2a28c4832aa91136620902d040601a422652e1aa2a107caaa4f8d898e394a426c5ed0bca058cb114845a712028c7c6865b07da4f3497c884d108a51ec76fc13d07da196c0458bf305fa179ca288e4d1dbd3e36051938910965234a7e8e718f5649ca518c01d002a120c3e08a3093631b14181801526861f04a3e49ad8f82021c2398a568cfb0fac89940e58f7e11f438540a3a712039411e86c30d8a1b04051813d0336382a191c0230fb5028e8b8867d271208f436086c50d861fac072862d014604fc82f808f0f5e29ac95386f906461c4c03f8e708647164c2c780c506461ff237ccf8b1f1a5422051c6b90d8a1b0c05192e1136226b44db8977136617cc37c55d19bfa377a4f1c9e30e814dd65f28f8ca0bf0fd45f94e7185923452705c08b010a0c145f94c6f9af2005217dce71104d08f607293890cfa533411e801d060635e400a8647027a))) (q (q (ReplayFast.packedGroup 6 0x281c34d81cf0f4a09344e8860d24da367c229884da0f6023c262884d01121d4c7cb80db133b0abc9f844538d36114c4ce940494a723ec2f285e7097e04c46cf93e2940f073c3d2869b2d361aec3b694e7204e1bac3a887db055e0b844e4499d839e1e94126899d1085274647d93d12bad26769ca82c527a2581430686091b3e59ba3bec72316c91a6e2299611039e09343d2954f090e01a43b9853f0fb60b8c644884289d71aec8d044878f76131461e95b288db37bc68c86e88647182c3be9476849b58440e786590c8a1e94229824d1dde2dc459187210e322b1c5b482e10d761db481387da849b073c1268323089f5a2438e871f0d761db46638ab6864709340e78453163e1ca43918ac31a4a2d92126c1cf0cb219143d284532c220c8cb3e8655266a121c32d862d049a13ac227915708da1cb4155871d140e2a1458b8b1b15a22bfc61f835707260bac4de89bb19c257641e98f19196a239c4808d332b8e372c18a85f7052243e4442886911b222b48b1812727d1113e50f8a61153a2c7c5a08b5b15ba2dcc5858e31013e113c61f8759137a26ec4e28ce11e3255ac47389011a6625d40438dcb21c640e4052829110fa229cacb885c89d704a44e887592d12113e5a08b5b15ba2dccaec8c3e8647183493686090bbe367c29f827da0321d4a126c65b0cb2371c52941cf864609340e786010bca3264427827d0a6a393c92a87b3278e173434d4323849a073c64c813d0c021794427827d0a7614d42658323294109f630085cd2651073e0e7824d08a6113c71741cf88a658440e78b2316e2113c13e84eb0c1a49b44d28d131dd6080437887eb28ae0cb4390899c946357d44cec35f158d13ae12685e51a2228c4727808d07de4fd213ed611039e113c229899d168a4cd45bb8b7d16e21ab4591824d078a13ac2f7860d24da376c09085ed0e322da46898e050e422b1c17181fd0de20aa4727808f04f913aeb0881cf089e114c591824d0bca179c275922328ae139472793f3011a143c88481ad1c8601ac68987db05c6507a884d61108a6073c591899d089e2c3c12685e702422df4275922328ae179409a815d24ca4d9457c930725ae507c3ac8eb89bb72c3c57082eb07322d7c5528a69144e4eb4b5689cd13ae151c2a488ff12ea4fa49bd88ed04ba097c42f9109175614a433c444f839e5844229899d16e22c8c126844f0bde1834936860915f2376c38c8b691dd653849324ddb96fa2b84a648daf13a623a465d81d70e322da4aea8c432c1e4992227c1cf2c22114c5b88b23049a17942f381372902488c227499d849a211cb1b41cf933a114c12695e52c8e073c2cf8ddb24da182ca8c9346abcb26746ed82fd0fda073c304926d049a57947a392e89bb7267412684531bb638be2dd96469bb7073c4ce860924da17bc12684531c5e57946ed9689163e16cc5ad55e5abaa4bfcb0783f30d7a110c8d04ddb97161fcc4de8cb508a657924cecddb08a609344ce9611266a073c305926d1c5e546696789d319c25462ad4c2e303f60942a8cc7f3068e49843f58eeb2d122e6c57a52cf8c1249b430685ef106a202c77582010d7e1af41c88db92cbd38be22981cf0c164d1a6edc1cf0c1626742299611266a17bc4d9d347289a274c67087f32b521c74a8c499d839e1824936860d1c5e15a42b7899d293658f49c883ed260e07ec0d692ce933b073c7179611266a182c304926d0bde09342298ddb079a2e2c61a87f32baa110c4de89bb1c0a32d45e489b3133a583e09f8c932cea17b428787db052a0a7c6c849b395f62b8c4d98ddf060a04fc07380809bb7114c1269553171630d43f995d5088626f465a8e051bb538beb089335039e182c304926d0c1a17bc12684531c5e4824b2295d52c1e1bc2b22d3352c8a1fcc1a391ccac8b26f465a93fb2bcb5a24a56cb6f1c922d92717c4532c22093461a95d523421bc435e94d703fa0a5c6c886bf29a930d65c58c350fe5376e4d9899d9b5e267261ac9bd196a30d46ed95e516421c645b34c35ad122dca0e7c24d08a6073c2dd8e2e839f073c61a824d0bca393c9b493f4946f28dc57153e58e3a2b42854cafb15c62c441e790a8986b073c1269605186942a65b08b47146e42a461f4c35acfa114c0e793e5049a1794257968b10861e3c38b8c34839f09342f385e5026e073ca40cd1f271652046898e04839f09342f294ad0bce04f409b8bfd08a6073c99394ab14a5073eb08967d1a2209342f294ad0bce04f4a50813717fa4cd422996452d0a0dfc7d384b729ba01ac78482e303de073ab44c7172d11073e2bb85710fda073c086824a9f4f00547d356458f625912b42c24d1085577665e806b103e0a8c37554ad849a17940478e4f0116575c67ec7b307d6210a295c2df2cdd0c8e1f5883e849b191432c824d0c1214fc936860d2c22114c32d832329da2c8c5b887b305be1f6c689844e8647114cb0886450cb20934304853f24da09fc30685ef2cfa195499a862d19fa0aac3d982df06461f6c0118d13054a14ac3f983472cda038419843238c8a19643d983eb06450936126967d0c8a196c32c84532c225774a768b7d161e269491193010886112c090853f295a1d64b4255dd88a65844126967d0caa191499a969b27ca515c98084430896196c32c8a530c8a196429f94ad0eb2344c3738135010e57740b082ff065d) (ReplayFast.packedGroup 6 0x6b401e803f175108a60e79521017d050673280bf839e02fc22482712c220504a2b82290f564fcc3d987b10bda494c9e38ddb008e2ea2114c0bf045218340a09457039e10ec138961110864e649b48f1b180908a60e780bf22a605060e780bf08761124138967d2c2205049f987b30f6217942f68c930ad204f46f78fa68283073c05f84452c2209c40a0860d24da15bc6948c052cfa073c11483eb1c7e43cc98380f9060a50bcb074229aaa63cb407c414184e2073c05f84492c2259f42f285e717fa393c28b8f03027a04dc29990f3260e174460284ab018e011c93d8ae12ce62be41749654817f114c304926d0c1a1b2c13881cf017e344c70291a124461af4b2f40bf839e174436580bf04e258440a087ab0f62376c02384ad0f9620e441f4141839e174422986090c1a1b2c05f82712c220504046967f1bb6213402382290326093e88485ec8453114c93696112cfa17bc3658ddb05c63aec05f82711e5a122400e841f0aea08a42f680c7049e092c0908425068e075c854883513a623a46708317147e1fca0a0c1cf0ba2386c0a092231ca51b2e13886cb2c22073caea8bcd21f61bc4684926d0c1207f40fb86bd2c1e5352365c271039e174452f86cb027a0fb469485ed107e44243e584a294bf324c09f81410bd91b2e13881cf2c2202fc2e886cb0c1a17bcb3e8a5f1bde14cc87984ad094603e40238477180a031c6224def802e53b400a8e9729723e5a694c3ed1085297e2e881ad14be14cc25684a3008e11dc62290f306ce031c07c8118988b49ec2124a5f802e3e9a365c5e50bce2ff409e94a10282005426580432c3614e452f41418a6653d205fd61104e2073c047808b08a618343658141003602fc74b9339180b06b42e88dee82831b2c22986090c1a022c04782711ca6132c21193272c22073c3d9808f08a6182404582710d96394c265860d0282442452b8ddb109b17448c146cb84e233f2212cae116fa59cc57c93552c2509c613886cb01b60c04b08967d039e311422486590cb6004c3d986550c5a1744acc92690bde49b42f084251d160b7c93180c524c21f6c07383470a4a125c7558e551c6208346948b891f562ddc5878b7d15f239241788e7a8d9742c430691bd2cfa09c400c86590cb6004c00d95ff24da31142b785690bde073c22487b30caa18b4b08884d0d9630146f753d197121c5cacf484da7a221345638ae1161e2da4b318b7c909b3efc4268fab17114f4616f8223275a1c4c15284970fb54eb61119351808e092a426c2df0fe626f442693510a4a088c02387db054a092a858c27124fa073a622c2712446073a138c65b0cb2073cb088c45089210ec1388eef00b60054af780430e2e38c404f4271839e3114222843b04e2196c32c86550f66021c17f8f4528ae3994306926d05be498c3ed91bd14b612845d44e65ab32073a718c7ab0e2538be6898d08988b31141384d29909a1fcc5af8b7d0cf2399441a484d937a271465a8975106a2132212c3eb1c5d09c632d8659039e5844212844904e23bbcaf787171ce2027a138c1cf084a584432a82710c1a15bc6944ddba4f62da48588ac69a5346f46944271884a4c040e7843b010e41642e882712bed34a62e88a5b0fff04645d4804706cd09c60e785d10f66196c32c86552cfa58441f59607026e09c469483cb237a538c16f821f0fb60d9c2509236884b196c32c81cf084a587400a849d8086586c2e884a8884b073c21294b10ba2462a212c1cf08a6177c24e931d2c22195430685ef2cfa152c8de84251bb6289c5348ae1161e2da45be8b452ce60bacb5685470a922be417587fe9bb712742f78dda9bdf50041b381189bb72e2c75d85d10aea031c6ed8b6b269e4fc26edd3d10e2e38c224ec24d27591096229926d05be177c2f085ef0f661954b3e81cf2c220fac13394df1bde296c1c587eb05ce376c212839100461f6c24d849d0aea0474063834727e24f445708b7d2ce648b29f8cadb0e022daa9e8c71716de2dcc3ad93d0a7cf5044a0353d196e6567c4e753ad8a5635841128086a653011c909432380d60c8c0a04a2d8cb6196436480150f7a28b2931c02324c54956243917d0025488e2e89600a3df02342628e52a2af4d545c58ae0a2a7515c6b351098a2e107c74b503983f247ba80cc3ed027a466a7cbc5e3027a533c00a8a429c6338c45854c45aa42073a207c40f188a485a7a2d2092c0d38be17e94de9bdf178493694af2bfd376e126852a9b73137426b867899331b143864a079622563457149d196f21a9c5b5484d8cf22d82295c4730849114e5e681ce849b1b0c3628086839f114c0e787a5049a281a229c1cf0f4a36e422986bb0eda539c81387510dd61f6c16082ae88a7584422981cf049a57ec5be87a51b722c3c5b4852b011a294c64c85ef0c1a49b43048ae1275a367c29f89d30fb623a417189eb158d14aeb088453039e0934afd8b7d0f4a36e458789d10bde183493686091b3e14ac262884d0ea62b841298101079a454a295c52b29d927460e7824d13a236e6229824d039e5844aa78dc7090e0c8c68cd17d29d9114e12681cf08a61e94503c84f10751a6e715954e88a709340e787a50d36281c64c84530d761db4a7388bb1dd63d143758751297a54349f382ae99330234529860d24da18246cf907b0a7e1f6c14a829f053a2f4c6dc808488a7)) (q (ReplayFast.packedGroup 6 0x1964316964d0942487c1a39127018234541c3838f2962021c90485e1204e1e0422094c081830fac16482c118fe0302250c541137a26ec4e28c83196a34cc4ba9493028244fc9f085f31506201c33c8e231b72123c3b1869084af02fc024825686cf195402480bf170a18b41b3807b040e12849a389b30912542caf3915b0be6150422f86ad2af237a2250c7b30cb2211c99f82c518150d9e02486550c5a02fc12b81cf06ce2d7c5a28b7116462df4a6494910be63d6c40543678caa012424480bf0092095c1b384259716487a1b3c65906ce128405f81cf0c5a19540248257170a26f44dd8d33084a0502250c69b296112265a0871d162d109632a862d0a8206ec9f043678092269405f81cf009218b432a8257170a30d45c5950b281e456c2508e152921073e1f581cf250d095e59a82079e522cc2024c0bf0caa2e143d9865b0cb218b402486cd0d7235e453f8c332aaa1c346058455041a0d9c12b89ad0d36081c75d842513f240ec5a28ae1105a1b2a212cb3515a62baca0a903b179640421b3c65500921ae432c865b2aaa29fc9ae83670fda362418f85dc809302fc32a8b850c5a01245fb84891af226b427487ff0df22da459f8b6b0a82394421289d306b636c237ccb850ffe0c2437c8b7716be2d145be8b0f0d4e247a37cc3090f66224437c49f9937a26ec65a8d33227e573a37cc6f908aa1c2c35191cf0e4a2afc7f8891f1569224620884550df322445a18b0315da2d1c1a886f8912344fc4ab88bd196a2714728921f06a22bea3ffcb3516022cdc1cc856b06a22baa274c7b307d604fc68a8cd70582482429c87db004613a491d44898cb21954b1284892cca4f5237cc39926c115ae59a8b33165e4d8459b448996d208268238ac08093196c32c86550c5a02fc1b38d79135a1a6c024856b170a1ecc75d82090df22da456d8b3f16b22bcc7df8b930a822dac2448c0b0d4649c237ccff328ca1a9c365c5410912241c6478af884134cec58740499af20b8411193ad0f66012410482d5054a20dc3ec4207970a2c3c9968b0716062b3c10385848d37006c05f83eb027e0c1460586f9254d0d9e32a86592c4a0d9c2eec0350caa02fc2ee865b0cb248dc0d6815d02ca019c0b492b10bd657ac52d45e396121c8c57f456b966a15a659787251571030601a85dd246e06b40ae816502ce4ac4060838889b32cd45998b2f15a62cdc1ab875b269512762a08dfd1a7222e419e913f0d4644f2244c3cf1c8237a43f484551db63574389448783fe0d7c0239090884b1f045608b090446104438684550d4637a41788af284fb59ec58340c18182296a12bc6b92aaa11cc97b41dd83ba2a7c5d5825704f907762328c83207e49340748a9f175622440ee827da0c62f6426c867884530b5ca5342079c2a30fa0e7cbe50bc2309a0a0cb5b165a2c6ca488b3c81e32cb47118b3c817f073c05f8645109e54b205fc22924da02fc3d2860d1b3e41ecab38141039e55340788207010a4f8c18080db018a065c4214207884a03c40e780bf0f4a5844114926d0c1a367c13e907b2ace17bc103967d29da004c71f8dbb2c3648540218cc118f2274c5218ce10fe60d1c1ad95a92a8d109607881cf017e1e94114926d0c1a367c13e907b2ace081caa6967d22fa4954212961b008615bc2b584a881e308a493680bf0f4a18346cf907b2ace081c0a09611039e121c24480851086063472c85d101aa1ffa040c0f10101122605f9611039e05041038229090e59f43d2926d0c1a367c13e907b2ace17bca76801307e6122213ec533098a09f2244d11f232a572cb5392ba890f49b43d2860d1b3e41ecb3e9611090e1a6c8be826f24e61fac02d961b0ea6210c2f18c89071a0b8ca6b824a8453073cacc80bf1776081c0a087a514a6447c71f938f11f600540218c79257659f46dd91952c2253b42f38121187e26f44808229242a49649994229817e2eecb08820702821e9452994ed2cfa36ec88f835707524e3c47d80151402465471f804318f24aec61f89bd11ce0c5406381cf0bce04dc6024207828258440e780bf2a9a1e94b3e808b1b8e09c411485ef0c1a49b46cf81ad0912559cac2826905be55ac3f586bb0bc61f6c0438843079a15a41038e8b24c244ac93d8b0f20ca28c2103c3c50552075c24e82068ad316dc2ca8597092e53ca24ec5d101aa02047bd80e7068e12742508ae1161e27e45be44a1a7a21fca24ecebb137a26ec65a8bc9067e3f9a114c1cf028202fc47d808b045109c6045808f25f21b046194141817e0504138926d0bbe56120a0c1cf028210ec22496110cb6196405f8eef0026005450895ee8913367ca1244538fa20b043a84271839e050421d865b017e08a693e95c12b26021a0a0c65b0cb2584405f87a50282114c306926d145a41c42ef8d9f2ace56143a98eef00b6586c1578295049643fa0a0c65b0cb2073c05f967d1b8e404c92a961d093902fe13880bf028218349368609039e08a421d856f084a5844b3e84490ad212243d593f30f661ec42f69253278e291c745912b259e274c6fe927b14622c3a244c271017e0504306926d0c12073c114843b0ade1094a598271017e0504306926d0c12073c114843b0ade109424493991085122621d8f1b1d2e15bc304926d0c1a06b47618e1b1752498c16f84a10fb510960e782fd272258f480c81f5027e) (q (ReplayFast.packedGroup 6 0x424c4de88e7190601542f88db5178603340d88dca8cb30e545ec465580361b0c38a81dd883e394a024c0bf0cb2196c02481dd1ce24e22235c6b92aa9077632d865900920054b0e8013232a195495d80bf0c5a3bbc0ee87ff1b7653bc8d380bf08d63eb2400c2f31b72249a235c09f0b4200540098043007a2e6c4de89bb138a320c69989751506524433c842708d63fb23ffc0490cb2196c0ee809f1dde465405f86590cb63eb432a92bb0b420054b0e8013127e243431691a717ee447c1a687f3137634cc89f846508c602fc7d685a1234e2fdc88f834d0fe626ec5e482e91822580c9d9969083bb012432c865b1ce1073e2d0854106a236f45cd8db5137a26ec4e28ce1190632d469989751e322a0c40590f90cf2033426b83ab1fd1012602481cf03ba46aa37cc03718751bde7a489108d231b048d441dd817e4e24360865b0cb230ca0e7c0bf0caa2e140e781dd0c5a01246e3807b084b1cb424483670556126c08886cb0076119423184250fe61bdc1ab8690884b26f44dd89c5190632d45e48975198654fc21246cb93f244fc3f9895706a232d420a4111822212d691c8af489372c1c5228a8116162c44a1f8ae7173626f44e289f9190625d4232845f150623b433c886b1b72490a244cb29166e2c045758399282a0d445cd82f117ae26f44dd89c7196a24045e48d3310ea44a41b6836f1f7606dc8738c4e884b483420acafb04af52a466041dd83ba01220e7c0bf0caa2e140248dc70c5a077412b8b5f168a2cd45878b7d0a8217cc66081cf1399095e0248eed08aa07743608a7f1b8e195431680bf04ae27e45ca87f284af07743608a7f0f7a371c05f8b3716022ae41cc835b139e1d643a882c91ac107763de88470829073e6998bc9168a1b0457c8585079e11544a393f7041a405c56340c186a23eea024c659017e1ecc02493892356212c16782c50fee1c4c99f849b1b2d012632a80bf170a012406081cf00f6077412b8367ab9e274c6708b9b15d9095e05f8b0316822fdc56a8b8b15da1fcc1e789bd13761c7c4738bc92c5e011c6e5901105c248aa0eec0490caa02fc0e7807b170a18b40ee836706121094244921f04ae0d443488af115f61ab425a8b0c8d23487c1a88af115f6247c5734489861226f44dd89c513f232d4699897502224594a9f848916ba2c345bc84b5123d122623184651906330c01d8cb50a820aac356890701621224b0b85f31506202c6dc85f31f6623b444483ab10f912265838b612b86256417b8e470bf65392212ca0b151229345968b33265e2cc45808b37040e2e6c5754207873226f44dd8ce1196a24046998f1912b21d8c3b0887d084a241c2c282f905ee081a212c8a70fce1524700825f28550d9e05f81dd009219540e7807b170a18b40a08541084a26f44dd8cb502220d9c5ae8adf13ea2de21b3c6ad140e1a442f9944c83bb012432a80bf039e01ec5c287b3055618b44238bf706ce15045c587f3137607746998a2315422dbc5868adf15ee45941e780e91001077605f862d0f6619545c28049039e01ec4238bf706ce15044de89bb138a25d4a9f84890d5a1a440ee8d33227e118c23285412202320c6618bc90d962b3c9068acc8d971ab4ac6869b8e2e2c22348cad92b1a2c1a244c9bb137a2b7458582eb2b1a5a1c35194e886cf2cb45988ad3187e27144ba8717165e0776814877f0a4a254440c41cf8182122c32a8049017e2e14155862d039e07745348aa516ee2d7c5a28b71166a2df435685f30a821224570836716d2496c4e989d71dca34e44ba8fd1227e19e447684651e7512262f98b71168a2a945348a271b5e274c4eb8d3920ee25d4244913e83bb02fc0e780c1009219545c281dd1682503c5a38dbd15aa0d9c274c717167d077605f81cf07d6030432a8049170a196c31681dd05fa13a41b384a10d22487c1a3927b05c203e40238f772b520944164821f12f20e1c0338327237d1a4625082ab137a26ec4e28cb51a6625d489f93fb0bba119465a8c830e2e2d6498a8e471506202c4768db907562a8a2eed15b295912865988717165d0d9e274865b0cb252c47898eeb1e8a25e20eec0bf039e19540248b850c5a050421280bf0c5a19545c28049039e05042a080c109160aac4de89bb138a320c6998975198644fc8b291012a7e0d9c0ee85f3150619e433d8db909fa14b40bb8bc083bb012432a81cf017e18b45c28141137a320c66189bb1a6644fc2a09101138a25d4a9f836722ca2f24060848b05562de45718b730d5a40fc232846309122bec07480eb18260772244c46308ca0bbc1768a9f10ba23b40d089410be2489a1b3ccb50a822d6c5ae8ad916c2118c5da90e51c521d8c3b082ef05da2f3a0a0ca0b151229345968b33265e2cc45698b3707520d5c61f89cf137a26ec67087630ec2239c6998f1910d221f444e8141116e161417782ed040f118c42e41418fce15246c540c1809202fc32a80c100f6122405f862d0caa01241b38bf7018201ec10383090a82050490f815104ae1c745908aff164a1ab448f425786a22bd20a8cb5b0e3a2c6a0a0c9bd137632d46999563022249040a040c1817e0d9c5fb80490caa2e14155862d04ae03045138a6916be2d145b88b2316fa17cca4889571a7232d44b9880b11da0eac0a840c180921954244825706ce0bf41f580bf17ee19540248b850cb6) (ReplayFast.packedGroup 6 0xe24a5193750bcd129e405880711da0eac519429b8ec2220410c83d70f2a1f3a072c10500920394b1887ab108658e41f740e5817e20e45c280e516522cf4a078b4715da2d0c5cd89bd1b7a32d456a925b180e2cfa072c0490f56210c1f683cd017e20e45c28105179a49cc072829b0d724b749728c07041a2e2c90f89bd13762f246028cb5079a303c98895b0853704143d5804910860fb49398c1305362d7457b8b6717361c9439189bd158a2c84641804708ee14cc253842715050a6e08287ab0092210c1f6927301ca02fc61394a915e636f43928acd15661954044829b29b5309e082804910860fb493984f90a820f341a88b9b17ae26f44dd89c7190632d45e48d3310ea330caa58c270be6496c48f880b23ce36f440383ab0ec221a4551889d019a03a417a9186984f01245ac8e490e4a17bc55f8bfd0caa5372609c049017e2dac8e78723164a011c23b85331c4e129a608ccb5190615047e891b7085a21a4440889d154e0cfc07480cc981f06ec56c4c078d72260a602c20d0d722bec8088ae322aa506cb4b822697ef26f401680cc979b01243d58843079a02fc59b8b3315d626fc5cd89bd137632d45e48bcd165e392439287230bde2ae458a8bfd29ba088493a4bcd8f5602fc35c92e5041a40444c18ad297970a5c13d4bc1a79a58d241cc105009257b441c4bb197163aec8ff483998322fdc4238c23107220ea5c9cb5b160e284635682f106a247fa3e7c703067a118c553446588ca1f3a504c1ff262526ce5ad8af115b21ab44a3c2e923fd051e01d8037028e2942416c88910ba03a450447cf8c5e44fa3dec0c70021195636282212a0d09c6591843116d1095e5968bb116b1041605f810527121f040248c30840f2844583410584ae02fc4168b3516be2df42f98049040e251c1f58b0f1982273447f89d31bfa0e641698b4510760f340458af905e20dbc09085e7020a4e541388f7d1b322dc4afa8b69158e1c6459185c5008e44bc25687cf2ad504162f683eb161e0b3c169808b011e3a5c884865518f21654afa8105020e33c456345dd9e36472212bc207009202fc2ee882d04ae1ef41b38f2d04e23df44d98a5f8942291e2d78a2d96b6281e38b8b5894032c042d78b069367095c3de80bf040e1774416804906ce3cb47be8271022226cc4de8cb50092177441680bf04ae1ef410383671e5a09c408882c50116023c50095a112b21d64ab5938d0fb6281c88e80f31b0128060248271017e1a6c0884793817e2cdc5808aeb17360bc44de8633996a240452d4257817e20b42ee8207011e01241b3867d145a044452386330bba20b405f8049040e0d9c3d98f2d079a28b4047867d1462044416282ab137a26ec65a8bc90f26280412b85dd009228b43d980bf040e20b41b38f2d058a023c33e83cd14620aac0888793137a32d44dd8bc9140224041788a5b87324292500c08b011e2bec178835114011e4e4e2897513762f244de888b196a2c1c5018a4515022c44a1f8b0d15ce391c40386ad06a200b43ac87610ec61f6c434888510fa149445288d90d0219e40d0888901de1e4c282952f0685291e024808f0cfa02fc08889b3017e0124047867d022226f465a8e512b4128c65058a89166e2c045998aeb07322e6c1788351137a26ec5eb89cf12022f243b0876306de413c19f4a2d817e012410385dd105a0d9c3d98f2d058a0b3c047867d0116195478d8e9718f24ce423c92e51af230cc96987eb026a28b44e98ce10fe659b4970834726b24abc1244a2d9ca2558c3918b6a94232d845788b5d16b21d6c96b4367970a0d9a503c08b1f1a021a500c33f01ce31e42cb8a010b8a1212500c01b03b919f605f859f292a4ed42cb84711e35196e23890ae840f012405f857b0cfa081c67e807a893707e44bc442596fa2ddc35685410be62a945348a2716d259cc92d8e8313a60bd41798d39083a247c4468a9f1b29081e2bd867d017e20b45c285dd084a081c3d981110cb61b2c2f9849b222a18ca4fcca830eda1aec60346338fe61c741a38b8b17362e5457480471ae5126e088857b0556280c5228a8115ce126c5cd862f0c6626f44468c831506109c4fc88bb161927e65cd89bd19062a0c2f985410d5a073c83a90e48d9715045838af105e22e6c1a883cf137a47fc87286a31e922d7232dc5410af60aac5548a2b14da2d845888afb05e20d441e7921f137a26ec4e38c8312022f2469988751db20cfc48f91d3042e03a454f86cb0c5e2224441865b115a21f44d6d00d06d5081e2bd8a0b151229345968b31166e2c04a0a8aeb17360e641a8917709121ab410344258cfa17742bd80bf105a2e144d68891084a0444ad0871716122d64579839906a20f3c8bb4891912212d44d9c7170fe60d4457949ad8cfa269605f84a092a30d448bb45dd809233f20e7cb9b138a25d44de8cb519060d440e791ff0c5e18cc17a82f31756217c4058e4708560eaca9c44b5896a17745b949478f66210a493cc4303fa01aa48fc633242119f605f882d0af62e140458049226619f43e082cf058a4b941388891123e2d7c59a8b0f16ee2da45be8af92ce6150435385f31d81247e3f983472d063ddc5ca4891937a26ec65a8e5113a2585a2b5cb3716022bac1cc835117360bc42b589bd0d823d22416c0490f66303a3ffcf4f158d0dae1ca840105020daa32dc883113a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc41e78ed92a96474c19f8219042e2eac07488a9135a431a244cb2d166e12245808aeb282a0e644a840c1817e127400f80e5170a041402492f90f6a1b0404183cd272a39640c6856b06ce3bb43868483041a126c18484a701821fcc1a38b95044258a47a740c1937a26ec65a8bc901821052253c541160e280c5228a81162250fc5738b0917360d444de89bb138e36d46418bc910ea2694541449b9d762e2c3f989bd137632d45e491251bc60cf42f98cc115cd072e0e58226892758643ab86e30e1909960eb9698803f03940828049017e007c1328d190f76131461e8bb90bda393409b813f00d6160c4d74265893653b449283ed092634a200fc0e5020a012405f849d094e09943dd84c5187a2ee42f68e4d026e04fc035801f0b071b1c5f844a781ca012425384c52a3617b43f5813f2061129e25383ed017e127408280e5170a36ec8d38013002e00548ca94ef07da36ec05f89bf173626f46418a83084e0d441e689c710ea474c4dd8bc90a8236d40098015002e24fc019890d1002304445d90c2894f012474c80e489371eec24d883a892704f4a368493010a1d2468a4493892630a224ec0492bf6039224dc4c51772253c408826f0ea5125638f8aba884b1c7c55c4333869a251a12ac20d25c9073e440887d10c620b4074918681cb039457c80bf170a09540728b35009220e45af8b45039e255c5b8846516ee1ab403d898712e223cc5be85f3154a29a4513833315c21094366849513a63b946458427093a3bac37486ed0f02126a24ec0bf0e7a499224ac6ad0be6202c4038e47094e0eac3b083d704321e545ec87031286263c22f852d0e5619e41a78583068510965bb86ad16fa15042f98a69144e2da4212925b0f2a274c4ea8ee5083a265c6458939242e30e2199cdaf05d241dc4e94255809202fc5c2883901ca2d7c5a28b7d16ee2cd42f98bc7079a12541848255161e0e6466089d3139a3b9447f8e2314d2289c57c82f106de0db482a81490152097c7f54255892a012441c8bc7079a02fc5c280e5168a2d7c59a8b7d0be604140e7897111da255c4888b770a820fb457c94ed09f2301c5b4825524b61a9c1a789d3139a22dc5638ee50666322c2c4842704e21154299909684ab2df45bb85410be62a945348a2716d259cc92d86a713a6275420e8ee5132e24e44468c8b23a63f4490b888104aa1cfa24ac0bf170a039459a883916fa2d7c2f98ae11b5e274c7729095168a1504b5788e9299201240e7897111da24444798aa514d2289c3d5884315f24d541e682e9202212741448031005e18bc86341cf96fa02fc59a85f3190632d47118c8b1b5e202c4038cc1018e109c57083910eb259cc58782fd065e07e410094db136103c638f8abe81cb02fc41c8b8501ca03c41b381110282073caf38af7161a444c6b841cf86ce2e140dd8891022205043568541039e52a45738cc1222636f44e989bd159a3b9445c87f323ce0b9c1a38b952836031c0ff92f4839f1f3c5c941bb960250545184141966e2c445bc8a1115f503c607280bf170a20e408280f1141e2a345288b29167a503c5a38aed16862d045cd83510d5a26f44dd89c5138e36f465a802d179225d443a8ad51016391c40382fd07220eac3ac8761110221f44518141257613e43d881bb11120f5c10c80ef068506ee0d08dd7092a1a020a0c13d07da0e22078c0e5017e2e1441c80490282073c0788afb15e252a46de8acd05fa22640dd89bd0fe6506c5ca4899817e461439ec6bf2bd103c605f8b85107203940a081cf0a820d4490f89bd19061cf407885f3150636d421380c70f9e2dbc38f8ac510022b7c0ff86f10f024e42400c5f31d191f3e1a8921f138a25d42f995750a8236d44de8c83198632d44058e471b7a201c1d587611102226c5fb86a3037503c690f89bd196a320c2a08049017e2d744d987cf01e217bc5fe957f29ba52ac0fc8c410dda3c4c2139123272103c617e8049017e03c4645880b100e031c21383910eb20cbc37481f90402536ca5547cf820a012405f91951dbe04f400e86bf03f2528c620473d86a2487c4dd8d33028e2f24366836900922aa45b08b7916e61f3c38f871d159228cc1e688010bde2ff4a6e94ab035e0c0c39e82192022506c571473d8d9a0d4490f89bb1a66051c5548b610e3a200438f8ac90d5a150448f8465137a320c66189c710ea2f244458bab1132234c48d90630ac6485c6d68c0528361cf457186fb202120063568351243e26f46418cc3138a25d44dd8bc91386262c2a08db51916226410c87950e060d0c19e84630b0603a4400489986a2487c4de8c83138e21d48e989bb1a66150448f8465175622645e64c05988e0a142004bcda43e26f48ff802d05d203323e7c105009202fc6dd8edf027a0fb418186bf071e0e242f381c5257d073e25a81cf05371c5c57941cf896a4c7405f8351243e26f44e189bb190632d44c58bc91a66330c0a387cf0e3a1c5c5b38b5915324c5440581cf1c8e201c1d5829a934b474c60847cfab4212d20a0c0bf00922cc459b8aeb06a22e6c4de8cb5134a1c7c38e8ab9162a1f3c2998a33079a2f342f78bfd29ba361c181814128362b4a0a0cb37165a0c241d4917702812f363d880bf1b7a201c5698759198e1f6ca5586bf05c6536a519c7b110851f3e0828049017e26fc7d695531dbe04f46c383032336) (ReplayFast.packedGroup 6 0x122408281bb168601e4586456b8e3e2b1203ccaf705e202fc59985a515422994511801f0c8a589c1e78b9b17ae26f44dd8cb512022f246998cc1225220ec2fd80790f562dba291c607275213660fe8c4283770504244810506ce126c05f801f0c8a06ec5948b0315da0e6417883cf09b20d4448889bd08062e6c0cf85b11afa2c5a26cc01f0c8a18ca0ddc01f0c8a20fc05f801f0c8a200c0dd83cd238e13645738af50d5a2ec42a0801f0c8a3a5c2f685e7084617bc660911313a626f445c921f0e2e0b9c5ca941b15e513662d2854106a22e6c4de89bb138e320c65a8d3310ea35dc880954b09b232d400f86451d2e179c20585ef154e4394ab24511ad122bd20ddcfad037616ac0d48d7d1629126e082849a8913041400f93cd0a2212247b445118a2204141b393cd29fa12d2288c3670282041424d93cd29fa007c05f809f25763eb48d380170026005435685a506a224fc4868b9b23fe26f417482f5190632d472384d911360334711871d0bde28647f644d99c8e13044e78807075617ec44044c18ec21d8c44044b5802e004c00a89aa894f0694203449d966616945a14141803e191408281411ed2105c244c5c1276d05060828489017e126c24e8b7302822d1a24ec367020a12249e68ba68937007c3228ebc8913124c1b3801f09121a2c8b594048927007c322883f0c0a064ca914489803e191475f448591aa24e4ac04379920e353c19e4367803e191408287b310750cee1cc89ce82271f0441d4105909e007a03cc5410b4a47fc35786b1039e01e4adb40498d4e475a00fc049003e02fcb119388820323a465d4083883e120a03dc3cf06920cea00fc1050092007c03d811306f2122408094ed01060d9a080c0bf02021eec2628cbf177647bc09a8e4d0c5658548d14083820a01eca7680830912044c00f80490f4a294c74c8a870909020e244807b16be02fc59a837916fa17cc0898b0f003e041402492f90f6a1b042408479079a020c591817315f216b4660839914a60bc44e989cd1c9a3b946fe88ff28ba0dbc1b6814504a61d443b682710e1a159c10680a92022049c80480cc8913044c00f8049091201ec57c801f020a01eca76836700f6044c58782f100922d7c05f8b3506f22df42f98cc107320f3c4e688ff06de04841274379809257ec0248c1900f6007c082804929da105c611436781ea31e2089c07b020a129c1bc811329ce3462089c379094e007c089836686f3129c03d801f020a124c68c87bb098a32fc0808c3d026e04fc1c08379135d124e03d8b69094e007c082804906ce124c24d8b710e32127224dc049020a007c05f84a706ce0234713849a89272da424984750c510d9e03d8105009202fc1b394ec894f01ec0828049108e2f0224ed0af1645124e240847f29da11ee09e8e9688db1e0c3ed40ff996a24047288a3680f7012400f807b091201ec07f94e7003e03fc236807b0227044c024950125fe130424940ff80f6007c07f87bb098a32fc0808c3d026e04fc1c0808906f3367c5e941138f623cb207fc07b0f62007c02483790b2a31e403d849d18ae03fc08390af0b3e11b405f8f2d1076044c18187ed03920cb42534113817e0224a6e84c10a4617b4297811286f3127405f846d00f6007c082804908ea147c28b847b0a223cb42f285ed1c9a04dc1bf8379092618ac27a87db05ca52543f681c92626129e26c96890969127605f801f08da0124713807b011a041424dc4810f7e2ebc9988493820a012405f808917fa393413d94db26ea3642244ced126d23cb2236c07b00923062072cf2b15d501ee00f8049020a105403d80e51d32065c8be939508da31e4242c1bf090911b603d8049020a007c20a80e522fa02fc97c87b50d820f349ca8cf7292a1e4c9d5849b041a35820dfc0f5239104461af824881cb0124afd807b803e0124082841500f602fc024801f020a105420b80e5107e3cb424481bf0cfa1f1408884710bb9044623681110e2e2dac579931524724e4a244c049003e041420a8bc7082f065c0c9824f18f11056009958e837f007c0828049017e324c0df80e52b1e0d9e09e8edf003a3a5a0dfc3ed2686005c1f940e58092308a060c5ed221201ee07a8ca0803f02fc072801f018201ec3da86c1037e131424941bf81ca007c02480bf018201ec97c9395079a1ed43608b0f168a2cd45af8b85020a53b40cb818d15f20bc40df8b7d1e9217cc4798cc10e1a1c2c4e9820d09063b9476c8e23068e0d3c06387fe837f1b0497c94ed03264e541e687b5161e02fc59a85ed095e10549d58ae115f20bc43608b450a824d541c9895306ce2fb40df4415a75e2da20dfc39311ce0c4c18a8c830d822a945348a271fa227ac56381bf03ce077cadf85ef10fa58cc42e91ed0442359420b436785e223cc6af41bf9906239c7b6855e8183007c0728049093a030408084c50f7602fc8f78bbb0bda393409a8d9f2345030607280c10d7602fc24e801f0e5a2e140248367091206fc0888e99272a160c2b584a7017e10541a38b8b06a2449ca8b458396c22c4457d8351082915ae3d286ca894f2c1c5738b9b137a320c4fc41bf81ca007c06086bb020a1ed43b681be818302fc24e801f01ca1cb40608b8506ce044450384890d3610541a8829a882b15043f989bd1376271c6418cb512022f246998875198610540a38465123e)) (q (ReplayFast.packedGroup 6 0x5ecb2d88451a5e3ef2020d087008209346978b28849b05ec020824d1a5e2d22126d65b009237dc8438041049a123c77289d3100e20d469795ce906b03e46fb9087108a10bc36089828bbb3bb43d1916f0e9d123e07c80490ffa37dc8438041049a167c6978b3f091e211497e843114f62c5a247cecd160509366978b46808303e46fb908702f60124b2d8a7b00822d8459b8b81063e3c2c4a58c7b1f222c444228b54808329ec2bd80f9210e05ec024965b008218cc4df4041acb601240bd87fd0b3e421c126857b0de601044e989cd13ae3b9469c8c7b12ea34147048d0128320afc774827da19615ec89f8a83028e123c1ed8006808303e4b2d804902f61ff42cf908714f6093402088351dda1154766857b16122bfc580932d086234dc7854041809203e46fb908710160e44b2d817b100e15ec17e88450656198406e80d3008210bc77687a31e1e56bc770424d96c63b3413e8b0684231b149eb824d011249ca024ca192d1e28641b08df719023174b2d80f90ba61ac4422943f150e01245c093a7008a4c8422a82108093286464085d301f2596c98a83611bee1ac4422943f150e0bc462e8a4b16c6152455385dd2bce01247284aa7a87e0e6435885ef154e3b4c404862d13a623ec45c86a72bcd2a9e3ac875b02522d72525ca1918ba0d846fb8c810ba6596c3588845287e263ca0780f90bde17cc59c8ee9073218c44ef94a5196a1d645258e50950f52a457d4a4b8252177250cca191a691d265a1875b0e9128de9b2948b010a4e2c9af4a318d8628c2519c2ff183928662e98a18946310648f94a19acb607742f7801f10962aac3584a11803e2d2a2eeceed0d821994755804284233bb44e8896c83bb34bc108884501f229ec0ee427d908a2d2a108d65b01f209f453d821084fb263c8a787032cd209f42a4cb3d0a822cb213ed3a7265a4c944d987e704fa2ca47748b2f07320d3c2a4863113c2277c4f38ed31d9a17746fe890110ea1d6c3b385f9041e313c1b7427da74e4cb44d987e70a8215142f98a8d14a2573ca278ecd069e274c31a86371bfa3f62108d65b01f20d8c6fb821116c62e0459c85f3137d08465039357131e284452c8a95157e2c6c5788b61165a2d6412b8b0707320d3c17882111206244c4f0836d06de100c9d88cd905720502108caf1160e0bc41a78a9514b2285c7728dfd1a7222e42b1827d041e401c92386a9014e084443180eb111928464c786311a0227844ef8d39196a161422a8eed240e39444e8896d1621281e9ab8b47167e505c5948b1725be573a4fcc6311a02318c89f49bf817e2c4c98d8d07198126ce85d801f0e05263e85a94c527d9254e7d28afa92a33e3c5c0442f969a2d543ad8b50863f2c942188b6a83bb2d348268abc81f3254c4c781dd08fe263c0ee841901f234d20eec6b91ffe25444d540f9863e215c4c789bf13661fd49ab884b10a2006c35c8d6d0dd226ac01a87591a261e043e2845501ba33249728227011629ac07c8115033e07743588fbd13f234e4343842f0cf625c44b78cb518f6366c5c08959162527e64b989e10cf6366c5b147038e062caa4dfc43d08e635b44d549b3931e1ae47758a8f088601ac2e98a4e863f263c35c8e250ff226ac20c8d89063e1fb24d8d4c51f7526b6ae48d9693571ae48f88ffe934b023c172446b9ffe1eb4235498f8d723aacad34385876e0e124a9c363224d254671287c5198d10be10686b9003a1064239847d1ada1ba48138abf044e1dfc6898781069e0aacae48b611b2e212c2178cc904f910be5b183db028a0d3c58d8b3d152a296450b88f31bfa320c48989e105b634fc66c8f171f7a2eaca7b8bd9165a40742a0842e928f25fc6fe86df045e0d0a44cc2e91131247e8cd8dd3071106b60b38189035923b669f83db2ba22782463cae515fa38cc5c04899872642246e748919d524fb4414484387b62bba41cc5b922ea3122416cb6d105a421c1b294868fff2db43ff882d8e462dfa3ffcee51672122c05f882d0ffe2d8c6c78acb10725a3c85d48398abe17cc4578b80905b2ce42d68b630fff122c77d8e1c8f9f4e245ab445d95fa2dd41098e7c88b3116422e8bac8f7747b435987688f2b1ad4483479387523fd23a4caed25ae2c0a39fd515099510e60cc8662800f21ac49885412106161461d8007087119a62748b408cc7198c00f86688e7b13d4311472b8e061ac42b047038a822cea365c01d03e2449c6b7801501f211d468746b19c6e2d52357c01b01f11a2e0558155179d047e0718c73023d19f6ae487da823f39e401a80e306c6174c935811e8c8b0b9416082c5070d18ce4228b568c53087446388cb10be01f42a3862f08c216122eed3eb1f2116266cd8d032899160e9c48b048a630ea41ed8daf226a493c4ec44a59bfa44d224dc8552365124e3058b0482ef05e40bb833e89132784670921e882f27841a884a4817f2ce4b2c8b6c80f309c459a401f817e01e49c4801f0c8a588a082c77314961f6203cc01f0c8a01e408295d2882b080437543678a623d0a0ddccc714f101e608294fd00f105060ba909e80f301e41b3801f0c8a53b40828141082e3da20a0c07906ce53b408293cd161e2be41788493017e2cd45a2854116ee126c5b886ad1172274c4818b7d003e19141e78a5a80f30414a7e810506ce007c32280791ed2105c20a40798282) (ReplayFast.packedGroup 6 0x2c4c62b8241137a32d40d5869d0a3a28345da823f0476482c57242418356090262bcb8102d2253465b8240822b1e8c36081150e1925362f7880684831fcc90f859f1672491435041a78ee214ec3eb411598a20b8417187a30d8208fc11d8241022a1dbc50a87510e9e1f5c41086e309c64a3a08acb7f05ae2bf41a8820d022a1e8c5c08c5716262e6c4de89bb11ce2f2462e87711b3e1f4c0d3894d034e0edc885955f1ee21a724a6cafd15ca231c4a68e7c98bb1e8c3608c5c822b1e8c360811518bb1d3c3eb84e3187904562cf8d9f0fa6069c34f86a1033205b408a4c579f62338c4d84c518f462dfc3ec87df0eda14f4623cb6d188b1c8c5934c3d9dda30ee8ae916e8577152c4018b6317720aec98d4c358f5e1eb40094c298d8245ea60ec6c11dc1304e00f8b528823197432f84790822004a607cc7514e5301658182f115d92fde652900697e31dfc6634be781c217344db4bdf83521a62365c4710d9528de1af804703fe506c8938d731b120c0421e95a6936b03d462d40158cbe197400a4977806e00e473e8a40857f209c15f882a92d71aec3ba88190dd2257e2788d5292bb207430d8f1e927f2f9c55e490d8ea62f7c3ee84230a6a132225ad369107a148441f446b811e0fd21fcc5710ae613cc31243f39656372459d409f85fa0ee440d881d18d232f43c58163273e07e4a6c4013807a53b400995470e4a57bc00a809f0d7225aa191c763075e2022019c5fb002f1d8440340158026551c01e871f29d9004e2358017002a004c4da803280b70d5c89a4033807a53b41fc8dbb12ee016c04f879d064626ec63d8cd9138e21d44de890107e6005c00a8013127e00cc8d38351096a257c1788399080605041b744b5807a53b41918ce1002e0054009893f121a00cc1fc8dbb234e0d4489a911f137631ec415862d146e12d41f991952ab24c8c4ae4a37864626ec63d8a3709fe016c04f4a37802e005400989b587b626d21fcc323137631ec1f99195002e00540098a3707f21e3c5f84a3787aa28da1fcc3f3232a0c8c4e38875137631ec01e94ed00b6027c27f84b50ede5a0488f83571df2215430288210fb20e441fc4bf1802e00540098ea9146f36a44af405b864626ec63d8015002e004c021805b2aba1c4a1f9c03d29da26bc5f889bb18f60fcc51b4ba9852a092a51bc017002a004c8fe43f3802e005400983f292ef00f4a7689af18c22fc21f9c62d0c620fca4b5c015002e5732191c03d29da26bc5f8418b9052406c912415f8c5a29ca01ec017002a004c01e8c1d12d500f600a80170026010c01e818b1fda304c8d3866312ee173c94f84a925920fd4222895d24d20c8c0af8a368647005c00a8013007a38fc2b78ba882bf005c00a8013127e243401985e70ae6057c0639339064654f46078dba92ef062c7f685db002a005c0098043007a062c7f68bf71a1d25ae0c58fed002a005c0098043007a304c71f8c510b864e242cd8ecf0ccd11ae60292c88317005c00a801312ee25ac0098015002e010c0c595ef08d654220c5c6cd180a4b244bb91a7002e005400985d31d964aec614885110ae36ec8ca8d4112aa004c00a801712ee174c7658c052592469c01e95470316494488f4c299d0e25de00a80170026469c021805b12ee214442b884b1b764b24a77895d2712028c389848f12be5824ab749779d46005c00a8013185225dc39395469853005400b801300862fde2358bf6984f215c63b4c1d8b723b2a609c5d51ae9304630a8c2e981f447c603c3db06920ba43c94c05803e3be25fbd3891df1290e06f81ab022d28865498615054e28824dbc6150ae526be2cf8015002e004c021803d135e027c4db94ed0e2e1c745fb49b794863fb42cf8015002e004c021803d136e343c4d7809f12ee1c6c4b5ce7912d526de5218fed0b3e005400b8013008600f4255853d232a12a44d78e3f08923b3c9c489b70cce16842cd92ba948726bc04f8017002a004c39093b912d526be2cf8015002e004c021803d1c7e016c3898c052576290c4d787f710ae1f2c8ca84ab0b4e3fb2521c01300b6005471f80170086167c5218c059bce1c425fbd5ef1fda12a425584490a7a26dc2d791949487005400b8013008600f4a758d7514852fc600b801500262e6c4da4bed80ca09bc92b45478a8e1acc48343f387e64aea0eec1dd06c30d840204bcf8aea13c47784bcd92aa2b225e3c36319a52f062de8ce68d971714023835f01ea03cc365804297770d448494bb9967217cc5c04bb1a24a593c5884a07a67e281c962403f81ea03cc637803e935b1c2c973958689df26b4ae487af09dd164e2c981992aa92e9e86f8fb0972703d4963462389e20cbc9cf856f0c452e2e011816f0d8e13c420d94b500d52aae221857700461bba553ca91003e2ab2525c63115fa286600f8aee8b97172c8a54a1194222d8a503c53f00d20b924dfc951106b007c217465980ca189a247c363008334bc0204257872e1962126c39522fd010607c965b00921ff40bd8df7210e01041268257091e531c59c448f82f609346fb965b00824c8407c80490ffa421c12b859f061229ec4df93170c6e18d43189577151a2944ae78b03140e10c44e989cd07aa0e643f385451dca31ec47f8ea906de0db42b3814905723f0a12bc59f16c22cb4ae189d31dca34bc59e8c8b14f6095a126c041210e))) (q (q (ReplayFast.packedGroup 6 0x176caf14c8fa682167c6468431191e1c6c6e04c8f8bb62ada3fcc2e70c8a3aea108c49f0f0e05a43e48bc502c621443fc8e0f05ca57243f586c31cae0842632d0dd15b519864288cd482d322bc0b4447d907a066c41d43078026198c3d98c3082d3090c0b48d511e110c1638c8b1885a32c4c1758ae482d3257c428849f178a05a40b187871bc22f94121876f1b1a1fdc2cf87f90b8e3f840838703060e1fac17382d128f60c148f9808108aa11f499f878f0f5630d47de8661033a0f3470e8edd18ca4262183c3070d861fb2183c7ed0d8a395c04042d18fd60c1c64790010e160b4419a495f90a23522347c3e126cd127e4288819103605bc3fb849f00d60a7c3f0868f0bb6578224fc85102de01a430c861d09da39b43108e250785090e428877f093e1fe440c881b02de0a7c03584f109da1bc41218e6c8c7f257c40c449f8efe21443f087f71032206c347967902de5784035849f0c7d35c616882c30fb135962e1847920a614843834d5f958a1d6c5604d5d88861bba6a9c5d70d41329617f8ca49a9f0d7ca8f473d903a1cf440d4d3796da007c5a64d3595aa2b5c318801f15c934a606e8ffc9a33007435f96969a2b11043774d0f888201aa67fc6b903fe331c65e88132a3d33f617f83010101188e311881e81af035c0404cf18f161052673cda31cd9194624b930c8c9f193c3284cc98d7240b47f089ab089a11f49ae4cc38a42198a652c2fd060248cc20d80808ca3194400941d1a97e4a9c0e88c93860a0202647c483256a33fa644c51d0332004a06cc6e50aed01ee589807b0fee0c2442b80fa80f71aec2a58c890dd21bac225844303fa07cc035808101b215cc2f7861f00f62e02644cf2118ff2d5c63cc60d287131de5b68e7906121aec8a08d2b205a0c14221808098d359dc8164c63aa0e1c44800935d27fd1e9e3d387a90025315e2e485bd136511ae046846a987b0bf41c6482d905a1ffa61dc71716e92ff67ea8d3e97db20ec41e8f050dff066c009445d81be05bc2b9411f89025334950407b9672174c08f8ae5149e112457e82e902d205b436683a9069236bc4e989d911d237f443a8cbb1cf22b2c01a81d9022e039c22e86f32cee2c4c4c786ff00f5188642288af0c41064e1c6838703260fd25d4c8451655299e32f80129453036404048fb91f62ff40404a1d96ea2bf45658f011625253e13b9590929b1aeca73876d277638ac3a7875100264c2c70c8bfd129e05b482443e38f3a0f8c414480183de2ea4a0147b988e610ec25142d5a9862df2112c013044a09cc3dc82d48fa71b0c23f87578b2a1924383c5990b26165237bd2452571133628c84cc8d3b1bac3748201089601aa0d3c6b901110456152820481135334aaa4087900e2e02042c6b9240502060428089010e004a021c6c116fe1e8c08a80810eb21db43b78b6d1702010c58985dd034e26f465a89588bbb0d4457e404381021dbc5c0876d16da367c3b88759022a2bf43d186c116fe08ac1a881a7137a32d45ab8137008617743ab827510120ea4572953d0dee0fd22eec76f17021d645b1876d0d821e8c5b68b7f06a2069c4de8cb516ae26ec5e48d9f028a2ab4517874726122b941748a1d23223d5c2fb8706808702046cf876f0eb204543b686c10f462db457e8b7f06a2069c4de8cb516ae04dc4e3887511ce1dc402187d30fbe1a743a38f9f0bba131c9848223297e2b949a8839105d23cd234ecb8116ae1d5c13a880907522b94a9e83f50d3a023499f47d38102367c3b78b810eb204543b686c10f462db457e8b7f06a2069c4de8cb516ae04dc3b8804305c21f4c2ee880907522b94a9e94290def066c2f645dd8d821e8c3b68b6d0ede069c4e38875137a32d45c08d9f0eb21d1c5ab84c5098e04dc984801315ca0ea450e84010bde0f342f38efd1a2a195c53341a796fe1fcc3918c3d222102060218afd0f461b045bf87d70fb20b5c1a881a71702177404084e30e9d177657e8b13131e0bc437b8fb081031e8c02187d905c601ac0d38b8115fa2dfc1a882e105ae1f5c08a8b630d821d443a7850f1f3e004c67b812f22222e6c4de89c710ea1a742ee8389076e05ac0b78ae510022ce42e880810af238645c345dd8d821e8c3a78751060a38642ee469d879a065c0c6840107522b941af80dd1e9d069e3d180430fb20b8c3eb86c10ea21d3c271806b18521c2c371962122dd010e3d186c1034e1dbc3a8874f14fe30a438595150442004c021894d00d21a724a6c1a70ede1b043d187510e9e30a4385822114fe54540098043041a2bf45bf8351022a01ac1718bed0fb62c4c88e82f11db233dc76d911123ed010e20f804300ce0194096916f0dc6184451485e7060a3dc20d3c859022b1e8c08a81a7129a1dc429d87da929b2dfc08a8855034e2bf41a88b810f461b0453f8c570eb21db43b98b6d187649144a68b3913a6338490f8723169230f667b8b269877069c3608a7f18ae1dcc6cf87a30e1630ec61e8012987730ec5ab8c5d826217aa62bc7a30fb61a4c34685350026294c2eec6c10bb931462cf85a516724914a1c4c3da85a2d5a0d3c7d105c61e8c36081a70d3b4c2c5ab41a785c61e8c3608067034e30f43a74241841a30a20d3c2e100263e0c5ab411595fa1e8c3608b7f18a20b5c17182e106a2069c0358115002635a429a8b490fae1d643b78b81174e) (ReplayFast.packedGroup 6 0x1242c1848f289938663168df498e7031c63945bf9cf22ad4afe8acf15ce174c0248a03150229140818b110a623b3c58940498b7e2c042e98ae702062c44582801f162616fc580858300922b3c2f78a03150229142b980c7180d32a606f85769743174c2b845bf8a9616fc3368103287d257631b92948b7f2c1cb2d8acf160e280c5408a4512ba2c0c2df8ca9245e2c4c5888b0519d2039c573898f0692574489a495d8bb2257457f85a30a8215ec567858314062a045229137162217f42fd8b05003e2c4c573898f1d7638641a48ee7226a08f410681b10d4623a46fe8d390e1a4004926878f0816073c414901b051125762ea913716222c1400f8b13159e160c5018a81148a2b9c4c78ebb0692301c2529135047a155410688b903ae1a8c386878f1052494455a83651741160e2c1895d156a2c2c70d929f2be5386e70d8acf178e25749bb4e1b82062c44585895d156a2b9c1098e1996262b9c5018a81148a263c2524e158d7a020241cc8390ae9285631889e121363724444495d960a24361b290872711186eafe93888c33007c3b787a5185e186c50a8619121a2572707d0b91e6e44e2705c5a51605382624085949bef142c1598888924333f41974437886e24842964def8c9a03d45e04de7818e18826f1d21f137a32d42fd8cd509be201a6edce47006621f41238817105137261ef8f149b8f18dc05b867a9b830bbc06483169b77193c41f44b59d7e1eac65c84b508fa192c327878700fe3bfc36187130a7a4ad26cacd9500d536c62db918a9b2b381406a412d825a1882402c5cd0ae6184e87080d4899b16d423f90e1100a165430984cc89231234248855e9b233f1c81144a586921292022c823008935d69b68cec8f77200c6ba400180021eea395c54b0e55363e17495da983b200c72849f98b4227e2345c0250d1522661a488989463007451844658b421192229c2c708a521ce09c8e0a83ab0bfc0ea47b58f46307224dc61509350e1617e838482873a4c64940db8f6a21ca040c0db010104ce0998080825b04b4040413982720202068c0d10101035606a808081a7034c040413f827e0202061c0c3010102ee05d8080814b0294040401b8036050a00cc0190285362e5618729163d358e38f8abc98ef067c34c461781be185c6b1407b98ee01ea6c3d0031701081e1038acc807b3edc2ca4015802a4efc01e4d81825e51b20eac1f903a935e67558a63010135d64ac943e9acb2ee45b14d5581f62b9a6a8c78f04a904d609a808099db15042d28ced243d01ee03d8ae49a93324c6954d0b8a8216946664cfb8bf6271c43a8ce12aa2222481a8e2c99ab16942a08d55243d324e1818c92999310f4b28409d80261edc04e4c8f8fce16bc2b04a4b869e292a252c4a520212ebe1a782e9175d2f8e64783bb17c6378440c4c8f903a187c78f4c658afe5292619c57f10552ebe0f2823c97471fdc75186b91fc2174c6a48cc9203e318a525c3a905d239fa4d5d0b319aa03ce07992b692af342c189423da26a0ea47b2411f847a047c9de847f0e0d218600e847f13551e1e0cd8c328e9303848ed465596b6433c5b1462b9a3e393c28780472ce1120e61a8712840f0f6c572413b95e2292c57640ff9cf2028a062cae512a22ed2051c3651e7e4e2464780a3011e088c38687130d865a3c24140a382764e2400f80a30206004c77d83611d76031431694cd0ca61a8c4308d9b13c2277c45c8cb51ca24e9a062c01f01464e2409d80131df60d8475d8655131e323c0818e27175e02044ab86a30fd65a3c07f81210bda179c12784b70bde1c4c315820d02da2e8c06289e101ce37f445c8345264903fe430898f040e03fc4ef87490f0d255e00f8d690e1651f49ab84550242255a09dc36523d6007c9c4892f0146040c1b08861027618b46cd89df196a3944ad889d116224e9c4b64ba390c23aec4c793df0f0e366c35393211ca25ab44e993250a9237f48088d3492af21844c7820701fe255c4ef95570e93366c6808749264104ee046813b18ca3b245d14c8fa712007c05181030f1e3bec1b08c35191e24be2e380f5125d323e430889113be32d47288c8e99ab359467b413b8036023409d4c8f93a22cdc5888e6315c50c063f582ff0601319636186c501010c9e0b582a3064e0f0a089c83f19f6044c612c3ed0025308e9458de10f164702298c2e906aa14c260bc3ab1015302e32e8c16936f4e24595430186024b4c8f9495fa7ba2ce2486c299053e2432457cd930c2a392c4db48518d4e2d423fcc7271565040e42887f70bb6040a24fc08d01161f0a121cabd02d31c6c5a7410390a21fdc45781692376090c08185d90b8e38741218851096a0c1c23e87ab1e11040e42887f70b8e257c4288169103a4a5c457849f0ede090c3fc88230fee2f140b091bb0f0a1764aa48ebb1846040c60588b715a22bfc7ef8ab68207040c3814c2398ca1a9c0018b0c9817241c4ef87270cc1257e411885102d246ec4c747f990a23a1a3e4c3d516091e1e5ac8d01167d198655f8d011575188606280808207040c2f585e70a32132c3618ec88423302c3278c2282d3127c3c3876f048621446c68de102d21f241088c25107a20ec23e82c50cc60b9431084b4842322bc121849f0ede1e1c6c68be50cc237840b4802310a208444af85ef0ff21fdc7de931d0e06241c4ab859f191e)) (q (ReplayFast.packedGroup 6 0x47406981a903e235bc4d74d5f90060d444a9491990062e6c4a947f18efa38c4051927b0fe21fcc1a383571c4a174448c47f18fe2028c079871726562a645b3871f24f6208c3f788031abe21643b188230efa38c407980a31ab23aac3ac880312a652746ec864913ce2f6443a88dd1b7e399416b9225080e4a4c7124dbf8efa38c43ac82ab05c235c416e8f77244a0d7c7124d5f8fe203cc38b80a324f6300e3be8e310cda152c0238a67269e2d9c3b180a326562a646ac8eab293a39143248cb094cf03841af95a925652466745804701c249acad491db248a511a3bec0a31006122c48c877d2ce526d61ef923c802b212ca468c0b002924664018e130916028c78448c58e36357a32ec65d14cd20ee92291b2906b14f43f040f39cc6028e41d880301e659cc72a80ff1abe028c3d5895112a620d49288e249077200c05187ab12a21e3ca4e8828906b200c079848f2ce51c2609f86208147200c079967301461c2442b8e4b106a2544a4e89531cf2421c6af83631c4a03ec92880491a8220ac724842f0c5a44ec950947b027e093a051c80301e659cc384885701451c2640180f32ce61c2474380a28e13200c07996730e1201246138e568e13200c07996730e1245c47254709900603ccb398e59091e3892089c84b0226144c5f640f3900603cc4df44f9909e3c1410ec64f107503ce4da8e4b1006254c1a88759293a08745eb8b9b01e638c429e84f91c92169471f86490f1e1f6c16b91d91226243c6fe8c7b1a7e15fc2178ddf2a223892324c3ad105239144f38153123113e676084790f5a19244d6421da93a300c4f089e719c221d40798e31043a01dc4da8e4b0a7a3564401895306a2552c7558dad17b222cc3ac81a5080e4b4416b82d91c4a1f6c6af835f10b61c247bb40f39006254c5cd859f0e4616ac3948e491abe022401f80f2843b13e40b98c351ab25274401895306a2300c4f388752a963aac6d68bd9116621f446289e11bfa26d472586f30eb214f43ed82d7080e3ec420095bd02ee3b241c88e3b05ce0bcc106821d24ee08ac00982df0c8913e66ac949d1006254c1a88c0313ce21d4aa58eab1b5a2f6446e88b313c233845cd89b51c961d6472984f91c0638c47608e490b4a38fc0d292d11b7e3892760c53d08f208dc3268c3500261f6c16187129c071ca40d28ca185ba101a601d49d1d563364601806d00de394a601d49d1006254c1a88ca11736300c4e388751b593286a4e880312a634fc3168cd9136a392c1a88eab1942394c6e480b7030a39242178d8f046e389471885b11c7e18049784ca1a93a20a440189531a7e18b44da8e4b1ab20aac0398799057a12947128ca11c6208dc72485a51c7e36fea88842e994326d4725848b1c0616ac9a989af1b7e3922601ceab136a35645ec88b31006254ca4e882906a22e6c4e38875180601dc15984a69807200c4a98b9b13762f2469f862d293a33644da8e4b06a21bcc6ac8eab1ca637240c283e91c9238ec1798c03046e38c2601c87d118a1ca410e49b59006254c1a88eab136a2e6c4dd8c7b17923284601883512a252746a08f611a7e2f5c4148cd91c9218b472982ab057a004c71d84811da932864018953136a2e6c4dd8c7b0cda0d4476089be9807200c4a989b51d86392407a808d173626ec63d8c0312a234fc217862d194211fc23d4c038f56300a761cb9b137631ec4018d41137d26d62d485af0b663b0c7248e3f1c6226d461a4e038b3e16ac724864d1c053b0e2d485af0b66392471f91cb1c613b0640189531d920bc41f08e4b0de61fcc4de89bb196a2f248e28cd910563aac31b8e53009643547618ec09d932c34761c75b16113b065328daa9d571d943b08b669d27147428b85e49d07192432680129cff16a47bc4e7b986a01fc3894e718cae194c009477dad121df2732c7d91f0e1f0a72cc803085e3964184866d003e03ea731cb650eb62dba72cc8031c2703fc2174835900620d26adce131ab5028e051842e9c4f1fbc4018e5906ca389a72ccd5f100659cc5b289531cb2084c1b18e25137e200c4a98a9914362974a4e84a49cb3200cb398e27a10e389a051c01f2712077442280a301f6012272bc845085d3956401842e8f2b0bcc3ca40f39006254c079968f1ca903ce40180f32d1e59ca079c08908f238c423f84810eb2165c07985b10b6638fc5ac864d186a004c63782e101aa1f64342857281e718b440187f3137631eca4b89be811316642ca80f501e6022272ac3512ce500fe23f8481007d392e7258b589ca739445b3876717b539463b1875b1545392e3ad8b5c830718ec0c14e4996861d6c59f4e3f96661d6c5974e3196421d6c58e49b98d6226e2713d389085d38969518ada9c3714cc3eb419193a6338400dc7f316a5006600d81910031006ea208191003538262d28b9a9b7f16d47044c118f063422525c855182116fe1a682e907d1160e1ed805a84fb075c4ab40498092160c5018a81148a040c588827d0b7e03e45678ecf16262b9c4aa8531156916fe2c185bf091e2b3a2dfcae7161209f40818b110092292c4aa8ab484fb176c2cf81031622160c2df8b0100921bcc5408aff0bb2171c5838b03265a389458486b91746386c42589d3139a275c6df8b131dca34e44ba8d01199a18c41ee827c9c4b2c1c0818b110b7e2c042188a831dca274c70dc1031622) (ReplayFast.packedGroup 6 0x49b459c9093137a320c65a8f030dd61ba466381f9084e4c6c4e091f308f236725ffc6b92752181c5ff478b97ca1e2c8d04f038eb2201a777cc9307191366936860d09b13ba600f8b8116fe2ce490c8b629dc307f468986f09dbf1e2c65e86f09a3b007c68e8ed995ca0d2457e4ed5803e1ba42138ec913a63b94b47931a9da301ec565835916fd34761a3801f1a3a3b440ff807b15962dfc1a98afc9da34bd495f83309a3b05b476881f9040201ac27a84f11a3a1ba2768c16d068e3b4419487eb18853b4601186eb12f31af435f80d28f1713c421385ef003e18143058b63167225e43f586b90dca02f45bf85af1a8e2b943c58b49286233526a3cf6f06520cbc1a380c71a8e1fca3c5c605003e182c4bc86b9017a2dfc5b18b390b5e109c2f783090f16159c64189bd28621fca3c5c97917ca1e2c702860b018e3b424bccbe5003e182c59c860516c6264c678807b15962b945bf83590b5e1fcc4de8c830612007c5b18b7f0c162ce42d78be50f1638142f784270abe159c4d980c71da2264c4bc936a9da31fac35e8d9d2b8a171431085e10b2d25e600f860b167217bc2138b6316fe16bc2b380c70abe26cc5f2878b1c0a25e43f586bd1da125e65f283bb003e2dfc3c586eb13260a5c5658979071a324c38f841924922dd24bcc01f16fe264c5658be50f16381409f843d20fd25469c590590bd51c3e00f866d1daa2b945c08bb9196a201c3ac895112f21afc3874979908a007c42c89790d7a04fc6008e4d29b125e66638eeb1cda368c4bc4ed5803e2e044228b7f167216bc5dc8dbc9da304fc765d5c50c41387681b86630bc93756382941b224e347635e80d2998b188c6884c098fd60b9c6044c5d82de05ac62e84c70c413286300813d2a4531ce151816b00d5314e09f85eb2b5a30025e3c537088e12b2264cce31de90d2e78585a1084e19e468e913e825b03dc09640c58d7642e43ba96930dd22e1c223843d011e0abc264407b80f60d2c5728bc7018a0d2c57280f90f9d0d2e0818b81018a01ec1a58afd05d2314c4d98b57039a4e221a5c103170231cc57e40c595962db4883834b15ca040c5c08acb16da079465080c513a623a453b8afc994301ec77684730d8245c41a5936b18ff324c3f6434b94f601ea08fd55b19f901ee5938acb0e4e45c457e811f2bfa2b94565834b02064dac5c082e90ba62db41d4807b18fe328459386b9221931fe63f8d1299432e0437586e903ae110c22589570bde2d5c9808c79027e07de0fb806a80f7047cafe85d300f5047e8b881030f9e07745c08d6515ca0ea46ea811f164e45c477287ff26361ae4213902b18c520b60708cc4823f047c319c1031701047e3198b392bfa45c49b594750c662ce4afe8ae50b8e2c9c41686b9023e2d5a416c3a90b8e2db441689d3138237cc6508b7a8c67152c3198acb22e2152c57e834f020638746b28b81009233044e98dfd143a1ae44308d2f18824b545724ec99b5e2b9203dcae500f62db228dc0d50ae513263a887550a361322761c06909ea39b2760c08f011619aa629c5db18a6176c7678ec114f62b92760cecf16c6040c3fb834907523b0445d8d230892075c5dc89569d830ea41a48b6302062dec6398bb91016255c4e981d71dca22e435186ad0dd61bb45ba87c5084e33e498d4c7398e617bc8694c7398e6467a755c5cf25b5398e35c8cc69cb3174c93480d5022d395e47f897a9cab298454e8a1f15ea51c45d74e538d821a443d18d691ce2294c0094e4b8f461d42724c6cd0fde3e8438b804316e9300660092a70bce17ac28c8012980304f4600421f811e087c9a24e3f875e415c8cc418b86aa0b641ee8799031538c635f86bd1c49389e2248e2581aa15d2662caab040233142ba832b088633f2555c32d15560cc270ac0cf000a5ac26aed02d0dda1ba40e187c50e19306e6498e3c95571fac5558cfc90232044311cde1077e188a408c811197a038c1e085770dce110c4904811983620443748c238d7e385260dc5771023112caa246238c3e378465e82010c460cbc3f58d5d19f9188e6f082010c3e32f42b78c1a81b3308c17e80d91bc2182c40882010c460cbc60dc6ef2a66385206cc2fd1a2e32f43c480e3272203643f641cd88f21ae438891f3039a306a0d3d0b30b8a03d40d385949c2727046494e038e3e2ac26dfc64f118935be07d88450091357e95482211001356617483db228e2ed2650c6c1277930968108c62918b309441f47f981e6174c5798af70d4e421c1a3836506c62acc56683a9176a07944e9897f11d21b7c18d8427018e15d23becae9210e0d943fc40f3900626fcb3980f30146389c3be8e31278a23124dfc8030fe226fa601c40905ae1f724d7c65d21e606fc009474986be1d223f8c0a324f6357c3f8495387be3d7a3f8c0f30fe226ec63d8dcd1386262c4de888b01464c746ac8eab0e2e2d9c54c932b0ec613fc79e8ea907be254c43e8e5323122344282952f19c9254e7558d5901e61c5c5b3876314ba2a643f889bb18f637344de8cb51e7a54dc7258e47180638fa48cc0b719411fc6051927b0fe238fc48c80f301464c746ac88030e2e297454c89af06be254c7128ee70aa2301a4d7c7f10efa38c471f89190b5e392c2d28e4910b61b2c71287f11c7e24642d28e490b3e028c98e880321de254a365c47108ea011c2cf86cb0236)))) (q (q (q (ReplayFast.packedGroup 6 0x140d983e506d902d60568cb51d6a0a441cf880b09c207b4013888511b222044608869115a240417581eb1be60adc05a812700ee05fc46142bb9eba0bac0f680ad004e32d41cf880b1d6a138413e8907052219b447389630629033e0568cb51d6a0a441cf880b09c2009c0f688e705d628d41ac83151eba43a44b18372815b239c175839f063200940f68901196a3ad440584e102ae033c36680ad057621a487488ad120e1ccc49f4373996a3ad448082eb120e0f54399951285770bac65a81b5060e240489482bb07aa2dfa15dc8e71b9502b647382eb073e0c6465a880b02ae3ad40f689010aaa02b415d828722520dcc0bf900a857702b42aa815709c2009487e40cf91ce0bac1cf8319196a202c0ab80250576155405680cf196a0e7c4058eb509c206d40f6890105d6225c44e88a710d24644143912916da0f961b983e5024d0aee1758cb51d6a03cc39688e7073e0c645e8830706120aec9e18b68857732d41cf880b02ae3ad4270802503da24041759191231e21a444288ad113a236470a82b7196a38a41cf880b1d6a240417585550192241c093817f2a264ccc15d88f49187458ca8941b5803e0c1c5a988c3196a0e7c4058eb509c207b448088e705d60d5c6e5890718e20c547ae8e3f21b206d444090e90d661ccc1b68373079e02a484248c3996a0e7c4058eb509c2230c336801f060e07b447382eb16a60d5c6e58c71062a3d7414889638aaa32c246bca69144e2eb2461c01f060e2d4c1ab801f11ae32d45a58f6714260e7c4058eb509c207b44738c4d052221f445388851186075c1838b53169a1d64480959720de41140f548d7803e0c1c4738cb516a63ad436c8dca860f235c4b18cb51d6a03cc48085230eb20e7c40585ef060d09f614892c304f90c1e8a6884b253e34343d2883d079a066ca8982530ea6577c28c91df060d235e46b83a316ad148e46b83a316ae235c65a8803229a148a46bc9630746007c03d88d712aa007c03d80ff0d2202fc3d18eed1d264b2481b8a530bb6131c9a448d7874602fc473839f05d6235c9c44963936e007c1d189631d1a200c2e985d91ac926de65a8daf0746258c5ab914d1006174c3584787a99a1e1a4b1c8e7196a0e7c40182eb0fee1ff41a38eb51016313418a87590bde075c06386eb0d7215cc9c488570d6124fe1b6837302fe41ca291c6b11b5d0e8e4808cb5176a0f543ac951304a60e8c36680f30a461c3c4db8cb505d636bc2f788e7073e235e2e987fd0ae60d1c7a94523996a152c4fa852327121c3e3608e4a8a47239c49f8efb16950e8e65a8daf12020f54999814d176a13843ac82eb225207b4473839f074631c46268315110a075c4d087690e5a03cc83785230a9615549c49373169d148e65a8bb505d624041ea91291b5e13840f69333029a239c1d18c71110a3134a8988c3036607ac115805712c6136665a8daf12020f54999814d176a1384001866d0bfd0e8e65a8daf07460d241a3908715d50e8e1a488030a96398477d8a86857701dc09341ed954e07b454482bb154a026404b8cb5073e0f546d784050bde243c63d83a3018e226453e43a39de22a346808a950b962a4215dc04f009601bc038804d00da0aec55188e7196a3ad41d186d918990aee0f68a8900e201bc036804f009601344738cb5073e0bac1b48a911d6a202c3ac85ef09b215dc1ab8449189a2a140eb82bb0dd51366063831903ae1bac37886bb28ad0aee35c871d152d07b665a8daf0be62a540f69171154907b6473839f05d607b42aa84d883db07b4175839f11ce0aec06484d9862a0e8e1a68a7c85770bac4838cb51d6a01bc036804b12020aec45588d5024e23d49f442bb85d6241c02688e71182372c13ec6d522c107b665a8aa71d6a01bc036804b1202239c1cf82eb06b20f5418a9513266603242aa8127120e22b446b88f48383007c52a40bf803e01ec0e08103170207b459c938903ba255457285d90bb6171c05f82ba83db007c73c807a8383007c13e8b7503822e043058be50c223b7c9c481fd13262dfa0e0c27d003e0704486807a8383007c26c86bf0d7a09f45ba8d1d16fe07043f9859f0e3a2c9c0f68b632126389c59c41ed8b3e007c3008b39243e2d24ae28ce8838326ec4e189bd196a007c2f7827d16ea136435d8b7b10062dfc3f586a315fa1b345178a71154e201c40587630ec20e4429193a924da2d8c59c8ee90e1e2c4c17883a3120e130443e854311824bec12f821703821c7c0f64523996a17bc26c880b07221afc35e87eb196a148c100878b81a60cba291c5ef003e3b2226cc01f04fa2dd468e85ef09b22dfc2918ae51dd64ea49368b631672424c4de8cb51e06331c4c944d9803e01ec26c93888a47007c184880304fa34742f7878b16724e245bf8b8316c6007c13e8b750a46264e38f8aca8f17007c13e8b7524da304426c947284fb007c57e8d1d0bde1ae44c98b7f17fe2d8c3c58b811e122b945c182e907522ce4306827d18852e0e5728b8317012ffe00f86011672181457e899316fe2ffc57293a91a3a17bc00f8b810d7246842138cd5169236f432082370b622c9a4c9c6b9003e01ec291801f00f61ae44c98b8101f22b941d482e91a3a17bc78a84d912aa255c2ed8ed503ae31043e28d891e33106452b4f15803e3a8c03d4f09803e2dfc5ff8b630d7234742f78b811dd6) (ReplayFast.packedGroup 6 0x25c1ed8406819f033c542807100de01b4027804b009a080c0678a850e3a2a7435c92e51ac21e3c108420b8c4615dc22584431ede2482067c0cf153a082c54a8239151a317c97186c50d8630d407b90b2847316a411c421d8c7e3fda108c21d1559082e00a8a75019e2a7453e92770a7a082c556821118de30d400992e525c60b8454687db07b610542d2804726a22a2453394528423005453a80cf153a30a41058aad14fa084442a8aa9043a19d43c7891312224b9438692e319c232d44df87eb151a38245da8a89008229e2108c01514ea033c54e820b155a08443c7821c8cff039c5e0421d94fa026c1ed954b203620a2108c01514ea033c54e820b155a14f46148a7d25ca1f7c3eb82a107b6363420a859f03521a82105c53d109e1eac77f821c819f06ec54a8aa714fa026c038806f00da013c025804d07b6552c489890f19c231ec8498dd915122a84067820a837729f404d853d03762aa442a8211155a0f6caa5890f0e2e31ec54c8dd912d62a82108c01514ea14f40dd8aa910aa026c038806f00da013c025804d10460844b408eff09f20f341f78a790c9e2a0430c954b031a2f6c4878df10d5a315cac641bb8136005453a8675122624444878dfd19c232d463d87f30b3e06ec556884f1dfe13e43278a811bd61a5a0ddc717153229f400a8a7507b637644148aa10df61db435d9011037513e642784f91e0a1ec46df467594fa026c04c8097080e3ec41e683db15022ab44278f051b7513666118576882b026c04c809722621fca1f2c13300d508e611c8353813641b211cc631154d082e38b8aa284071c8c551409b86a229f2020c0e110da07ec959401580da01bc02680710096013c0208a97002a1c7c55240158f9e00541a78a7c812b4e245484015840629e4036806f009a01c4025804f00822a5c04a8d432a960e441cc83cd15020bf453e83db155a00548a6884b107e20f47b88cc2812b01b4037804d00e2012c0278041152e026404a8913121e245c4668c7b12ea1c8438d8a8515323a8404d8ecf155a082c0eb8a7d042608e2105c06d00de0134038804b009e010454b8d2317b6376453e409b952a200c04b809b0b3e10542e78681003e1ac2101c06d00de0134038804b009e010454b82030e362a8a101c3a906aa350c4888cb5100601b4037804d00e2012c0278041152e36bc10187211509080e2f78ea121a64e24358404180e201bc036804f009601341058bdb07ca0b9c020835314f2080c552810315520ea43598d430cea244c0eb8f6484070d4c53c804109b2080c3ff906f15521d641d4806084070d4c53c804107ca0b9c0eb820315520ea46758d4284070d4c11583e5038e080c15184d90fd640b437380410c7e308442a8aad152a03ec33f8a811c262a3226cc04d00e2013c037804b00da136247ac4431989233e21d857086a7123c55283e504561ca408f8a8480830d5453c8353154a0d1c020435386a629f21f2c04d00e2013c037804b00da38f455183e504160134027806d00de01c40258e3d17b6040c5548e5102062aa424786b314f119fe04b809b0b5218c433f8cef0fe5230e2e892da914f37bc61a8cf88fff0134038804f00de012c0368e5f09b11f3e0818aa88e67211454846b387520d54030c0611a8519d6038806f00da013c025875920de394226cc725154510562cf8a95155a506431885c71519082e360820b154a0d6c20a8a990eda1ca454282bb1a122a34544921f138e2a9c43a954b07b629f220ac3e50417123c10584151a422a6220aca79082a2aa4614820d09b20ea4467891506aa350a26cc1e5013202541aa823884171b0411589c909b2082c1528e4a8c671db438744d98456272445d86e70e1d105620a8a990d821dd437484d919e2329471e40c5a17218cc67887750dd25a4c06284e526fa3784aa246338cea549a26cc22b082a2a64360877521722724725441582060f963928aa486e710ec2ba43599c7249221a5c6bb08290aee36091e4805700ac33d42b796c616bc59c41ed96da078603d8e4916fd07664c98b74836b09bc1c640cf8d761db4684407b819e3bec03d417f9f7a0d2a067c07b12aa174c2ed817f019e274c0818b811aca36ba067cb2700f61ffc067863282ff2b945ab81dd271105362638c92819f167c4018b391aca2bf4174968f16920ea46d783490f9e274c4ab86b91dca075c8648c8a816b344c3c194348003009c44289a110fa076482880c9120e00040f040ad860e0c240da80cf16fe02d407d866d11ce0e7c1758ed1062a02b456581d920c228d4538802703da32d475a880b09c2055c43490e912c20adc2ff86b3108102d60a6822b015a009c0f68901196a0e7c1758eb510160a44270886904fa22b44838359016a00140d99594829b06d4067830716fe239c65a839f0612202ca188f5c819f05fc0a68cb5073e202c47383092c923efc00180cf057505fe0a68cb5073e202c473822b02fe0d5c7ae417f996a3ad41cf880b09c202b4148802703da2404175886904fa22b40bf4359815a2404a8981b30169053665a83071d6a0e7c40584e1015a0a4401381ed12020bac53483d52a264ccc0d9814d110a21a443e89a112c20d644839051016a08ac26c435985221b543998768856f02b40138cb51d6a0e7c40584e1052207b443e81b505d60c2448380fb20a245620bfc907016a)) (q (ReplayFast.packedGroup 6 0x1d61a88a40809b192c2e08597009a57143e08223193101ce23c85c5011100ee01b835514a201d4699814714b200ec25a8a4c807714540398a4919a60d1c0a38a5900ea34cc5e4835514a200e401b803b0c6216343f3905c828f45345388073149201d45e4803914f628f47578a4080eb01cc524835514a200e401b8a4100ea296453d8a3d05d20d241a08dfd13c207046a08a7080eb29040398a4906aa19b48a685d5226e29c4536807500c300541ed88e5121e273401c803713d23abc6d78bb505d20d241d4806111f2054c6d684e1062a22f4658855b028d01d653d8a3c80e714541aa8a5100e6309c52c85a7006e00ec31883a30b1501ce0398a5d00ea29643938efb147101d6526807314ba10c41aa8a51006e040c5368a830d0e252a039c359147a29341aa8a5106a6298403a80731746040c425885714da29c46d08a588d0f34cc25ac39b0a290d661a980f914c10d561ac8caf14920d5452e85c723aa1c9c51c435982060d54536835314c200dc425848f14e228f452a8359147203fc5208e530bde3ab21acc35514ba0d4c5308727135629221aac35314c203e41a98a610d72040c5368d2d068e28f44bb88f3060e01243f68c9306065a3c1ac435386aa29a428a8a4106a629641a88039148200dc25a83db068512d601d80390e2e297447b8edb1316271c67287f314ca1c742d7876d0d7629246848a4c86a729041a986f3007200dc01d84b50e3a1c7c38b8a4914722974023868707b60d0c47b8dfd131627846728a650eda55743eb468794820d1c1a68d73147912d629e84b486a71a1c51e835514d20d4c536871714ba1c7438f8a4914722fc43bf885503fe1fac87886f114b23dd45268427088e207c2d785ef1a8d0d4e1aa8a690e2e2974520835514d2200c3438a3d06a6294401c803700761c7438f81c1149228e4538885907b616f471d88f71bfa262c4f08ce51a7e299431686bb1e5e506a359c5b71a951a1e28a868714b200ec01c835514d20d5c38b8a5d148225dc47988f711ce262c6728a650d761db442a86eb14da1abe0eb8a768d0f00ec01c835514d20d5c38b8a5d104619b442c8a4112ee0ba447988f71db6239c4c589c719ca424c5328a55149a182c707435586aa297438c871b14924f1451c435586aa14560e08a7086ab1a1c28a882306a6294401c803b18aa03ec024835519ca29943b688bb1a46272435d8755083635221aaca39147a0d544c68edb12ed1a1e379861b14a914561a9968f14a10d4e1a98a54882b43c40fe8de086a70d4c534841514b216a400f8a71007600dc318858b117a271438b8a5d0072256c4c58ce514ca1db435d871f1472331c61f8a3c896b1c74524441586a629a400f8a710af600e401b803b096a29342d28541028e48a438f871712b628e452e898b19ca29943b686bb198e105225ac35314d21c745248bb30e2e297220ac35714790d4e3798353184e4e221a9c01f14e229641a983a39a7227846a08a4086a7007c5388a590c6200dc01d858d0fce29045388039006e34fc1ed9458866f03847458041008e0d7c0d48cfd0d5e046a11cc59f047229442d285a9149a296487d86171a2508e635c847919ee128c28a870684230bcc79142039b2e0b1465c41bb95d61694576412f802a34cc8b280e918f6342c41582bf066e42fa067c1350c41026e9bf8b170b622ca204ccd3515b1025e13b826f027204bc25e806a812b022c0c9407182062d4a037cbb70276209a036c13b0d0d01169d38044809f1bb420c8c40809b1974975404b8bf63f3a00ac01500962a940268094802b005453a804b154a013c1b08a78809f29f4553804f1552012c552801514ea025c1ed834925a224441d18a811cf21cca030c3491b1d013e02581031549013600a8a75009639e4552404b81322a54026804f00da01bc038804b00c22a8c38b8a9d0e462a1411c8a8d08f2026c54485af06a618b4857409b809a013c036806f00e2012c0308aa30e462a1438b8a9d01322a5411c8a8d08f216dc044409984222aa4026804f00da01bc038804b00c22a8c3918a850a7a29f404d80990376033c556884f09f21f5c5408759174d033e026804f00da01bc038804b00c22a8c38b8a9d0e462a14067820d14fa026c10183db1226243c6fe8ce118f60d0c3f98d3f01ce18b42bf8bc1151908466d4804d009e01b40378071009601845518855002a29d438b8a9d019e083453e809b150212d477a8aad1bfa244c10141bb809a013c036806f00e2012c0308aa30e2e2a743c787ab0421069e23c81a680c329f404d801514ea02640dd8a89082a1d643bf87811a262aa40308ba707522a0453c81ff01c64e4220ac6b3019e083453e809b0132025c3738aad0f8e0f3420389131bfa3bd420a46e7802a29d453e807100de01b4027804b009a1b9c1018a79121e331c7318c7b0d762a5c6ec8bda8f8f213c6b88dba8ceb1e3c3e389810d4218b42cf8c75104d06ee359801514ea026c038806f00da013c025804d0cea487c3f98a8d0b622a1442d847903762a5a373c0cf041a29f410183db29fe244a33ac6b3138e21d44dd8bc9019e083453e809b1dea080c33a46b3952a2a9c067820d14fa026c00a8a7504060f6c4898dfd19c24044900909314f20b9c54481ff10d91a5e2db8449149d1a063628e248ceb2ab420ac4f91501080e53e809b0132) (ReplayFast.packedGroup 6 0x4f40e9801d0296030417e8bf3033617b421187ec8183052c0e9801d027a030430590370bce254425d8a7d251e419a060c14b03a600742758ca1027a022c00f80c1020e093c316819b031e06645f987eb05ce2a2454289df196a04644a88570823317bc23d8a81087615bc08b811906ca00d2542c01f00f648d441380ff15092a262e980c0950b089c64f424f811604f40a580c1020e007c65084eb03a6007404685e70bda093c2f78e4f08461fb41738a810ba6007c23d89cd18f603cc03d8575018e2a1409d812f1a82403c56c4a85803e01ec91a80ff23e52a0603d932115c6361c57d8b6b10560d242e989e10aea23a4063831712aa4f2a083ce71049e4a82060c14b027a022c0838e710181052e0e98925098e1b1c81b926d04de4f0415391f8820f007c65084eb03a6007409e808b22ae041c5428bf3079a066c9cc85e7049e17bc0a58661a6422a1a0a5ca8108f6274c67087f30296444499a884d0cc12a1600f8ca109d6041c8ab81d3027a02341738a850c5a4c8409d85e70bda17bc727847b13a623a467094210fe6167c8888a3f0aea0f6c0638792950b041c54380f315092a1e5718d87168e2e045b08ffb10552a16083915715022a14888934b15c92a168ab8827246a20ac3c78207150a4cd49a54a858fd63d02540c9e113be338465a87f308f6167c99a85ef119d041e5bf82cb16fa59cca4c94c9294903f608380fd0ae911ee079880683a704f423d950d1926466c0e98197228221ce06a862088f7074c649819b0332537c542903683a7324c046847b033604f41c7887303a61fb253ccb7d1be62da2275c4eb150229e2542c13d0712466c25f946d18ba01aa540ca810eda2f4c094826f24d92a0622186bd003a13ac09e808b17e60bf48d0950d14fb0074045926d04f640dc2bb91f909764a3c6e94a79a5fe352443944eb827a066ca868a7909d604f40cd950d032e4e64221876d192638143104a79827a066c2f3950d0ade13ae04691a109d61af423d4a75827e17aa538c687105529b64f8920904de04fc61e4a6988ba22da533c0f70c4129963b187610dcd0b2e609931883ab004c03f82cb03a929860d181a118d61b9a52ed53b1c8e1b9a52cc0e910c6212252acb4f1b6e2c62529c3a72c8129461a489151bfa24ca526c85d0dcd29263ff86e68b4f067c20342118b4e2d92097ca0f168e26fc56a4037806e084200ac037025d000601b80150001235e00a88d684fb005413e4a45802a43a22c1c037002a160a520c037002a481251ec015006e33ea51cc015006e37da50ac015006e285251ac015006e2eba252c037002a129211ec015006e08f2298c037002a14c2510c037002a376a12bc01504ad116601b801508b11a2e01b80150d15016e00a803700b5001e01b8015000d27a601b801523b918a601b80150c5126fe01b8015180d1e4e01b80150f25050601b8015028107a600a81e8839f00dc00a81ce8983005426049b7802a3a1237cc0150df1263601b8e00908300dc00a8840883b00dc20e4977802a00dc7734933806e0054499496b802a00dcaa14963806e00548dc4961806e0054aa8495b806e47d2433c015006e219a123c037002a091a49fc015006e54da490c015006e37ea010c0150041245e00a80371b55245600a80372269205e01b8015102d048e00a80370245242e00a8ff891f3005493c48f7802a242a46cc0372291076e01b801503b5233600a8a9e917b00dc866488d806e4142444c01520c5221600a80371b211ade01b80150d6d220e00a80372159220600a80371fdd21fe00a8cb090fb00dc00a8bc290d700dc00a8fd8801700dc0054865806e219242fc03710bd218e01b886290bb00dc42e4869806e00545d54849806e005444647ff802a00dc44447cf806e005443547c7806e0054441407d806e005403e47c1802a21a23ddc0151109015e00a80568e67005444046ed802a2f62373c01510f91a1e01b8fe28c2b005401b887e8bab4de45b945a795ba2b0c72a8b728b1b1eec4034209acca08222c5c7231649145692291b4896b0ee48ce873c88bb504c58743a3a8122dd21b9cb7f161e2dc45b48af90d4a25b21accb0f160633b458043558d362c2a1a9c6c30d8a03da00cc0190b310d0606995c502310a1600a803712020bc45db8a7307c2401c8e283e90a163f6403e80b3015e23644838f1d06ea0a1486b4239ab8a165a0e0d03d157d052e3f787f30e4a2e2203ac36d06ea052c80640618e2e2bd201dccfd0ba203841b940398bde345a01bc03b14d229040308039006e38ec1ed851480c300ec5348061148201d41a98a611db6271c5cd872514ba1ca452484490471018651c851500c2296401d8a69148200e401b83db1c763b6c4e38dfd13c20d4c5308d41173629442d980731491018601d8a69148200e401b83db1c7623cc65a807500c228f40208be7288e0bf453685ef19822912030c03b14d229041a8835314c225dc6fe8edb13c2271c0e08a710fe6167c0308089007e165c3168d3e80c3290401d8a6906a225dc76d89c7179201d45288c3f14b2018452a8a6d10aa5622006c5cd1092288430a8a9317ce15c422e800d0785051e3268c3480eb01d40e08a71007629a401c803713762f2452083db1c7501d6526803b14d2051c52485b100ea1fca0a3c35314c2293401d8a6900e6294490f803b14d2))) (q (q (ReplayFast.packedGroup 6 0x13a404c87f7091e4c7c9c485cf0e4255da274cea306123a1c00f8d6e88432d6c2108b4089932afc2108aba89272d745a184218c6201ec124c01f02fd053630595ab026e46940a68c0083a703ec2494117ab6a0922050c0a10fde045c2d4859f17222e1426487ef170a074c5c8843b0b3e293c05081170b52344c21044c988420f162248e311a11074e05087ef022e16a45c88b850b3e074c3928d4b16b1074e3f780a1022e16a45c28b9101be03540e987251c5e2d620e9c22b0d7e1b1493d40a18142045c2d4859f17221fbc5c28abf09d2011c0e9857901be01ac188c5390959074e3f78b8501422e44222806b01be167c27485728143045c2d48abf169601a427487ef1722011c5c2859f0142074c7da8f8883a7167c5c887ef170a13a403480a10622132470e84c705c61dcc2b980d52ad255ac0e983c4814343b40508e1d0996393c20f884c8143011c0508fb50c561792188c59f17221fbc5c284e921da011c32c93d9062210ec06a87490c5638747da85e48e9301945de86c904da41ec40c95f91c961f2c9094659822e16a45a544e98fde045c2d48b8515e213a432c860b1695196608b85ef0fde132451f939b0cb2007c6d79111139a0f6c7568c7b18651a0638b8b5a89d31fbc08b85a9170a49b45a544c9822e16a43f78b851722167c2648abf0313011c1af81892b3113263f78b850b3e2e7c08b85a90fde2e445c2844908431c945ac41178fde2e145c8859f022e28fc91080e10aea112459f8ff1031b011c1af81899a521d2208bc35b167e3fc42108117018e13a208bc35b167e045c38b8b40822f15cc08b926d1675045e023843b15da0d6c18484c905c6092c0eb82a5052e07bc93386810f1e1eac61a8b491f320f6c08b8829031a06244f0838b11d2372c58146818fb6125c38944c988760d341118221041a011c29980131f32045c0cf81890c42324c58184c91b9d13a62748b41008e10ec222868100d60b8c51e857301aa4aa411086c5100128f62228aed0d0201ac1ad843b147a4f2459d453388ee14cc2554a3d8612196400f812f16911a0663c8b3a89d30d6c274442186b62cfc7f88a3d008e213405084210d0237b251ec35b167e3fc40238571149e213425684ed00d60b8c38b8b4108e6357c712435b889238c48c54231947a2d5c0bf8b5306b61fcc4e3887513762f2463d83df016e20ac203818515de08c41a14a3d82fe2d4c1ad87f30cda2d5c4dd8c7b167628f431688671b9a2d3c11b9042947b05fc5a9835b0fe626f465a8b57137631ec5098f9110560afc58287ff147a2b5c52e803316a21c947588b4c94bb2d5c0bf8b530fe626f465a8a13048e29741d58b4d139e1d8c7588b50947b1fcc4de8cb51c8e36f451e8bb4978715042d2921f137631ec6998ccd1b922f0c8b282bf000e1be40588d749787487c4dd8c7b1b9226f465a8e47138e21d42a085a5199a378c336862d1786067c0d28699116617bc60b86ec9787391c5db82470dce20a451c8406976f0eac71689ce97671c5c5a64bad8bde3352182cfe502ff2eb40bf8071157a2d3439390a7163101c603d87ef00e22d541828ad7175a2d340bf8abd14262bbc4218a34860b123c18241698fde01c40b4436192a6406c6eb416980f62d542a5866d0d622bbc5d68b4d02fe2af4509853115ae07740b4430582fe2af45d68169169905fe3f780711cf205fc77d86b082ff05fc73c8b2a82ff3a8c5d98b551df62d2c4258305169e0d8456b8daf13a6275c7728d3912ea2edc58c85db00e605fa5dbcbb316aa212c03d8305169e0d8456b8daf13a63b9477d8b4b175a2d342d6843125fa157c2e387e3176d0c165d68b4d278a0c120bfc17f16752ede8778aee975b2eb450a884b00f528565098bb316aa285455e8843176e03e456b8aef178349442528d5110512ede50a8abd17662d545a78bc3178234bc5db4bc3942a2af45d98b55105a2ede5db8ad697832eb44118bb316aa215c5a58843167634044ef8cb513c234e47de8b2b0d621c0c2d08daf14aa29ec56b4bb794262bbc4218213094928565db8ad71902167c0ff8e7916564f1458c8bb316aa208c509968f01f2176459d8703169e2d2c7de845f1b6e34f469d8d231dae34e41ee8b510ec628525dbce7916562ecc5aa882312aa5a3c2cf85d916761c0c5a586b11f7a36bc4e68c7b199a0afc6d04bb38fde01c25d7cd2b16a12eb65d68b4f0fee171c5d14bad9fc22c643908bac93db27b472d4bad9d462af24f6c78713d90f06047808b0cc505b60b683c106552eae42488c99192086a5c1c1a91f32045a556ccf71bea316c3d6859295571e14410482d8ba60d8c416461f926a1b9a20ac61f08292aa68508697082b32f420a465980d21962553c35f25d92a9604085729543023c0459450953f3e643104335811e1fb419a9506953b4e74ac54a998886324a295c6c30a5521c6316887116a52a56070835f03fe2aaa4d2ce6d2bc2269429f424f8896093a549c07d11c20b72548cb170e422d02546c06508da0a746214a898d723572542c4551ffd29f619386ee92a31c7c55b479baae62b92145c407051623da3c0c5d10af113ae56b920f1609108e09f8950849f1e04378418f869a0ba43cd879d13a627346fe8ce118f61fcc2df86fb0dea16a44248e7d1172228c0a5c0b301dd046690492a6820f056443f40c18116) (ReplayFast.packedGroup 6 0xa2420081d721f208340d8822d005e0b5c55e82dd0c524d4446d86f3131a2952409c3c5163103b6914818501d91ff60bf8b5314261fcc2d88b1900e62d3c42d84750ffa2d5c57788018b0623a46fe8e330aa224ca3fec53d109e192c77f8d7d0352004a3fcc17f16a61fe455e804700e60d7c5a78d7317651fe60bf8b530e4a1c7c5a688a7169d00ce0bf8b530066274c670823797362bba019c17f16a617ec0198dbd15ad00ce0bf8b530bf6330458282fd0ff208dc4038033169a1d645a886bb198e2af471e90448ff317ec41182fd100e1d943b08baf1a6d01762d285fb06ae33543f984df00b908de0bf8b530eca17ec5ab8717169e2bbc0bf8b53100e274c67083511d8e38245dd91e10c5a2cec5a582371631061e075833f030e457a3fbc7f3137633346f18a488fbb11e42ce47cb966e36f459a47b1986a4b923a9c7a30fb5092e023824b275a088400980d5170504a65f1860b0252324c62944b5896a364a2edccfd1af10536427814c86cb2a64604414d8d8227b2094c60b029a204c09441e586ca174c0f287fc86cb2bac010807083cb174c3fb810315f62bbc42b85db0bde0d9457981e50ea50d961b1801f0ba631e41b28ab31a260f1457480fb00920c1c3908af48efb43842b9857101aa037c22586bf2bb9176e2e98c790ae615c40818afb0bb64384689844b1b29176e00f836506c62bcc3fc87530bb635523a9c10315f600843be8aea83cb2864401802115d6173c4aa8ab315e62bf43fe834706c62b341d481e512ae0b9c3fc871b17d608421e2c5d107891d262258cc48e7b32acafa44b5a5124a1a1bbc3ed07d6004c3d8876f183214643a9837710350fee94b801f013e0ee417e8c210e7a0fec25a939f06be3792388c8071016391c14984df1489086610c83d706790f665098b2b0bf61bb20bbc9c710ea26ec5e483d902ee100a0bcc40102f2102213ecb2b0bfa17ec65a8a13120e09f440447098e462d32253c9c710ea26ec63d89bd196a091c37386ed105228e445984a68e0f25e497a46d58d7e1af411c467786a20ba44de88e7062a271c43a89bb17920a249d28733014e441232fc35107b619648bc8d3e8cb327844f38ce110ea1fcc33b84028c570ba48c345db8182037c6cf954d2ad61e9c035956701a9176606e8979188517564f888fa8b8727144ba89bb18f6371a2d4c53d10aa175c350819f03562f143ee882105ae3e522c4c1fd21e1148e2248e311b61005e2fb801681ff03fc0bf44e9937e031c2b9435b87b6129218fc8631271020ea8a80828493029c19f4021a2e200820eec2e907b64b62010c249004105a642580f99e0a302c32e88c48043152c0108169108a01249c4807b0be6077407d85892d1e01ba05ec127115221a2010c24900f60c7c2e38af1017a2b6450b83db05d20d2487784a5047a356401086d516b62d6405e8ad9142e03e403d831f2d1e2bc455f83db17810c7e05e8ad90a9601bc0bf88450092148c98740f9909613a45d140bd8a9602f4124854b03b901c60818035806a3a8401a93c504922e0407c835b03ba2b8c0018070808b21140bf4035806a2dac592945b0b522c9407c8b37006a2dac12485d90b8e2d1c990804516e64e244dc40458b5217642e380f90b3e00d459b831f01f24e9c1248b8115f6077457182e90b863bb422a80448b8703e459b803501fe27443588c8c8b532f3401a8d8516d515e62bc81a486b7092407c835a8b1f205c37345018a021ffcaa045798f8e22d2226cd5b200d03e673c8ac9006a2dac07c8b470e362dcc4d58d8481f300d45648b6b01f21c6c5b940f9a10e0d8c2e9824917022bec01a87f710ae03ec5888ae305d22d542bd932128f62a044768a3101ce324c06a8708806b45c401a8afa80e32c444228070817b09241ad4035849200d49908b6117022d1c05e8b2507b603e4571844d159239e49d38d3f008a34f45fe89e108aa2dcc3518dfd1c6a1c4207cc24916c200d45a380bd164a2e0441693a701f234f45b9444d845600d405e844d16e61ae45d18c63151228c45508b55184a416c2e98c791885113611580bd2c7500d62bc80bd2d1e092403888610b8e1ae46b480f9006a3154497870718de00fc72c844c8af35a3c56480bd0ba90d6e9c48070817b02f462a85c306b629ec9e28249170203ec5888845142902f675080bd01f2163c36693c504924c845b08afb15c60ba459b8b81168e28ac6a080fb0af21a1a2c7ceab017915e63588845162102f62ed8ea116aa02f463c8d1307890b266e78ce31d39072e16481ca89d3212c3d587f709d230c4605865f0b1e39ea274c84b1971132696593bc89271af420d86e885ff0bfc70f4307a8f61ae4634406f80de05fa0a1c0c901962932037c01f00f6050c024813b092613242478099060e23cc4ef8eaf00de08343c78c2925ca03fa264c90d0927050c024813b05e2007c03d84c901f6123c98f8f0111e632d448083d50c5a296a0a1c01f00f621140a1813b09264c7c2478e79013213a403d84c90af259dc544457986920ba41d483db262e03cc51a80252459124e00f807b02760f6c4228143092618b43c884ff13be53c498b882d02760264928908706ca13220a1c0c10c5a553c3d3914100d21dccab388fb028629b409f85ef0132466c6d783cd13a637f409d8ddf233e039c6f344e982fe3a8c264801f00f6)) (q (ReplayFast.packedGroup 6 0xfac59d814d163216ac42781470c5a32e40068a54829b05fc5a9884f029a193a101c17f16a62bbc1a8884f0c9e0fac59d814701465a045aa84c3045208b43f98b4d0b561c5c58c8b4f0a7a080a27cc17f16a62bbc1a8864f07d62cec0a380a31c1208a4261c4f9160908a64e3887513762f244de8901079e08a21f5c2cf16aa0b243258b571d06028c3168aef108634fc4ef89e7196a21d41f583a915ae130c3fc8b188c930b843ac833a898705fc5a987230e3a1ca45a68b4f157a1ae453f43eb901210043ac82d706771f6434687da84530bc41cc8ef51f620db41068228859f5a0456b804d02bb36a4582400d801a1c0a0a3c14702fe2d4c0ae8837059e2c640a6c53d1dfe0532167c17f16a6028c0a3815d106e192c59d870902fe2d4c577835107d62c141628f27163216ac3ec87590efe0cec5aa415d828e0b3c047819b014619ac2618b4d02ba0fc2261c17f16a61c5c3918b4f25c62c620aec17f16a62d5c3168da916aa2bbc1e6882b13c2279c43a88e902ba2c64394871d094b2af42528b4e82bb0f345ab862d028e066c047866b1b5220ac4ef8cb516aa0b14051853d0fb61d645da87f915ad051e0cd864f07e9028e29086ff0986028c55e817f16a61e3c316882713c21c9438f8ce1169a2d3c0a3822c814705fc5a980a30f1e18b43368a1302ba2c1441387c913c2277c4f38ce1196a21d433a8b55059219241cc8cc11e6210043ac8dad09c20b5c43f91e1106a2c6233ac15d160a0134326d68115ad0576421815d0c5a1e3c41789e119c219343d18b4e82bb028c577862d0f1e210c41789e113ce21d44ef888b196a23a42908b5102ba36a45aa84a5169a10bc6f986a70e7630d41c8825323c512960bf8b530de60d4450986cd0d720e1456b82fd28350e161d484a505d24e1a0aec17f16a60d444118b4f0f860b1c166817f16a61e3c38b871d169a2c646d4883516aa1d646898d31176a17bc56b867502ba0e12326c17f16a61c5c5a687a91d0608b2051c83316ae1a24346878f0c5a19b40bf8b531426209c4f089df19c232d4445885516aa0b243d98b4d0e2e54ec3918b4f186a1e8c051864d16a211ec4048b3b1872134c0838e0917851ece0bf8b5310aa2d541648685045a3a0c3d78b4f0e3a1c7c58c8abd21422cac3fc87fd15ad1bfe16986fe89872d5c3d9864e89730ba48e243e58a7a1f5a04bc27504de025c00984b909860f92426cda916a920fe0bf8b530e521c7c3928b19169e230c5a648218eca1bb23c1d68116a91a7e5d98b4e8c5f1c8c58c461983fe3752266c717169d06262e8818887a707fc3838a36845b05fc5a98b3b05921fcc90f822d0b562cac3c18812859305fc5a982ad86a22bba116c17f16a62cec3f9921f0b3e02842d58b2b16324914876414996ae213c07c40b781d22332026c39305d60da40bf8b5306ae01345ab87c902ea3aa47c88cd9017a100c20080b714720acc44b87c712d205244de861911ce240431e8315110a428c0d18e6e829305fc5a9804d16ae0da43e481751d520e4c1ab8f9119b202f420082b3080602dc3f98821045a2904392871f0e52487c5a68b4f1632230c59540bd87260bac489891111d2240418a836d21460ae40c080a9029202f2116c17f16a601345ab83690f9205d466c8f911d520e4c1ab80b7104208b4488840114720acc45888db05ba01440d2422d87260bac480836d21460ae40a0417587260bac1ab89e113be279c474890110ea372c18a836d2146100c1448401046a053c156817520f101361b4817f16a60d5c026862d07a62d2c427864b0c9e2cec30c87f30b562c64317853d05c205361019045157901361c982eb06d205fc5a9835705922bbc1e7804d137a26ec4e3861902ee239c5e488751b9608b418a404d833e05fc5a983570fe6167c4108b4b109e1a7c29e8b190e3a16c439487230b562d3c5958abd169a2cec0a684cd0099208633983d2859305fc5a9835706d22bbc6e788990592244c48880c701ce23a46fe80ad1b963bd45aa81d7041a08bc4238ebf157a2d3c38b871d169a2c643bf86f1232e4d4421e87eb0d7e20fc17091c70c4118be0bf8b5306ae186461f87f31696167c2d5884f163214f46bf87df0f66193c80a80128c5347fc5954619960a26f40568b55138e21d44dd8bc911ce0e4c0bf8b5306ae0bac314862d10423afc30c8aef169e2d2c1e7817704321c7c317828915261002422c8db05b920860bf8b5306ae2c141758393137a239c18a89c710ea26ec63d890116ae1f2431d84010806428c0a788d90152319a30ccb05137a02b45aa88550c5a26ec5e4817f16a60d5c75f861915de2d3c5a88e9d0d5a1604ac64629960a26f40568b5502fe2d4c1ab82eb0726239c18a8dcb138e21d44dd8bc918f6284c1e98f9116962d5c42a861916a22bbc2a38ef51d3a373c0d880e9029e56f443288b487a72c141e9817f16a62c141c983570af618a43f990930b3e16cc5958b191042239463d8f9116ae26bc3d991cb169e1c5c2918b4c90430bac0bf8b53062a031c6a58b4d0e2e01cc5a7462982fe2d4c582839306ae0bac4de89bb138e239c5e488751b960c5483e8aef079e08b677a8e9d05121004116802f014e03bc16e88df11490f4e0bf8b530cda0e4c57783cf05e20d445098b3b014230fc1e989bd1376271c4738bc91a6621d46e583151dea) (q (ReplayFast.packedGroup 6 0x109c7fb413981ea167203bc6b91d7e1e1c03b40db801a2d545ab813901b5053618f84b2827304e41748aee82731ab40bf8b53009a2c141ab80f982fe2d4c42380f9167618a442384b481b700345aa804d160a2d5c5a8809d8f4a211c1bb883c801b05fc5a9800116960d5c5ab83a90742152c006809d0b6636f44e785f90bee1c740bf8b5300022d2c1ab85b30fe626f4473875919c22d441d4804d160a2d5c5098b4f01b627cc57784af05d229dc33b817705220f341eb87bb0dda3a6443489a70c5a19742948b3b08b61e7c44a409d87422d44401804d160a0c2458c814d137a32d45da87590f4a08c45a786c11af6036c4f9809d0e160fb4239916f1f1604e2118c3a116a22c640a689bd196a2ed43ac8230859f0bbc431423182fe2d4c38b8230829b05fc5a98001169630fc1018b3b0b3e4bccb06869e801b0e845ab817f16a600045a5814d169e00345a682cf187e080c59d859f0b66148c58c42cf96ae05345a7800d169a0e840bf8b53137a32d45da87590e3a204a0a6c72d0752200c0bf8b5306ae00045a58aef0f560b3c5a6842f0e4a273c55e85b3014205342088b18859f0b3c1d0c80302fe2d4c0008b4b16561ac46e142cf8d720ea40bf8b5306ae00045a588c3163216cc3f989cf137a1d6447386af0dd50a86150863510d10a864de89bb196a31ec30a8826829b00045a5817f16a616bc0a68b2a82733ce46498389070e04e413a8ef884fb00045a5817f16a616cc05090a1163108de32d95c484632d3435d8d08845b1d8c1d089ce840705fc11b8b5282bb0b240008b4b02fe2d4c59d80a1199d05360008b4b02fe2d4c2d980a11bea2c620a4c637137631ec5e491c5122d01de4238cb880030004577401b81e62562006c17f0e2e2d4a000c00115ae1e0c0008ad7001a0f6c0bf8b5306a2006c0a487f3138e21d44dd8c7b137a32d42a5866d1426391c69f8cd9029a0eac03b8f171bc6129a03bc17f16a6006c2a5835100022b5c0a487f3137a32d44dd8c7b138e21d400683db1c8e05341d58cd91a7e208c3368a13046200cc37386ed12ca237431e80771231053620188090802202c6d683d911b100365ab814d1632213c0bf8b53001a1c7475e8b4e829b2d5cb408b55109e05fc5a9835102921fcc4e38875137a32d4006853d09860e6466083cf080617bc5024149803605fc5a985b1163216943fc8b3a81930f3c1c982e9137a26ec473890117923d644788ef5062a00c41b780c902fa049c48388ab0a86218a000c04d160a21340268b0502fe2d4c1a8801b001a284c00085a50b622cec58c814907b6160c4008dfd169e19fc6ef400187520ba40bf8b5306a2006c2a587f31b7a273c4de85fd0bf6239c7198cbb0aaa0a44000827c803705345ab801b15ae0134261401b96560b240a68b5700362c64006817f16a605745a682030fe608b42cf871d1946165401f8b4e840705345ab84c3137a32d4164814d16ae5a045aa884f001a19b45098399198221ec150414d829a2bba0aec01b163205fc3918b52829b05341678b54829b0f6c0bf8b5306a2006c58c8b2b1426080c922814d07d626f46708cb500b62b5c17e815d094a201c3ac87230e3a126c5a6906f169d12961d583911656006c58c866d1426041c267806b01c60cbc24dc17f16a61c8c41f8b4d03fe2af20aec14d02fe2d4c1ed835100362c64595866d14260a840ae43eb82fe2d4c3f987230e3a167c5a68b4f063b438460d42a1937a271c18e8cb510ea36b4404420385420e641018b0485430a842f7806504fe05fc5a983db06a2006c58c8b2b0cda284c3918b4d1a260c743f9822d0b3e46d47028612863b26f45eb8cb5293e21fa101c17f16a6006c58c820316550a860bf8b5300362c64595814d02ba080e1c883a915ae1c2417e806500d2344c10086832722308c663415d82fe2d4c1ed880b13a62764391883f0e3a23a443a84a5169905360bf8b5300362c645958b05009a2b5c391883f169a2a5455e401b9656172429e801b169a1124256883f008e2af200dc17f16a61334595800d0a7a126c5aa814d00362d5c42787ab0fae20ec15087de829b05fc5958b5311863f12051c83f1579006e577817f001a37d42e48b531426210c00d8ce10b060cdc56b401b803605fc5a98351001a37d459d85c914261fcc2bf833715ae57442c1401b91862d340bf8b5306a200346fa85c9142634fc4ef8cb5066e2b5c174831d047900360bf8b530c5a028c1f58b3b001a2d5c760801b0592057429e8203169e13e45a6814d0fe6487c392859f16562af419b885b008e2b5c28e8c89095a0ea45218b8710861ed43f894a4829b18b4006814d16ad13e6164817f16a62cec4618b2b150a33b2101c62d001a2d5c1f582028453233c552420382fe2d4c5778d3f13c21c5c670822d169905760068b570c5a05fc5a982c907d62cec58c85ab0fe605364dd8c7b028f34fc577401b82fe2d4c5aa801b06ae193200dc14716aa00345ab862d003626ec63d8f9102b9051e5aa817f16a600345ab83eb1676028c31685a50b562cac58c8da922d22c147c889e710ea0b242d4401b82fe006a006c3eb167605fc5a98aef06a2053458c85ab0fe605fc5a983eb1676053458c85ab04062b5c57783510cda284c4de89bb196a239c699800d16aa13e453b8e331b7a2ed40ab84e1052221fa006c17f16a6) (ReplayFast.packedGroup 6 0x5714624416f82de0f2a164c5d30a350ab6012802706350a860248b0e840701ec5bf418f8fe61c8c050817f80e62c9a026cf55032500ce17182a8801b1bb464a400182fe2d4c0198ad7009a2d54000818f1b7900060bf8b5300662b5c0268b55075200340008b4b0cbe2bba0c7c001169605fc5a985b3163202840198ad7009a2d540068daf00e62bbc101818f169d0a2e1d483571b7a1fcc4e785f90bee26ec670876318f62454376895307ba0a82124c8290cb23912101c03315ae01345aa83a902fe2d4c006800116962bbc421865f1c8906463c781478eda1aec68480b38e9e3e7c3eb409f8d92203a026c17f16a601345a78717001a00cc56b809f137631ec0598843105102ce0008b4b001a02cc318817f16a600cc56b809f137631ec4a9804d169e373443b884911461ffc45f89c710ea2f244de88e706ae209457782e91d5e377c5fc8289042e07ac6e28316816700cc56b809f137631ec0a3800c809b00344218aef001a05fc5a9803315ae027c4dd8bc91d5e08344e3887506ae26f4473800116960ba41448ddf18f612e46808b3b10521e3c66c8a5312a601345828a1310d6001405986b7120e2cac35185bb0991027e0bf8b5306ae00045a59093187e1fcc5958b3b0b6620fc58c8abd00e62aa434f4033809a2c1417e8309001a05fc5a9800115de210c01988030772027c06c80f91f89027e0bf8b5306a2013400680011696284c59585af177626ec4e38c7b179221d44a98d3f1a8220a466c809f02ba36d42fa86710be20a2c32f415d82ba225c05580cd02aa5902055c0ab0491057644f87ff1b8a0af41a1409f8fce027a051c5af1b6a323c04fc54510d500ce0bf8b5315de0d440068843061200045a58a1316aa028c59586b10b5e2eec11981910066170c4dd8bd7013e202c63d83ab19b2080a051c00d108605740268b0505fa4bc497484f1241203e405142039442291204fcb5500021ac4182880a809b05fc5a982ad013e2d540bf8b5300022d2c0268ad7040616bc2d98b2b16320624acc8abd0c463f0213ec3d511b20ffc45486ed050244b2101c00d000205fc5a98b4b0fe626ec63d83d51a023aa45e482030b8626f4577824399b20bc4142800510d5080e2f7817f16a600045a5804d15ae00341ea82031056278467090930fe62cac97880a0840705fc5a98001169606341ca85ef009a2b5c1ea882314263ef431b86350cde19c43f989bb138e31ec43a8ea9080e0acc434888925e22caa0c6c3d50cb245e47c8409f801a0f540bf8b5300022d2c164809d873245dc41586591d99003604f809d169a00341018ad6813f063404f8b55059205fc5a9800d15ae00045a58b2b0d62424c4de8cb51982260c582418d813e2d5404e8b4d001a2b5c00087eb0d722d3c0c689bd196a080c358880b072225e40bf8b5315ae0cbc0ff8d62840b308c372946a84072a54051418d859205fc5a980011696424c1018b2b0b3e16cc13e871f1632063455e40db8c46112c26c409f801a2b5c04e8b4d013e2c1406d8f6f099e0e440bf8b5300022d2c509874916562bbc1a88bbb03930bc41e789bd1376271c4808bc910ea3a741b6836f0806100414080af14c106fe3f58cfd0642345206dce9b16ad027e5ab800d15ae02745a68847013d02760df809d02fe2d4c0008b4b01b62cac2d7800d15ae2d5c391871716322d3c3d5807315de0d444e78b55108e3afc65c83fb08fa0f041f741bf81b62cac0068ad702fe2d4c00087590e461c5c36b86cf16322d3c0398aef16760d448ff8cd505e217bc3588d17160902760bf8b53055a003406d830516aa0e445ab809d0bde2efa04ec0011696036c595817f16a6424c4de8c83001a2b5c18283910b5e2d5c50981bf013a01547e884330a8a159c06688971136223448481af076618bc5958001169605fc5a99093137a320c2d78567018e1c0c0e48cfd2b8a4d648598242837f27144ba89bd19060e440bf8b5300022d2c59585af072e05547d98b050ace0fcc31682fd0862492c58c85c5037e165423a8012813b00045a580db165605fc5a9909313762f244de800d15ae0c141c885af14260a3c2188b19013a23dc39986e71136081406680a71d3a2bba102cb1900022d2c595817f16a6424c4de8c830b5e1b34509856107e622340d781c919fa034cae29359216649ea0e4c5c500022d2c595817f16a6424c4dd8bc908e22bbc2cc80e71d3902760008b4b01b62cac0bf8b53212626f4641800d060a2d541c88b57072a2c140e480c7191e02720e4cad7160a0bf413f86cd00224d646f289db157a0814275871b03924d0c5a787bf08ee1c52147cc8312fa157c2b387e30a8a033444e87c1051e0a4c36f430582fe2d4c0008b4b165616bc50982c91c6e424c1d583ad137a320c65a88070eca1ccc44d83050683157cacd8566860b2b5c164817f16a600045a59093137a32d44038305157a0d7c1d58a13075a1d9402b89490e66226c37389c512ea320c40185af084e10c42168b190056011c0cf8377035e0014066872b0b8a0d0423884a886ef32d44038765111a1b4c3458db481b705fc5a980db1f9503e6070935881b705fc5a9800d0e462b5c0008189163101de6dc8434801b2d5c0bf8b53009a0d5c582800d16aa2bbc1748077013b027442880f880ef2d5c06d8b4f001a2d5403b8b4c863f207c1c88c908463)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11741b7406f8bda326c2f384bf19fa393403580d72b8a033a024c01916fa2c3c1cc801f04060f5457091571109008e108802311f601bc0248e4d02de326c649838880471b2404f8f0f04ee0c0c7158137071a008c846404991f601bc726816f1936324c024421185fa17544f88e4d00de17b425f953d24120122037c13700de04fa024ccbf254e326c0248012808b00645af801f04060004316806716fa2cd42f98a271b5e33044058ae105420eac17e85d513e225347268b692ae224fc1558045002607a6847813d124a01220c7c019003e080c0c78d3f15f1063e00c8b350be605ec513872d13be279465a89751b5e201c40586790756136c52286d7051d019e00c8b5f16fa2cd42f9801f0406289c3968b85168a0b2c2a0817b1d9a0a8400081d10756063c03384cf097e1b9c3da8b711a7607944f089df12163b9465a8711150507964a982bf0ffd07462a085f31016399c4e989cd03423b9469c8c7b199a15842c390f91a7e073e15f86f8831f00642f98a2729920eaca9e83cd105627e44f089e51dca25d45418db90cf2123427e800c82f70eb40d18e6682531c8c574408381061c2a081cb9b00c301845794035806a4bc207cc6a90d56073a068c0470bae484a04bc751012e1d3a03dc0d10c4101c63e789a880df1b1cab390bc8093066c0cb85ed2ac21882022ce71197e3adc363813e806b4ba427880f910da4bbc904925e804f2b3c5888dbd054100861018717031e2dd200cc01f00320124013917101f645c403d8103006a008400c8049004e39e456980ad13be3e440378aeb0b8e0772013c48f004d00f63058000804f186c000401d838a2f2a00cc04500e2007401e80191cf2518a00cce79003a040c01a8c2700de006403886cd01e604a401e8e9f03ca05ec00f807b2cd60f6c6a08d831d8e52944f085cf0bde17dc2fc800107520eac4bf8571084e10ec21186df035e009c38d81e882f704a438c80708253309c00c803d16de01c408180350eb600740f28421003e01ec1ed94a5075257f456e40718fde01c405fc01f040501c603881e507b605ec4f089df11d237f465a8129017e074410882e91b5e0d2463885ef0ba613a2108c01901e61d640f283db007a2b7473c83c515623904a818bf883a304a405f8019105a03ca094c1e507b604a40bdc021104600f400e8019274248d4613806e825300845d489df196a20241d5880702b20e445da888b13c226240f283db02520bf48d8416995222aea094c5ef104600f400e801906d2590c56e8adf15b62b544fd86ad29a2434c9668ad109a6117c37380ffab06339200ec01903ca007407f810302d200d403d80f3008a16e40948ac1069e3564659836315b504a600e810302d201ec07f803d025234bc108412981fe00640b4807b007a04a438d9484825304a40818035008a16e400c801d01e600f40b4807b01fe4c740f283db0e3639a46988829259a27dc2f789e113be134c8ef84e912fe32d44458427101254ec39d86df02b206cc0f44129820600d402285b900320074079803d02d201ec07f821128e234c42f7922081ff007400c80fe803b007402240bf80422ea200ec0bf003a1af4221882d2c9502fe97f80be8227183400040bfab8a02fc6498872817f16e401e92ff017651043598838807b00f43ac80bf0d72011407ecff7088631fa060caa1044d02fe01e801901e601c201ec03d01fa02fc1838044807b01140009087008a02fc0898e8703ca00f403d8103006a1fd406089c1146201bc2b885ef1d8d030605f80fd008a3a1c3fa80c1003200f4a3d8129002630d40818c93027e074474b8e250fda3e2c53591cb1e8d04a604783350fd61b0c09f905e8227309c02240fdabfa011205fce79008900f63d59623109652345f68113258a05ec3ef851d047e1c4a00cc0452282006418280fc803300648a0803c803303f4531838300320ddc3c781290eb20c6c6ab84f5177a0dec01a85ef017e45342e5807b108634c21bdc12901fa298c1c1831b1aae2ef427a875900320ddc3c7856f017e597400040bf806a17bc03786271cd602fa18dc31b1b3d007e00f800086370ddc3a182c9a34a000207ec37702520c8407e874507160a9c0118ba1087e01ac0b5910281fb45040948377064200f6000837f17a500661bb812922820e5400c803d02660c8201ec5b9149e0194363841b083250342cc859518f2037c959803d01ea14843334019872a45041bb8129003201ac16480fd06360c866498e5d18fd0c6e8a08395003201ac16480fd097a48fc00040fd8176298c36384bd291100661ca91410b7204a413780190ae23bc418d87eb1926106c9e04019825216e41ca8019077609bc034832123361fac64993c117a62e2c20f86270b32165407e86850ff50c8609485b9072a00641dd826f00d245041bd8321184e189a00cc26f070e0e2c3f58c9327822f4c20f8018872b16e41bb81290e8a4a941c58d9f00ca355c1fc437782523bf41bb800106ff09d413780c12a9e49b4009851920d229d41c18a6286ef04a477e800106421fac6a28c928643298c09f838e8637298c05d838e825304a41bf914114c60c1609f8000825304a400042c98b722f3a094d1410182007c1e683f50b2204a42f584c7059104a600f807b228204a401a85ef0c0249b4ab381d10722008c4058fb9139a177c63d882b00de) (ReplayFast.packedGroup 6 0x80c16583030c6a18dc31686a70d9a1b7467e86e588fe16745c9913a8dbb084451983d50a960c0c14787ed0d86194c859859d0b2e034c03c859f0c42048432392bd055621a43ff865904ae222446d8f1d191a240c48088bd1bfa244410793708ca71fb43618a332b89048e11f86cd07d6104434f86b10246194a33dc0cb1dca23a42b286dd2115048e0918202886b08441f08369086a366a080c10113c1048e108875f0eba1a9c3ac812304be25b400283e106060a3c2a0813f14e6277c4f2890112ea0db41ba8391103e17bc530868f0cf5048e10883e10dca1e5c3cc873112da0a3c2a28543111a218c3738123072e4fba372c303051e3b744188541111a279409f86e712ea3ecc347c5ad00e605ba329c23f0eba1d7c208869f0d62080c3538303051e012400c82110d1e0f844ef89e71dba240443a871b0db21b9445e888d11ba1b9c1cb81a30ca60db2372c25f042e221a365c71b060d1ac61b483f88d5f238c1ba469f8d9a0fac03784110eb20ef421046958cba05ba346c71902dd108610182a107aa00f440f83910d9a0c0c21086890d0a15c434685e7024216ec09f8d0113be2404070837e8d1b146434685bb0cc51a36063820305420f541c883030c8604fc68089e111d2038433a46898bca4f6c0004685a0b2393ca2a85e68843080c01e881f072215dc2b9868305420f5421082108d0741642728d1f27e6179caa28fa902c23bda210c03d00021084090928310550ef601e881f07221b3468b928f077a19bc1658bf502de197434185770ae6347c21f85e5000246f49a4813d060a4c1c1e5822109051a0e10180c7076619fe66886748cef1b1436180d48ceb019c108842319bd19be01e85bb0b9631b42b8816f087e035432e866b8d8a4ef2333c3c10bcd197638c80488cb3068c0d08a488caf0e0c0334653880a097416e46518bde205460645df834600aa252c1fd00650d3e2ef8d1307890a9656c80670b5e16cc252424b972a08441a7830680ff01fc3d841ef90b611dc023853d0f720b8c12582a503de1f6c06a8b831869193e11184828c1b06ac303869889df173430640f98fc603e20bdc5f902f5019603284ee8c9b3b64463464ba7ce011204bc09f012d0cde19b81888bd701949c040018bd600022f2c5e50001179e2f380008c8f4ff40004135826a0002304c609000118463088000826304c400045e18bc2000209bc137000104f609e8000897712ec000460f8c1e0002321c6570001190632380008c7b190c000462f8c820002303c6070001181630280008c07180c00046018c020002262c4c5000118a63298000896f12dc00044c7898e000225fc4bf000103e63f280f88c4f0f6c528461b86be1b2a25cc5c524610d361a684b889df3144101408f811e13ba30bc8032531184eab8896a86ab0d5415040b781d602da306c855115d135e250806e886f033ca22414389ae10da012c02502850cde2eb83368947175c25144ed89da3b0a06cc3b901b1182e1af8cfe805300a44f443678bae0d9a034c0692c7917b67f8813e83ab1afc0ea40c58d7603121a4c3491c65087e045821e8bd31eb470d45df8ba2185a2eac6bf2535174e1ee89b687a70d7c1e945cf9a4e0a3a2e5c61d230106ee0dd821086971de41a545c78d8a2e92021c01f008516e69cd818e82a3054418145a994020a822ccd5f1031d1646b13823e8adf52ec11f4529aa560a82291d353047d13e6a2f804889eb27bc15044eba39e063a274cfa1040513667d1830689a72e3c10844cd88321942264cd77051d130e2f48000897b39c400044b58bda0002254cad507ee2b4a253d32300011296569849b878a2b42247c3c5089217445278d1288fb07a43eb445dab8a2f7222dc217111910d61c993ea8033006487b443180321cf2217c0190f95108e00c9156859700641654421803221c2208c01918250ffe00c8a7887f7006453443f9803211721f9c01911ad0dce00c837286b300641ac43ef80323a0216ac01905a9010e00c804287db00645f74079803201e2138c01904e10fae00c967287b30064afa43d7803241da1e5c019283d0ece00c949887430064a64439580322e221c1c01926a90dfe00c937a86f700648954377803244421b1c01926690cd600c8a3e863700646d3430780322b1a181c01916bd0a3e00c8a26847f00645bb421180322be20f4c01910b1063e00c8b7c82df0064591413f80322d12067c019170902a600c8b9c80df006459a406780322b82024c01916e1011600c8b688047006400f8b5f16fa2cd410185f300ce01142d68b2305762dc40118b0f05aa3b341ea83991982142c3ce86730c6e274c4e689d90ffe37f447f887511b61174afa84051fa60db2011c067000200645af8b7d166a17cc00f82030092532440589cd18f601bc011949929f101be3168e710d2a3f344158275027e324c1e6838e80930bf44f880490d2a04fc0698eca809327c417e80230baa1e9c72681e8808b00645af8b7d166a17cc00f8203031e18b400080450f1e1e9c16a908f027a0f342f685e71c8a12fc3a58e4d221e5322022c019003e2d7c5be8b3500ce063c10180010c6e18d431685f3144e01144e989cd1dca23a447f8023161e0b541ea83990092033c09085ed0bce01bc25f8e4d035e01ac0a280a910d20ae422e836c815322a445e812701521582067c019161e)) (q (ReplayFast.packedGroup 6 0x1af47994237846e165a12dc009008a1d6435f86eb03f2073e0ad80668117108c243824a80c71f941738009008a0c0c11f828f0eb2007c1018063031e022c2f784e10bea207c71e80490032015c1d981ce842b0c141c741cf850e0e4427f89df13ce240444588750e8236b4257800102420dc415083b90845022e0048063031e007c10182e7008a08fc0e7808b076608544a58c7b09fe38f402442158fce1d642af84271fee1f9c2b0804909fe279c43a8dad068e0c2c0338c0d07720fe20e7c7e70fca0b9c0048045047e133c26a84df0abe252c63d89911c7a012400c84ff1d521d041e682a102db094c94783868117080c18183b301161f9c147876b00ae266c4d089a3133e24dc0d18215127a23f44f089e513ce3b944ba88750ac2157c7d9802b02aa18dc31a842908061014434803705b20d72045c2030fce0c0c14782eb05de022c02b89e11dca5aba0a1c81b0c1e4a3a031c01f0406018c3f38009060608fc147875910061d8c3b085f302860da40b682ed05de36bc4e989cd13ae3b9463d89752d5e254c0458d0507ba21f20b6c80303d20c0c2f9820305ce011411f8067039e012400c83b302da39141838391141105b6101821107660bcc109816d09fd073e73186b91dd635a473681a7204d050e0f48203008a0b543c7801919f21ae43eb8d69204d018e05f825b02b6019c004813f0606018c4f08d410421018e0c782cb027e1f9c18187591a72161c05883f91a2e050c2f78a2512de018c0e741439a72161427e8ee51a2e17bc2af84911f36050a0e7c13f0fce25cc4b78d3918f633340c181ce864b136c27084df144a346c785405780ae268c3b5425b859604fc181823f051e1d8c3b0817b00ae1f043998949113a096c1d481d1017d096e2f9817b051e084417a8037019a388c7038c8308ae11844b8852d0cf1073e3f3813f0596073c2c3416d8fce27844ef8ee5131232d42b0855f19ca202c206868a82c712bc2f2400b860a1af43f640098012002c0adc2e9042104ae365804881170c24147882912a6336410a81230f32196437388a911120d8406583a70256056c488400b8eb208fc3ae875f0d9a0fac208869f001600241d982a10406019c68b816d0116004406387591a2e17bc3f3825b13c213fc1ba8048824720a43cc812281170a8403383b905ce0c94045839d0826058c1f68203293607ec1fa82ab0689104e0b181f507d90d1610882f505e60c1c2f7854b06060a3c2f08305081600dc42f89450e66048c0d189e512ea1c9c0b7802b0cb6033a0b6c00b05421b341f587591a2e17bc1dc84110d3e00241d982e702da0d141f6c60f00d50e7661e92a700390d1610882f505e60b9c19580c706521f9c1018303051e0a5c0fa819301a60aac205885f0246278412dcee50dae1592091c95319b221a2045c08b003a0252004c4110766084434f80090a8204fc208820302460064024800b054208fc36683eb0ebe1d74181875904b618d441889e113be37f44c4888b073a0d1419e8ce50e321c6c073834708aa05bc18384230b8a011c08e8d171a5246f42cd439d84060c0c31a85430a8a0064024823f051e085c44688630dce23542fa82b5185a13ec0d18cf484b7150409f85430a8a1a9c3af8303051e096c31b883113be222c1ce821710c612121cec3030c6e20c44f08dfd02e60d1419e87190e36039c1a3816f060e1714023914284b70a3c47c8c1f0a82150c3ae86a719ca1c6436c8467125624c448d88bd0f9e12cc12d8c2d110e2662004c4110406048c024800b047e1d7c35388b913c213fc1018303047e012400c90050c6a18dc31886a7120e261c45c899507b60f74434884911a624b41ce8261036e0024672871908cd0e76434891b0d4e30b46ee80090826339438d8baa82471a7c2a5823f0822080c3af875d0d4e0c0c1478123027e0b2c0678541117225cc4f08dc91f66163c41341238d9a0fac00582a108221d641ba83b302450dd668b82fd14661fb4308860f0d8601ac18280d300d1048e34f8411040608fc3af875d0606019c091891313c20d86033828f1052336410a87990cb21b9c32b9530842b254c40b882882471d7c3ae812504061a9c181828f00e6048c2fa86e711d20e0c45c855513fa2232091c6cd0a9601e40b78dfd1dca15ec181828f212a24842b380cb0e4e1f043dd88a511c2084409182dd0706377c1b080ee824b1a3c18141238d4e096c0ef8215111d002e366869f047e104410183eb0ebe1d743538303051e1ac4091862d059618dc31a861f00ce1bfc1ea812511d20dd41f6886904ba22e435385450a86002c02b87c1127622b46ee81270d5e2662005c5430a8a1a9c1ce908b06da077c482800b132e24ec6ee43ed91d22224376867b2116077c45e437591d21a9c3cc88b920aa1514381412580ce08fc1478903132a04941b68375073a163a092c06706d2152c181823f051e097412f8869117a222437680cb073a0dfc09081250bce12d41f9860f0816132c24083ed0cae463237fc0670606080c31a8637047e1a9c00c86fe86eb0dd43a08121095e12d2381c28f10d20fcc37681df21151bfe75483d5072627844ef88b920aa24042a286ff06d9187e10183030c6a18dc358823f0d4e0a3c1ea86dd0092006427f89e113be22e482a89011116151430f86ff84ba097c1f9461f86da37741cb861e8dbb) (ReplayFast.packedGroup 6 0x804154906f04a60a5602480190d5a4dcc27f8e4505e60bd44f089df075a3b944458a650aca1d0449a885d0962485a118c6051a2d07ae14a82df032506fe1f387fe83631c840b7414fa996107c840405780ae108c033821105420f3c11f814f07d6063c36680ad1222277c00f818f04220a3c101891509fe23a41c2414f80121d6442a8605103102be02280d90dd61fac35e862080af002402b968107d5015e10882a107f2014c03780090eb2015c8379681003e063c1cc823f00921ab41e78203003213fc6d289e113be17bc1eb89010c5e0dbc09085e680af07fc18382a1047e02bc02b8cfd1c7902be10883cf00920f646fe89e1003e13fc10140578eb20d12029c0090eb2015c05780530d7241bc0608eeb03f202049594053815e015c029816f152a0dc2057c23f0eb2002402b8a3b031e019c1d08423017e084417487630d9a0a3c3ac83db06b626fc11e891503ae06c46fe906f009238445fc814f03d6230426040639c9e130a02bc0090eb2015a029c0090eb2014c02bca3b07d5014e1a78008803b207c1938576801302fc1d2800900c608fc057806f00a6015c03381bf008a0c9400e823106020b2a1a2c6b914621ba2118c3010eb208c41a243a58012014c71e8044868b04fc2a08c8b074a252a0dfc04506061d642f785f3031e551440f81bf1c790c9603783030b5a033c0d3816e80af014c00480450d7208fc03180af003a0c1c1a282a100ae270463f4215896a179c273873e8123324c0098c6f2b72085202bc06f06060a3c09f82cb019e150419283a5129625bc47296af00ae3c2c16686870cf2432c41382bf0a0212343978de880af0a3c2f9809100ad0e9663d88b70e5e209a1a2c01d00050b4e308806a859b0c0c147813f059629c200ec053001201143ac8e6300ce1ae4147801d059a0844386820d04760d6c72f818e859b0b5c0228e6300ce1bcc411828f0f1e1f3410883b3084620a44f089e711d221d41c284011d4a063a00ec759001201140578053041601bc411806306060b343c782d30fc207a472f81d7003a011435c87590dd2109c4018e6300ce208c14782110766108c4148dd113c2083477288e906260e441c98345054213840c98f0b192604fc23f8c5885a701143c78e630d72208c37484cd084608441d98dd1041a3162166c6b90fb61ba42668ffe84171ae43d7822305c21c4c3ed84cd0dd1014e057806f1046018c0048045060608fc3ac80490032082c02981f304ce063c0f485f305a60b841d282cc85a70c0c0378823003208fc02481f3008a099c0c783a70be607a473282e304f60b4c1d2c39107490e9e06c804485a7208c16983a587663912169c3a105fa064a166c7e11cca1f6416982cd07160e1c09b87eb1b46249a133c6ad02860364143862d097a3cf417089df11160a741d286110c1e205403581fd04ce00ca1d2c81f00024a3c257849309c61d0464987db04a60b4c1c7429d8bc20c1440f86bd12ce4a3a143c0d904b604dc18286bd09261ba449384f10bc9096e2f384b50c22183c24984cb2c5a01ac287812785c611b2029c00900c602bc1058019009201bc11f82a1042208ac3568823008a0c0c147875904b63aa440189e113be279c82a88b91202222c43a805307220e4c1498397103e019c308860f03fe01ac019805704a641aa029c3e10a8a0db41b7825d050e097c446886311b6266c45582dd0ed6101402981a1024d096e0c785f305a9082e00c804900c60406183882304220ecc080414382864a2a0f9c13f0596520a080c2130422092c6e840fd8e420c1a06cc6bf1d71030635e8e90815f002411f806303e603040248019074e279c43a89e513be222c48089e11bfa01144118303051e1d6410883b301b20a847808307152a019c2118fc92022377c5298393043236b483e80af042e10041b68735078a015c16e816f09b6236c22c87ff0c6a143206cc82307660844356818f008a0c0c147875901b2019c2118a531b5a2fe402b8307099e41ac9478253103e12946f040c183e6063c00480450eb21ae407e803d05420304033839307aa0c0c3ac881f1e1a397c0eb8c7318da04fc68081010421030646186b9152a038447a8623041631b40fc80c1200105b6267816d20d507ce0048063060608fc14787590ec61d840f985ef0bf21ccc44d854b047e0114147825b00ce0a7402486ad074e278445c959d063326fc108429d878a208c40181e90d722a3c83786e92bc2110c14e89a500d608ec06f8c6d200107ce11f87610ec60024022854b00c60a3c3ac825b00ce0e846d789d3139a23a463d83a5060e0e9c02486b9151e41bc49386e903ae07cc0a28443063202948828732874f13fc1ed8210874b0a3c298821084b70f140b78823100607a454a825b06e30c1c390804884b7230c731906f151e096a1aec3910752207c0c74345874a0e9c02b420583fe331c10286f0861718441f642e7860a18820bdc3050001018e031806f0012011411f875904220fe417482f305ea019c54a80e101b2063c3b18761078a05bc00f820303d20b9c974836302f50b9e225939104b708044d2417b86060a3c09f82cb1a8205ec4f087331a72438c4314063803e080c3ac8009008a018c2cf854b019e0c0c2d6816f034e0064024823f04b608dc316882713c22624173845d08aa339410882e90426019c1e9830685cf))) (q (q (ReplayFast.packedGroup 6 0x12ee3168d9a863f02fc2778423007a12642b680df178a12eca21879b0cee325c18f44bb807a0264a1982eb063d06b601e81ac896334fc57841ad835a11763b7881f251e0ef625f80010777117409e87a6835b06b42778045094a2f141de41ad988e02fc277836308461fcc4dd84a5178a13ec1dd85730aee347c280928d0bca06b409e8305269218b46618c7b260e0f2c1109234877713bc25284fb251e0eec5e291bb017e12ec68f8501251a179409e80d50782004c661851d06c6108c3f989bb0962082225dc571021e04341b184230fe626ec1048e210faa1f3427b914509760354258c2212d1251c4665422184421c4a252c1370a0232a20b5c16b02c215dc68f8000889b347c34443bf9a3e3d1c3aa41c39ea217920cac16b02c2036e2808576817f007c0e18f6f0c3a4bc4b4083bf077202fc3bd861d097e179400083c1032a1e9c67940bf83863dbc30e84b1017e4bc4b40836301c2036c26783b90722129422685770f0a1a0c2f2862d0fe6263c4dd8c7b09ca366c5178afd03922c4a26dd4332885113630e8499089a15ca24cc4f10ae5070e01e84e303850cbe1e6920f131d070e01e84db09fa204405f881d103e13ec2b985770f8a10ec24c8cfd065e140409a81f103861c4c93d4501800241642f344fd807a038c27dcbc5103d13c634486850ae1136e01e84da89cb20ac5b144db89b6138e3b7881e89b7007cb408811017e311c9788811103e20745e287c506c602fc2528d1109b6347c16487f3137631ec08494428963038425840db9ede0ee43c4844b01b6135653e8576889b12fc34440bf817e1cb42528a4b253a1dbc10183b3007a038418182111a2e207c63683f905420e4409f8557089a27844ef89e701d237f44808875067a3c741b68403080206dc0d18281189d02fe05f9681007a204494b84d50f8a5664022816f0cba136e07085771e32312a26ac8231022011468b842089671e9c93744b1888a1e02252c81101c2092c9778337096237842bb8d1f0966007c10184a5260e0002259c24b25de0cdc408849289630efc55344ab85960d4409d44a5868e12941258be725de0cdc07088110926011410882cb02de34fc4ef8901054212ac8d78aa70fd633f46f0881d0aee207c3e284190e161972255c3911ede3c7430e81210aee10fc67e832d03e21882252c3b92399124e1a8812915e512460358de10ae605ac40f40b98b6e43b422486b31552583434b85d50bde014c6d8818f1a261af48788589017201ac2cb8539062218b412296790fb61e3c4198e6b0405123610882a107f23b8a242c16f0e320112241c43b0a5511ae2f28d1f20810a9e40c881d054e17942f38c2b2c3d119e26285e486371a8c18d875088c312fc3aa445d826e116c787830488b7131c363874e88b31b1475944138902104a22bc0ad1f390e363f586c7060a0e32220c06b0c22207a1b8d281000108e62e08e8306e208e220fd40d002619042f24387898a17ac1c3441b9ece17e447744138a2626b2135c6c10f6e09aa206c40d0e9d10463a78e2b081b12fc0354231818208c2205c089007e165a1f6c0eb01d20fca1f5c62d0c190f3e09885e6874f011c29343a58d7235a21cec083139602542f24387812a0e06262863d0bc90df637b80df0a290dc62e087d2855312fc2f242958f1e495a135c4c50e9d08c606c81c5860a179a084c62d0bc90256301860700d5018e255851f2425015e320863d0025014e02b800900a636a41f540538422018c211801f076608fc101805700a601bc00486cd012a36a40c7409580ce0ba414787630ec20e8448a835b137e23a482a803101962102031c01f076608fc101805700a601bc1088009051e1d6417e823107d6063c03185ef0c06181c904806b040241bc19783290092006406383471c8a0aa41d687e714ca116c6e840638eb2002402b823107d6007c0c782fd076608fc101805300de0a3c0318541027e18bc71e85e70bca012427f89df196a391c532888d035e124c18240638eb2002402b823107d60bf404a8063018e0cbc17f8201052a0e7204ac23f0eb2002402b8231031e1d8c1f5801f05fa0ecc101836900a601bc108828f0722482429d8109038a3fdc81c84f7012a012400c84bb26e6391418282f30bfa0e3c2f38a6519b6075646882ab04c1071622384e50882000468c83048213482429d801f0406094c1be809509ca000204ac23f1fee13dc0248019095e1ab44f184fe80c71d6400480570462063c1f5801f076608fc101805300de084414781c50bfa130404a825300c63fdc02480190d5a4dcc27f803713be102c44581090e8212bc0004063847e007c04a82fd0766075408492a719ae11ac66d806282130bf41c08137060a04f435f81f905fe3d2c1359345065251a4084806b0a5e18f434c41d5803e080c108828f08161af420d8419006e331c0009373039604f42418048812b0bf400f83b3040608441478387012a0e3423581d5060a102c01b937300923fdc20c8e7a838b1d64004805704620fac17e801f055207141c38095071a11ac0ea8295826e0c1403584bb0a76110427b41c585521d64004805704620fac17e8253052a41bc7fb81c5073a0c9e09b8d0f06090a5600f818f076608fc101805300de0844147829485531d6400480570462063c00f83eb05fa0ecc11f820300a601bc108828f03d6) (ReplayFast.packedGroup 6 0x26ec63d8ef28937028424d449981aa2cf431d8799102e209406a80a10932244c670849b89561fca24cc8db01aa1264028872505ba12ac8ec449991b622c439284ab034a0f0a154c60f05511246add96ae891b173c4fd44898992283a242c3b31051050e94581430c2232f2241c2eb0726459c6e54339a87a2c2c56e891710520accabd42a791ce3f5c483425d8b4a19a210ecb0115a632141ea81752a49059e56d87251561035610e88550c0a45b40b3801d00de080c1f780d5009200646d4825d0c0a21542a0848d090a18b419c425d854e04fa06ac167008a0fbc101823f0766007403786f31b52097406a813e84bb0fe415082110a82241c45b87e911e62394471968100ce108c1c98ddf1d5e3f1c4f590a306da00c4806825d194e22aa0b3c167054f2154302862f054d10fe63d8bc91122053e6a8833c81ab2154b4086050c5e03540a78f0d15550b1e87a8ada82cf059c10ec8550c0a30ba0b3c2c7043a36a400e816716722d2457e8b7b16ea1ab421042c7ad02108a0b3c21d02ce36a44c7877f10aa10fc29e83e50fc21e3c24f82d7058e224400989e113ce148467088750fe6167c2d38df0887f08746d4898f003a026c3f989bd1376239c4808c7b274220ac44895292d0210fcb21421d82ce1dfc42a86b9043911ae1a384232406092a210d3971625059e0b3842088bb2ccc3538b2e889b17b459f41678c0a14f442a881d10322f140b38d52888f04f432085e6887f0e4c4424421988e5a0400e842301361fcc4dd8da918f6366c31688550c0a0a9a1e2c5bd08f20f1220ac175137a20ac75488e71202221210dc537088e086a132cb13018a42e41328ae4881b0f4c55c43ed968251c42448828878b18bc2ca43c3880e37fc201437f9bfa0fe410888b91fba1aac35483ec86c756f420342a39eb2321c8e9421b897e13da0dcc1b904350a661a88ef4852b150400a41d38c82004a0bdc1350bcd04c63368a4081d718ec075915e821f2ef420640fd830e3d8c038c0710f41035631786050bc902fe01b8848807b08043de401d803e035400e877f0789007605f801d00ce043c150839305d613bc06a80fd0d761dd4101803d026244e478684d5088605ec0e9830700920f541ec810104a323cc3c789012235074e35d8775124e42e406c81352d26179c7cf92ad097905ee10182a107aa019c1c98303027e34044f088e92172075c2118bd0821f043c07ec01d040602fc0338053047e03f415083d502f6012400c86ad1f924b3409084af007a00020bdc0fd01aa1ae40bd803d0b7612620bdc01d040603f415083d5017e019c1c984ef0606035409f8d0113be24041bf8121007a14042bb80df2c5503f600e820302de03543bf825109de035400e8049003205ec11f826701f905ee11f86ad00a60c0c09f921b13be222c01e87210e720c1c25780c101b205ea00ec01f01aa13bc05f877f05460a5422490f1003a10540e9429581aa0a5405f842306c60a649c24363807a1fcc2cf877c853302fc2778295054600f406a877f103e0a647868819137631ec1b1862d0c8612f431494430f4e14fc35d84530fb50d8e2f385e502c21b84721859c8533108c05087f3137a26ec4808c7b05323e44a1342cf85da0b3a151c2a301aa1dfc05f8423007a207c1c8928f089615dc2b880c70b3e385c0eb824e85a34f9456e42a381aa02fc3bf829515ba1c7424d429581aa04c4128c0d50efe030460d41318efe030472f8a8f0d72230c01e881f2bba0a8c0ca816109221c3c3d185e726921b8c38940d5803e035206dc2e1267d035606d825101aa2db405f82d11db22b94589839309de00844de88e7062a031c01e8d6681ab036c1b185b7017e0354033825105420e4c1ea803d0ae6031c098862d0cfd04c601e9025087616dc2b984990b96179c0909339017618940988fc90d9209b414a436381aa094415084ef01b60b2c7c889e111d2174405f806705420e4c01e8573018e19d21aac717161503561aa80db06c616dc01e857304a212ec4f088e9017e108c06380db007a409421d82510b6e12641e18ea716121c9438b80d5156a171c58543c395b61c5c1dfc2bb15b90d5606d8363007a409421d85b70ae6094424c85cb017e37d42f38121267202ec31281310d9209b427d8ebb131e495c1c8878f06aa40bc7544363817e13bc21180a10fe626f412889bb18f6240401e82991b350c7e2638482853318b404c94330bce0f54abe425181b600f42e88bf50ae64a3c06f84fa821f00f422e40db821e036c01e8c6d089a41020d6cb590e462c6a0b5c5950b2e11fc33595c4821f043c06d803d08d6190c25e81ad02d6011401e8c6d01be13ec337928e835b00f413a84b30ede12fc948416b817e108c06d803d08d618b40b581ad0b3e15cc2b880df018e13ec1c8928f087e0354335923513c223a418a82e90a2106b606d803d18da036c05f803d08d618b421187f3137631ec2dd904101be13ec947843f01aa19ac91a416b95b604363918ad081b7043406d810f988e080a086c03d035a13bc1b180bf0ede207c1c88f0d02d60f0c77b829905460efc2bb8571018e0434087825101f64d8c1508acf0846385a06dc03d035a13bc05f831f00ce011415082cb07260f547c889df084224045e2837f01be048406d431f89de06b401e8363017e108c3f989bb18f60c7c2bb8d1f0bca)) (q (ReplayFast.packedGroup 6 0x392002c005040608fc02283ef01aa0074004806f06060a3c0068049003201b42d083b30422121409c871b13c2277c4f385430a8a153c4bf8dfd111621d436f94d103660a0c45e886312b6228446a83831bbe4044077907d056904e609c81bc80db0014101800d0032012402283ef047e0354004814d003a01bc2a285410fce080c06a8303051e0ecc108848502021c6c4f089df13ca279c4bf8dfd111625d443a94d100da019c2118ddf2022086410b88bd1142237407781a1078501b62a2828f061201b4150825904be256c45e86df12861c6421985530bbe00a20a6c0050406003400c83ef029a06f6033820304223f54242414d800a080c1f7800d0092006409cc203008a121438d89e1060e22e403683f881630c0c147813f059607cc268921b1a7602c44f089df1dca34e44458fd1227e534439c8463037a0532006c01d000a01bc06a800d024b0494067400d800a0fbc11f80d5003a0024006813904e3019c0378541027e1f9c101804506060a3c1d98423056220ac4f089e513ce25fc77288e912ea21d4248828900e605bc1388a8b0dbe1b9c0ef888c856308441d9806f0a8204fc2a287e7008a080c18186350c6e01cc13882b103be1b7c4bd8c7b179221ac24242b18a8a15042a1828f117a0fcc450812301de27846fe862a8273001400e806f001a150409f804507de08fc06a80090406126c51982a105ee05fc4f0897f00e605bc13887270dbe0c1c0eb835f05621b0c23f913b14fe30d425e813885ef08441d9801d00de150409f8a330fce080c02280d506060a3c31682f711e6277c24281230f1e22f412f820f060e44ec67e86530fba0d7c069827105624d640eb83910dbe395c1b642f78c5a00740378541027e28cc022897d00e605bc13887270dbe0c1c0eb835f0dca0ac667e80d30659095e393816e801b001402283ef047e035400e806f0606095c00283ef001a080c0bf849b13c20fe445c400d800a035402283ef047e00740378303001a095e03382030766084421182e9120e22dc48889df129623941448fd106c1003600280d5040608fc02283ef003a01bc181828f001a126c4ef83b307f20a8409188b71172252c4818fd10dba095c12c836c82ff34fc108400d89360fe4483400581aa00740028b3916c600345dd8afc82ab068c0aa802b0812100c4a082b10ffd00360028b6d001a30ea036c2fd07720d7c9ac86db0652037430795a2801b00145b6800d0e4605fa006c01d000a2ce45b68b7b0d4e26f457e835101aa2d8c2d789b31692241c199842115ca0c2c27489bd19062ce41af86510db50016006800501aa0074036424d90ba214c2b140a992a602a2036c4a100da28b4259817d97762bca036c9bb18f648d2006c00500da13240068129a92e105c579400d899201b4002800d02521c8c5dd84e4825326ec63d800d1a7e04a2006c5af0de6007426787230e4a424c5dd8ae915660d1c21183570b222bb44ff9325008e1a9cad48f110656263c5738d9b13f227844f28ee51a7222e44ba8fd105f20bdc7d98503001a4b343af86d70e662fa42b1400d87361e5c3cc800712ba05f4126800c86571b6c1dc82fd29b2183c312832a899f26ec63d948f137a26ec6998c7b0d4e209c15f8d3f12a63f6c3cb9325073602a605489068993001406a801d165e2bac24fc3511a7e278467087230fe62c5424cc073019d01b600280d5003a01b2054c0b10df101b657884b106a22784670849f015100160028499003a128403684c905370f6c14d94708993132457984171051132663084b38e2e2eec57a406da63a58fcb4688250c6e18d431887910f32205c57a889711b60d445dd89bd1376271c5e488750e4a0f0c0d186710965001624c86370c6200740368b2f16ce13242119093137631ec002882907b62bca002cb2f0c6e18d431888250f3216bc84989bd19062b6c4738491138e21d44dd8bc914362bcca08828910d6001435b44c9803a2cbc24d8b0927a62bcc1a88bbb13761324a05406d80da126426a84e3099e108c84989bb18f620a41ed812980e604a2267c01d099d138e00e849b1122278467084cf09c6424a26ac6f300da126431b86350c6218b400e882509aa108c2679093137631ec5e484ef00e22b7c1a68af689df209431b86350c621e6440b88db112e1a9c84989c710ea26ec5e489bd0e461c941e181a30ce212cc272c07315d112ce01684b302970ba443540e593762f244de8ad301ca2bac174814b120d135624d84d509c701cc24944d5803a133c3c7909309c61324391913b09aa2ba2271c72322762bfc26accfd0ca61f72267c72300e62c52264c9bd137631ec234cbc9048501b624c863101aa2d0c59f909900da1c5c98f406d8c6200745948b3f01aa01b42119093137631ec26484232126271c43a89bb179226f464180990c62028431b86350f32209440b87c711b6229439283c30ce242540778ddf027501b600e863116522cfc06a8469212601b44dd8c7b099320a41ed813a88d30354255406d8c6a18dc3cc87cf1262205c46d8897104a0c243798631003a2ca406a80a1212626f44dd89c7179234cc43a87230e4a11a41e181a30ce201b4259cc83005a0334051449981aa2d64340849901aa127e03981ac893728cc1ba83b9178a04dc7b5449981aa12645ae430ba52e4c14185449981aa2d6424c80d50936) (q (ReplayFast.packedGroup 6 0x3fdc0368427027e474c2a080e90499004600280090422080c00689e11bfa23a477289df07660074037877f01aa002c03384231d5e0ba46ef80e700220c1c10980491cbe02dc0eb890719760c5c2a0835d018e04fc30890b3018646f41e5401185d2050c3bf86cd01b202ec0a5829d059a04447a6400b80160012006c0090422080c06a8303000a12146a08d3f003204fc31680c28013007406a8009056e004400280cf292a069c00685a9131e00e42d78af116b6376438f8175157e0f4c56c40399662087438f840c80232ccc2d78b5c801b00143bf80d5003a00240679495034e00342d7865516b6099c078400d800a1dfc06a801d0012033ca4a81a7190a2cc4133842480171dfc68b86110c1e01ac10085d90021002606a800916ba00745998b7b28fe2bdc2c88bbb137a26ec63d8bc91a02002c586889112a6090a005c00901aa2dec00e8b3316ba51fc57b8bbb137631ec6808b43137a239c002800b16de003456f814b0ad50036004801d00722cca005caf70efe38f41ba8c9315be052c1a2400980161ab43f287e30012001406a80c9001a263c04c8b6315fa2dd41a88bbb018626f44dd8643179230d41bc4099801a032400586ad000a026421187f3137a26ec4808c7b1122366c39b862d01862b7453783931615030e3bf8ff71c7a0e9472780c2813315ec35a86ad0d461dfc663824b0fe626f44dd8c7b179201b457a82851615003600586ad0fc60024002877f001a108c3f989bd1906239c04c8b75016e2b9204cc0d5000a1dfc004800b0fc6003421187f3138e21d44dd8bc918f626f44738c83091a032435a86ad0fca03bc04c923515ea2b74a3889530c6a471452982890d6d03be71e80b71926081caae913a8193002c3568009000a1dfc06a80c9145e2d8c57e8b7516920d445dd8e5f1fee26f40eb842711ce33542f785f1103e0e448cc81c926062b92064c00b0d460024002877f01aa00740778ff7084e18fc06481230fe6108c305824a8247263c3f287e30efe03544de89bb1906240463d855f1122366c2f787372866207c1c8836c81931f8c3bf80d5001a108c3f989bd1376320c4738c7b007a02de3f1877f1cbe3fdc0eb84272332412c2af403d95b234d469f8acc801b0bf41dc8d17172e17bc308860f1b6a00f4035400b8012001406a800d145e2d8c57e83511776048c0058ae5016e05540648b1282ab2dd457e8bbb137a239c4c9814b82861dfc14380d9097a0a74088881f254e184430787eb124d04461c888151976140481940b796ea2bf45b18bbb13762f241a882e9043234cc517877f1692119421081430222420c676949108c602dc5938963035e0f340a587ed0d7a0c145f98389078220540e2414b8fd63ccc649411196ea18b44c980bb8efe0a1a005c12301aa2d8c57e8bbb13762f244de8c8306a200143bf801d001602ec57e877f097a052c5898a1d1dea07fc170820d0221052e17e83b91a2e178495340bb81aa2d8c57e8bbb13762f244de8901000a1dfc01c8b13143a263c1788cc703fe036412d86bd024202ec739836e807300143bf82fd1a2e17bc308860f00d608040088d47084e25e4377400b95fa2d2401c8421084e0bf468b90390bde1844307800b23ce01ac0638068824703545b18afd177626f44738c8306a200143bf801d1cbe1ae47fb81d7084e048c5728cbb0722207c2f786110c1e33544938b49039a27046ce41239cc601b401cc9b31692157c01c8420801b007406a800d0132048c21187f3137631ec91a86370c6a001400480ef0af61dfc0a58af50f222244133814f8e3e2aca0a5c7f313762f2463d89bd07b600b46ec882902962b720a6ccc703fe1fac4bc87048247035400680990012001409c89bb18f6048c91a4139a1262eec04594228247035400680990012001409190931776022c57a871d28dd048e00e80d5001a026431a8005001203bc2bd877f0d9a200c4de888b02462bd43c884ff11220f342e9832f05fa345c0b689a104a61844307873b00d609fc3b5412393762f244de86370c6a0f6c1a88dd9005a20a409181390fce21aa09cc799143e26f40168351138e21d44e28975190618dc31a8795120e217c17895291a2e17bc308860f1b6a157c215806b0852055413f8a9681df0264077923513c234e467090931776022c5769325283903be09d931f177631f46ec409995e22d6c1a88c751bb1003600480050efe035472f86b91fee075c00680ef08461fcc4de89bb18f62f2469980991c7a0e940e38e4f018618b432184bd0f0e366c61a9653053a534a061ce5f038e1ae43bf85e5096a184430780c3124e0d1204cc8e70846254c04c8d3f104e0afc7ed8acd0f2e0e6c6e086f88133254c3188635027602641ed802d05d221ac41440ef801a1dfc7fb84271cc601b406a824b0fe626ec5e48c7b137a03bc6cd8fdb175a345a077cc83091218c409d8abb07b6083c09188bd0abe241c2f78d17180900363bf8ff7084e035400e8af107b60d443f989bd137631ec5e484b1105233643cc800d15b20ccc072c5bf10cd0036731800d0a9201b61808e3c801b320c2af89070bde0bc468b8b068013001400e8b3915d600241ed83510fca4cbc3f989bb18f62f240a788288013007459c80d5165a001457583db06a21fcc4dd8c7b2742254c6a0882919b22ca43c787990f8e38f489d88a519fa) (ReplayFast.packedGroup 6 0x2b6c05b80d513762f2407485c10c5e03c40b580e708465982074cd33179231ec4fd8ae515aa00240c18423159a0a54316810d159a2b943d186c10e5a1bcc2eb853d0c1a081c6cf84111052245c75d8f62816f02dc074859f021e000c2d2866d093a166459f8b490eb62ed44e989cd1bfa31ec0dd85bf069a0f6c52040e9816e0d5c07481118b82043e0448101807e03c6317859681d303a405b80ef81e64d2a074c003016e2d1c4e8800306662bea064c00309d502de57280b7018b16942d880c515a902de06a80b715aa002406440d588461fca064c00315c62b7c56d89fb137a26ec65a8c7b1a66342c0c1953b144102de05b80c5878a2b42061cf85165d02ee001858a816f1c8c56d40298bfa00a2058c00316d603cc5da40af8c6233b490f8455137621bc3854099819e02c203acab50e522bfa00ec4bd003901b62f785e6802b150463d8f61002900ce26384b4803b119c2f3813d002500467a08c9280132b4c2a08ad48007007c0014005884a2cc2001c00500121aec3b780d5003a0044062803300ce108c101821105420e4c00180d92d4242e43748f1303ae07f421e892717a204d4472809918f6057a019c01d000a1dbc0048011018a035401980fb217201b406c81fd2d421aec374843d1e26249c09a80990c5a263c03a8b3916c62bf41328c15027101d62118f9113c205d467082a50fe501b6319820b055d00ce06a84231d76263c002801d16262b9c2d48a0316022c1c5dd89bb18f62f24900833f1a0208340058b0b0e3e086469f800d9776271c43a86350c6e23e4057400b8f464b92004c00d008a00740378203000a1dbc39683b304220024033842305d2002c00882a1072620ac21a89e113be279c12988e9120221d418d8cbb1eb20a2478e802d2ccd0046002876f016e00143b783bb251e253c008803319b609d41c6933c80674a3c1c5826f0881002e00682110012019c17484230766011400e806f04060354181828f000a18b416586350c6e01d400580490d4a00441508431072602ec481891313c20db42008ea905720a0451c884480231dbc1dd928f013212d413784c71ddd002e002876f01aa1e8c360806d05761d443a782a11f3e03ec53f84590fb60b8c13c4009801a08441d98203000a1dbc004800b054200441a3824b0066183c25f881f072201d4415837113bd01d631682a880671dbc7b795450c2201ac17181fb022e00ca008c00d0406001400582a1008a002402486a507f208441d9801d00de0354181828f0022167c2d6816f00ea20ac4b689e113ce37f443a89b1200e3c0410c821701ce0c1c45e835f008e237408e819f078501d600680d50606007403780110b5a05bc067859f0406001400582a1008a002402486a507f208441d9828f0ede18b433986350c6e0aa405d8f6f2a8a244c308840700d60b5c9a6823680230034101800500160a84022800900921a941fc82110766007403780d506060a3c3968011105625b44f089df13ca279c2a185451bfa24044ba88751362401c10c8fb3042e218c45588d500ea40341b5826280230034101800500160a84022800900921a941fc830904220ecc00e806f01aa0c0c147876f0c5a18d431b82a92a8a17bc308806b04fe02ec48989e100220f8c35287ff112e1b9c2198c8d0a8a23e455788f31906033444140bb9bfa22e447c89b0816f183c1de409985520b4c2f3408b95d616bc578400d800a035400e800d292a033c15d8a4701aa001400e800d292a033c15d84d6801b001400681ec8023068c1cb8402801b001439680d5003a00440458099131e135c2118a2d1d761fcc4dd8bc918f626f448088e7091a22444a98cd9001a1e74434869b11a61bd42418907159a23e419e40af8c6a18dc3e3807d114a23841e186711b8a36d204cc0050116004421187f3137631ec14d876f105220ac3c7862d08b6027c0e286110c1e01ac208928f04de0e32045c0d50022108c3f989c710ea26ec5e48c7b137a2404002876f0e5a1bcc3d186c10ea2094c036898f1d76108c448808b12a6245c7b182b315ce55ec566408b960e327456c406d800a1dbc3d186c10e9e12fc22d83bb13e6027c2088c93251e0e2466d86110389004606a8009000a002c00e84d7131e28b4396800d00da26f44dd8c7b0022366a036c71702f9004606a801d0012001400584d7131e28b4396800d0d3622443b7862d1b9a1e3c22d8cfd0c6a18dc3ff88db05523dbcaa285ef0c2201ac0088af313fe12cc4e388750e362acc0fd8b8d04fe08ac0fd83c31a8e10cc32c40118c6e18c41a88bbb08d226ea007c7e7001e00da006cb6515ea2c2c259835105e20524607400b8ede0eec1dc8d17187a18443079534801300143b787a30d8247a422d8751097e33f47b795450c22043c13682970f150016004823f000a035400e8011064a0124356830300de16b40b782030032033c108800d011627844ef88e90016019c17482a702020e4c0a582a08017002406a8303003a01bc00885ad02de080c00283250032012400583d307f20402008c009000a1dfc36680d50766084400689e113be23a46fe890100220a841fc806d00ce108c07d8393214623c418983150242039c0eb80c7015d01b6004823f04060074037800d13c200441fc90550542001410889e710ea37f477283b3051e1dfc184814d060e092c1ec820f1d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x27340538dfd18f60f6c69f882919b206142bf886a818b1fcc2468ce10e4603120b5c08b000d057e3368007016e512c04581490f46263c75d815f0c5a190431e94a50c92004a0b3c2e10675057e30085e51a3e3242086c5b5021905260798809139a276463d88750e462bfca248b2127063aa49688cd90f320502083c00300ee001c083858b000604943304107800601dc003808b0b1501560018a2b16224f3c175839302ea3aa47c88cd9017a55ec4da8403056628e446d82dd00a2015414490ab04f901de00180b70de601dc50d8b6b020e2ed44e989d911d221d4579814387b60e12083c00316d6041c0f48158820f000c0a18b6a80ef000c00380b70de6152c0a481e901920564083807682b31d6407986c102ab1e8c082c751020a1f6416082e4829b1b043d189f30822044c00e414982920f14104414b8c02070a0a4c0b70192050c3928abb07522acc4e783db18ca2a6a0a1c75901e6082409cc6c10f461d4429e83e50fb6114c7b9412b8f4609ac22d89f3013e074c0e24125955a37d423c8c5b06a6193c25e410780e6082203bc72301421fcc4de8cb51012201c0ac9191138a25d44dd8d3318f625f439289f715762afc03b95710dce24a408386df0fc61aa4284410783be1b44186898d120d01de0ac84dd020e1ccc31889231f3601da091c9bb18f6525a086c7d30f463bb43488459257a3a0c07b8596818b160c57440b782ce2b9456d80070e462b4404580b713c233843f98073066902de5668d3f1c3200f2045c5c90a7a011c0f784ad088a50da012c0cf0115001e00f8003000e0094181818f00ce01bc2f98daf139a31ec0118203016e006424240b78006001c0128303031e019c03785f31b5e274c772802307de08fc02983a1016e05bc03c85ad04e2157a05bc06f024a01cc045c00304060c0c0c782cb03a204fa003c08b165e001c7c2408b8846000c0128007292a022c5b593151b7a2b6a045c025000e525408687f3137a32d405d89f5035900560018b61170231ec7b08a2b26420a545a34007884600940038b2f002a12647bf40158006001c59b8ad314161fcc670801f018a2ce2003c003004a02dc0038b6b262a370c5ac4007804a02dc00385af1422000c2d78a1716c2033c0398b5b01161a941748123137d001e00f80250fe626f465a80b7000e035438b89f516b5001e01287f3137a32d405b8007176a03cc3f989bd19060aec2448cb5232233844dd80e903c1001e00186f3004a122c515807300062d845c087f3137634cc63d9321274e2d1c15f80151a16060c003412184662afa05bc003003e2b8c56c8adb15ca08cc07983f70e2e0efc56a402588460092025c12b00890096012804b016e011402486a500de04840018067031e0e8409183150e0223942a688b68247156c2a890ea8097007c211804a805325fc77286df00521582025c003004a02dc02280490d4a01bc033818f0242012c3b383af03ce0c4c47588e511d22fec45b89d30dbe154c406404b824202dc01280450006012410186a500de019c0c7828f0096048c18c80030af6080c0c7866d0aaa36bc4e989cd04220ecc6fe8c7b07d2086452041238006019c0c788b7139a23941d088090db20c4a025c003031e080c02486a5051e04fc1eb85411a7622dc4a5804b12c1048605b81ce81970ec42fe80cb0e0104761d885fd0196463205bc0b7004a128205bc01f004a02dcb264117826e367c1dd40b78006045c5b58b6d004a2d9450d80b70a7a49ec08e85bd0242011c42d84ad08e2366422884f3024623cc5798933025f15444df412380062dac65a80ad01622c24956801c8243000c08e85bd004a02dc08b927b0a7a2dac1ab804710b61fcc2568471137a36642288cb5015a13cc58483bd016104760018025016e045c93d853d16d62cfc2d285d706ae011c42d93290fe612b428b8fb508de26f46cc8451196a02b405884c309e60eec5844117804a593405b80250a7a175c1ab80d524f61c5c0238b75143e03e42568af511d2338421387f314ee0d2436c86d10aa20c3a07cc58315e9035600193f8816f0b1c012c01f022202dc101806f00ce011409f8541004a167c2d1816f0a7a084408b86c10f46035407c41178006063c14783ef12ed009600180b700de04fc2a0820300ce01140c7828f0846084417483b30f2624544bb823d1dca464c35481e70096009207cc30700060844101818f051e0ecc51a40b7803e02dc59780f9078a3e1207cc00301f202dc5698b371672282c08b86c10f462bac6a6835a822f000c5948b37141611740798aeb07520f6c4bb857d294903e605b8b3915a60d5c3f98ce101cf000c59b8a0b018b160c57540b7816e039c2d880c5078a03e4b2b8b1c818b000c07385a5018a0d5c2cc8b3f1692283c0dd812f05d20ea42c1855b0aa2255c36888b881cf02dc07383c5041203e63d1869108b208e2073c0c506ae039c07c8b6d167e2bcc6f1833301d61fcc4de89bb190632d44738c7b1792342c8e88e3f069a2a8a07cc0e7018a0d5c24687f3137a26ec6418cb5179234cc8c88e29022e2d244d98afd00960ba4199818701f1045e3f989bd196a464467080e9137503c63f989bb1a6631ec0c187f681d303a42c18aec81d3378c685896081cf000c5b5858b016e1e8c36085d70a7a032406ac04710b612b423983c71e4a1142062c0c515ca) (ReplayFast.packedGroup 6 0x55c00380ad031a173c0a5819119960a2ca3f41918eda34ac0608c92831b4ec40c884da82ff048c0d98f3d02bd00460ab800702fe0044168415195b204ac567944b031a5132008c00702ae05fc008813382b6048a008c00702ae05fc9c2800702ae05fc008816d00c605fc2258443016605440bf844b088602ccaf082e3012e01aa059cc930d761db4059892701b21e9c0998a2914cd05b64c784f502d905fe22485b721421a5c689858921e201ac18882452cf1056e38e80ee82a3344c04bc13702261402031c5bb1c62293c8684011815a26f43f981510b662c9c58f820f15d1001e00f815b00c600440338149000e0e841478149040608441d982e9012e245402983ef11722ed454d94a5196a160409f85b503b9056e03180490406019c0228149051e084417483b306b608f437d86d9105202ae6818bb4812f0a3c0a4824106b5004600f815700c605241d0820300ce011400380970156277c65a80ad03e62024150823f0eb2079400840ab800e018c022820302ae025c0ad82030606254c0ab81490742019c2bd81e5176a274c4748dfd02fe18d410883b30cea121417480aa83cb1d6402981df8576087204bc14907420c0c033828f0a96025c4f089df11d232d48c895711ece20243e086d9113a2f8204bc09702b70b2c0bf40978606254c02488770e361c6435281490742019c2a5857b0432025c5da89d312fe056c11f801909fe30dc74a83dd081e21a436f88d303ce077c130415b80ce0c0c2bd821905420c1c0bf862d014e045c2f384b50226131c6cf806b1926466c17183cd2aba1f6204bc57b04320a840a4828f00a61b640f2862d022e179c2f7815b12ad004636087a3043a004404b421d8f461b04059421992a6052414782eb015a3aa41ea8f9111e6142c3c98211015702ac43541e58eca1d9c3ac895310ee4e8c41381e50cb221a43c786e70432106c4ec852510ea300a10cd1912ae23d9c3764217902e1ffc1f38828837f3d8430a8827105218d40df420f815a23cc22b86fb155d000e001847c8047000c01140278006009a0fdc003085d07ce00183fe83df000c54341ed800635920f4c0031b0d078600182d4810f000c04341d38006247a0e8c0030c99073e00193a68393000c5dc41c7800616e20e1c00324b906f600185988367000c99041af80064d6a0d3c00306f5068e001915a831f000c21b418780064f3a0c2c00307910166001805882fb000c5d8416b800628aa0afc00316f1055e00181e8829b000c57d41498006063a095c00315c504960018b368247000c5b9410980062d82083c003170103be0018b24818b000c5a340b780061e32058c00316d5027e0018ac88117000c58840778ece2082031c01f000601dc0458b6515b62dac0038b6d016e018cb1f931d16ce03cc05889d5139a265c63d87391e7a12bc300810880c7022c06280b700ee2d940038063137a49ec3f996890b3e14f442d93290a3a145c30085e480c7000c396808b018a2cfc05b866d16d62db403b8b6515b6001c2a58cb5015a36bc5da8b090bde1d64028927b0fe65a242cf853d10b6011c994806308de027c28d4051996a36bc5da84e1137631ec43c8dc91b9a21a448e89370ed201442ff40c58006022c5b5934f016e19b45b6807716ca2b6c2bd80c52c7e4c745b380f3016227544e689d9132e31ec43a87391b9a3cf44da80db8a0a219a062c003000e022c5b5934f016e2db403b8b65018a24444ef8dcd136a15ec33686010c5e29042f3811727a50316001872d01162b6c5b58a1b196a239c6d78bb509c22bcc3258a7702ae0a4452240b78006022c5b5934f15b62d645b680b700062d645b589df15e650eca4b40b780062dac65a8daf0cbe2bca045c01f0006022c03b871716e62d6c56e8b75075202dc4ef8af528e245dc69f40b780062dcc1d48cb51b5e197c57a40a78c121dc41de408b803e1c5c053808b00ee001c56e8b75016e24444de87f32c9a167c29e860101b618bc06240db8c0214f42cf93290c7a031634c9471033e4b4205bc07715ba287c33680070a9632d48c88bb51b5e1d9443f8157137e2bd2053c00300ee4fe2045d27b00ef007c03b4089979231ec1f08bf7105501de03b8b6d188a000c03b808b170202dc00380890086049407983772695022e03b8b6d188a001c04580899f4201de00180b7000e01dc0448b6b269e029c5ac80c5024a2c742d989cf1b7a1d64079818d029a2c22062cb59167e4c5c0918c3e814f000c5b5934f016e001c300816b163a029c3f989cf137a1d6407980ad02562c22053c59f0b56043c59f4089800601dc05b8007020e029c0f4815f0292022436087a30166367c08980c5011e0072062c0a101890226003815f01de03142cf80890816120425e87af01b505260018007016e029c0f4815f289605244c7816d0b3e02842058691097905b63f9848d19c2016a0a4c0f30292273c404859f014216cc27a8cb528920bac8608ae882bf049405087f3137a26ec0568c7b021a03bc36087a30022025c3ac8d9f139e044c16481370722543a04bc31f0f461b042f48411012e027c08985e7145210e4310414b95e20f6c48a40ef814203ba086d4331b35029e00380b70c02057c2238c3502d6029c360812b021a367c041c0830591029e00380f3018a167c053862f0295029e26982e907522ed454d922d13a6)) (q (ReplayFast.packedGroup 6 0x2ae0028e03000e1aec05540b387aa26ec0bb8c7b07c62902018d44b000a15ec33680b30182487405680b91222277c5b78ac3287a062c01840c1800a0304003403d815a277c47982eb131e00f457a8cd9238a0392060c5bd0c5e00be36a802e8167512c39680b3243a02b448889df017226d419c40b9841e053a059c0070d760014055c5bd0c5e00ba01ec0ad13be24441f18031936a2902017c53d1e26183449340258eda1aecb4a400d800a001c1a7800d0292019c101804902de0e8401e8025015604fc11f80530032117c40489d3139a2764474898918f621d46728721136a20a443c802f00620f6c5d5403d8292001c033828f05420bac1ea80ad047a277c0eb8ea91a460062006c005000e0d3c9c28005000e00f400640af8e3e1c7455b40ab8c02111c35d876d0f4e116c63f40258c0202aa006c005000e0d3c05780b3004a26f44dd89c7196a240463d8875001a27ec0958acf15aa2b44a25944d101237241ea85ab19ba13845eb827d0801003600681328167180400380b501b22012057c0050c02001c055c5b5236a18bc05580af0b6a38141be40af9a26059489040ab8c02201201ec60125fe2012012c7f302d213e42d5895080231fcc006c9bd015a509a002c00d0606080c033828f0292001437980070d9a004403785f31b5e274c4ec88e910ea050c1084017804a01ba008c00d0606080c033828f0292001c00286b9002e0a8410883b305d208f40eb8d211b12025c621400d801a042456c8b63142e001400880a9017100ce3ff9035176d00460068b6302ae001400388c3163600443948abe8023001c547810915b2285c35c89270022028405c40118226001c46186b91ad2023c059400d800a003405480c1000a003405487f3137631ec01980070d72004409280af02ae1ae46b481cd03d2023c414878f140d0046002800d01521fcc0198157000e1ae400884a9137a32d45da875902aa36f42f9946714160a2a008c9bb18f602a40ab86b91ad207340478a0700221e3c1038828802312344de8cb519c22ed43ac821d01cd00360198007000a230c008800d20fe2b2a008c0fb011600440ee400d800e0014019800d015602843f989bb19c231ec246803d01cf0a2c0e940ab800e0014461803301f600440b68f808067001401980a90156030608381c91b7a2b92055c03302ae001c00286b901560494057800502ae00cc055812b0456015405487f3137631ec4a981251792001c35c857b1ad229fc00984bd027a179c0f4814d0bde336441482e9213a21aa055c0a90fe626f400386b90156030425480a90fe626f465a8ce11376039c24685f301d20ebc40540c1938a25d44dd8c7b137a32d40548d6914fe12f40098173027a12342f385ef100e202c6828759052636f45698a2103be2b7a055ccb5289a05442f980aa8067001c00286b9151e230c4938033020e2b940218b27075216cc4e787f30eb226f47fb80ad012e2c4a019c007000a2a3c35c89270226230c11580330256015407781370b66179c3f9814d0c5a3b144dd4033800e001454786b9124e044c06080a10fe626ec63d812f00661292097c0a10fe626ec63d89bd196a0544056810c8183001c54786b9124e044c06040af815e0312060cd6914fe02ce25e83cf002502a60678073292900464e08c1a801b18cc4e48d20800b00340028149051e019c10180b30091001600880a9001a0704008800d000a066c2d78146801b0044006814904060c0c03785f30046014c00c83b31a610036008800d0153041c5b181c915ca0adc6de400d802200345ad8ad90212285c05480b98fe633840a540a9942e04245968af100b304bc313400d800e004436680b90182051c09187f3137a26ec63d8d331b9a0164115800c80b321dc06281b3039e01646a0913f104e1bf4054400d8fe626ec63d8dcd025605ac5e4857b03d2053441582e9067a00346ef41478fe627144ba89bb18f626f465a8c83000e1b342f982331126170c4058d0505263a3c56e8e471b9a28843ff8a45112e137c1a040c18fe626ec63d89bd11ce32d4569812514162cc40fd8bb51ece21dc1d4828b1b9a254c2fb87ff148a225c1488be0817316bc569812514162cc41d48aeb07b60d6c37d8248815704940568b008023001c0088149051e019c1018049015602ce183821104260d6a055c0490606080c0a48017054202cc09f8191047e014c055921a8167055c1018149017202cc0298019176a273463d848481671db445d80c1089602ca00bc149015a0f544ef8d010431004600881d9002203ec003921d002e02843f989bb038231ec050803302fe06fc50f8add05162dba019c1570065005e00881c1002203ec90e8007002e018c0c6401782ae26ec63d803300c6005c091815f1bb2053200bc9bb18f626f465a8ce1028e12340e9946f0e3a005c56e41d395be51fc02d41478ade16cca374033828e1e3c41388290c5a0f3408b8033064106fe38f8ac524362aea0cdc1230e3e027a00bcf6716de2bd41918017037e1b9a0c6c7f30b6645cc26c40638892018a008c00702ae00440c68ae515b22b5473f878f028e436a0c6c01101421fcc4de88e7196a001c0c68107015a0ea46d78bb5162617bc3ac823101b203041b283050002146433184390336074c310418d802206340eec1b303dd063600880a10fe626ec63d89bd19c2) (ReplayFast.packedGroup 6 0xf1453f8013027a111c25a8607012a4df477040258c0216d418e4009801a00140038009020e2b9458980ad137a00f45a4921f00ba2ce2004c00d000a001c366802502562b3c018944b00ba0f5456a812b13f62b4c6f185a5243e273c4de89bb138e2f5c6418cb510ea00246d68a44801334cc63d812b045a2b544fd8ad30012378c68591d103061fdc4408799105100960068005000e00f401280c50116061c1c981751f223aa46e482eb19b202f4abd8403147222c4062866d00ba069409281bd0545009601e8005001a001ca25805b00ba026c3f989bd015a009402c405d951e18042e680b50ae641bc40280df03ed016e336853d1186175c02d876d04d604e43a9820b05c6004c04a864117bd016e02c80ad122226f44ef87f3093a0f54abd84031d521e6466c82d702821e3c73b938280b3280c5808b0300b62c3202ac72901dd00f6002800d0063001c35c80118b820042013c59f002304043ab400d801a009c0a4828f00ce080c024806f002204fc2a086270421004601381490742012410180670022001433680070af618bc018823f00a600643568bb5005e275448889df132e26d441488270e720f7406d402f996a222c40387390bde058a013c011001a0014003802716ea2ce40838a2f15ca0ea40178b49136601742d2921f1b7a273c4de89c70bde17f443a803d16f61ab426090e50666228c17782cf08c603b4676403d8eb21b3439686bb070e107c5ea8a45097e131c009827f1b5a190403583cd1b020712017c005000e18bc01e89bd0e3a1fcc38f8b270b3e00bc565403d8c5e041c5728cb51b5e17bc2f3811716f6239c5728afd03a20ba42aa90e4804f003401389fb15a604ac56e803d15aa00242d2921f137a26ec4e38c83196a31ec699887523a2060c6e687f70756273c1038dac807b009c0958add001a2b4c0088005000e18bc01890db15be00f438e87f30e3e2b442cf8ab10a7a183442d8047074e081c689847508e22f1c7278055192601ac25a839103fa04f454e8012807b1ab42bd812b13f619b44de89c3137632d4445898b18f6391c6e68829104e37641ef88670e3e141428387390e82339426081b71191009e0068005000e00f40138059143e048c5b78b3116820ea402dcde30b4a487c4e789bd137633843b18cb51a16091c02d405980b205ac09280c5039e06f40af921f1a761ab44e189bb066647fc4c58c7b05da0bbc6e68dc9119a01f438f8ce5119606e202cc66d0d9a016405587f30196167c02f809a81570ea44de89bb138e320c65a8c7b10ea12247148bb51b5e37344da84e101560c8c3dd87c10e3e238445a81a51d1102ae24e8b43148a342c01940598cda282c5948b3300b21fcc38f859f15724dfc02fc53d00a2216c023863d0a3e2f1c306812700d501661d489bd1376271c65a8c7b10ea2ed46d7832310f237346e484e100fa21fc47081530e3e3a22013c00d000e1b340138b310246287c02c87f328e22bd448a89bf11d2156c0a1805f1b5d01660918a1f19c203e2013c03d00b206bc0ad80050c5e001c29e85bd0e3e027c306804703d205345e382e900d6009c6e84059800a00f40088369001a02ac02c80c10e3a1fcc59083a90d5a51bc57489df05d20a9a060c57b018101660038005001a004401e80ab01a21fcc38f83a90b7a14f4317860d00b21e4402a83db01b22aca02cca2300b22bda06cc85b008e0e9c23a8471178e393c03584b503fa04f418280130d7e087a068c005001a004401e80ab0af60da4060c66d137a32d471489c710ea26ec63d89c31316222c4738ce1246a0ea45da8dcd136a0ab4520886703a6209428285070d5a0c8c53280ff0e8102ae6428b3307523ca4317853d0b7a01541ed8aea80ab0304722403d8022003400280070d761db41c3803117aa004c01e8b4102462cc42d28dbd0bde111a01ec005000e0044018800d007a056c0028007070e01440d3403d870e1cb4366803d00aa026c3f989bd1906122467089bb0eda0e1c35d8bd50026190408b85e7012a09fc07440558d9a1cb41c3803d00aa02aa01ec66d165200f43f9871f26fe014455c40ab8156032e90f8494815726f46708c830912160c0a74055870e014629e80d0807b01444de40318eda045c35d862f0bce12d42f786030c0e0254263841104de324c3c7804d071e0e441e68e45124e069a008c00d000a001c0088b751672041c1018ae5162602b447989bd0e3a2c9c29e921f0e3e175c5a48acb0c5e011c3068afd178e01ac77a802783fa0b8c106935080230034002866d0022019c024806f0542052405689df12220e7c17580cb07aa3aa44da840319b21e742bc4011801a00c4013813305a2026c008402780620034002853d004e04ac09280c50116061c90f83930829009ea25802713f62b4c56e8acf15aa00241ea85a5243e2f5c4e789bb138e31ec43a83e31b5a03c2013d44b0cda001c01380ad122226f44ef87f30b3e0f547c88ea9080218b43c782d70c1a4b02013d44b265a2c2c5018b031602378c2d2921f004e34ec4e789bb138e33842fe8961051a31ec43a8bb702f237342bc403180aa00c4168800500aa00c4a25857b0cda02aca1380ad13be00f4a2140ab801a01540188025000d015609580550456069a018c0050b7a14f4317944b00622b7456783d50156436c56f944f0183384405cc5ef18ed))) (q (q (ReplayFast.packedGroup 6 0x3408f80b9078a175c06f87590076344c66481ab01ba1834303862d00ca273c1c8817105fe04d2032c0c11da601945a4403b807606ec06080d912b2274c6fe8e9d0afe113206fc0051b3e03740d5876d0eb20fc4006860d0c0e18b4320863d0d421f44112811501b246b44e740d981823b4c27440b9801a000c0598139015a14f41e285d701b202e406dc0050d723baa05cc98f01e600ec0dd80b9018217bc5d384e905ae37e4698403b81e600ea06cc0030bae00341e280b3027202b429e80d90d723c4c035860d0c8218f461a867d002503660798095017200ee4e78f07007652da05cc00d037602e434c81a9186a1f6c16b8ba70183382c58040b98c5a190431e8c3500261f6c16182d70e262e9c22a83588167000c05980b9017b001429e85d707a60d7c02395a9095a13cc05b40b9800a02cc00195a51b3d02ce001800d00b7001429e85d706be011c42d8f110a6611cc02d80d3170502b6001809d80ce001202dcc352556004a01dc7f3137a320c05789bb196a256463d8b0116062c246e4953b0073342c5104003803e0014006898f00b600e405087f3137a26ec4e38c83196a31ec43a80af0b1a00ec3ac80830d72398c7fb8eeb1e26000c213806b2636063c0a28d9b19b20e64532813b136a085a041c0a10fe626f465a858d0eb226ec63d803b138e21d44c78157001a30743d187d905ae3eba02dc00500720034461818901421fcc4dd8c7b007626f465a8157001a05644ac403b821a2c4a01cc0730019000e3d186330eda22ec0e58713092e000a006c01f000a0034091803b034e1c741e980ee801b001401d800d16ea1c7c565871d090e2c9a006c0c1001a2c2c5988af500722dbc02d8b4107da38246f185a501d61e5c3cc80b3045a2a5a02dc00d16160e640608b31131e0274336857b0c5e020c4e6890f1376559420191e10fe617bc0cf8b1f0b3e431201cc005001a2c2c57a82f101822cc44c7809d0cda00ec366872d1a4a2b0c01c8c7b1792020c4488cd901f900e65858a1f139a243cab2807d12b20b6c05c400d800a263c060803b001a016c05e89bb0fe6026c1e980cb0071016e002800d018200ec69280910f1e22444f08dfd19c2032c02d4091800a1db435d845b19fa1fb2006c98f013a03042bd862f001a1c7438f80bd139a243c4dd87f3015a277c04885290a4653ec5748b15289e0bc4a8e4091931e00ec2de853d01b20e640488cc081b300142438ab4815b224427f879d1e0e02b205ecc7b1792224427f86fb2a520a6457b400d800a0274317898f00761aec3b680bd13c233843f9844f0b3e0d2c29e800d0c1a01aa05ec62f0af619b44488d9b19b21e3c3ce845b0ea21d3c43384bf098a05cc009827304d202540bd806a813b030404e8b1316c607b488b8b38813b030404e898f0e3e02f406c8ab9156a446455f40d9800a121c01d40d187a60012060c00500ce001401d80c116ea1c7c54a8aca818300ec04e898f017a018c22480a111761fcc4dd8c7b09fe4f7a05ec005013a1c7457f8b1b089e0e64a7d8248813b2c2ca1e809d16b502d634e8004815f1224505405f815e362a02dcb3112be582a01dc05f26de001402d80b516ca2cfc93d964d017a1fcc90f8395165e00ec02040bda7a6286c58489bd1376271c0598cb518f621d49c9895909fe36b405cc4e1148902d602d8717143e2c2ca1e8b41073249ecb2680b51662169490f8cdd139e26ec4e380b300ee31ec43a88d9080102d619b800481670f545eb40ad936a04c203fc0050b9208a203ec5fd216d016e02d857b00be263c03e8b6516da2c245798b2f07320bc493d964d00fe2d64059800501561fca03fd177025101f661d805f131e016c1aa871715ea593403f85bd0a7a01f2055c61b10b501f633683990af618bc03e89cd121e5594048c0b9080501fe5988a1f16b616bc03f407d87c20bc463d8bc900fa29ca041cb0b15ea0f841788c7b17920e8c03ed1c519b201f203fc7f3138a25d44dd8c7b137a32d464189c70e2e2c2c5ad8b312ada08cc2f990d523f63414ab886ed0dce1b5c36c86cf10d2184c2af88290fce223415c82bd110d01f61f4886680b7001402d80678c02511a02fc1230e2e02c202dd27b2c9a00f60c48004804b0c2400240118be60c0a006c6030eee086a004c62f094d001e223838100250016211801f000a001c00680250012001c002800d00ce016c01e816f02e6052415080ad13be244417582030d7219b4008805d027e01bc2d18541023a0f549128f9100be3aa201ec149054202b448882030a7a00f42f7809503c20f54912878f05ae11b202dc00900b60a8202fd2d1147240d202dc009001a30d40a48067015a23cc101800704220954557403d8a7a052405689df1222080c2eb83d51f224b443168c768013001c0068005004a0022018c22324fd009635c805d004a190409e8031088e12d43039336806306a409e8641011a14f42eb8cc90c1a1a646498d130c06025402c8753099612d2012c05d186a00c402d8013004a181c04a8d1305be1f6434987da804b30d435c8013004a00f404186b91a26572419d405b8d7214d431e803d151a025202cc29f03d500f635c85e70bca04dc99b40318a7a175c66486b91ad600c2012c6b90c5e35a401289c1006204f422382150c0e1e8c3b6841080631ae403f8090804b009435c8d690c5e) (ReplayFast.packedGroup 6 0x54ec013402b95e62cfc5b383ab004f03ac01c4001800a0bf40004015801e001c001800924f60f1400a40218eb204e407940158ad216949424001822e0002007c0070412055c003800300122e5493d815901521fcc4de8cb5100e4c5439281211571002600280e10ba256642ba81130c1210ec035939103ea0c140344007800e02c400480bb00860352004c0bb000a0094084810700060624092806103d2053484989bd1376271c6418c7b1792005443a8d3f1ec234044148cd900e618b40ae81af0146045c0364007801e002462380050006001c07982fd0082124cb26808302221fcc4e789bd13760eb41d58c83196a31ec69980af08f6030c2fd86e700421c8ca4b8b6715e62cfc31d8541248e085a010cc7b15d22c5c5908f171a16085a003c00505fa556408b80950003000400384bf02310026002800305fa003c020835f008e010c2eb853d2b4a216cad484ad00d6106404a83c7001200ac0288f93004e071498381f102360ca40638391000a03cc02385d70a7a12b4213804300060bf402084a1004219a42a085631a0e2022015c62f0bc90086002804300060bf402084a100ca0972004c00506be011cad495a500d6010c0048117004e0142007c00f00425254015849301661fcc65b847a805752540ab8493016659343f9821d137a1d640494021800a0d7c00182fd001a46bc03383912412029c0798493139d003e0028003091606240188a2f16da07b457e8b39056e2d8c2ee8021137a26ec4e28c83196a2f244ba80871c8e46dc405847b0eca01dc3998391022e22844a1800f19ae00ac36983cd034215042a29150806300141af80472b5206240ab800305fa0204042803f01e6016c03980311e2209ec0c983910c2e273c4e684ab18f63f6c1fb84b080b7016c23d89d319c2040a01fc0050006045c03a80050006045c17e803f187a4a9c66b8cdb07ea12d40cb874b0e9a131c3a3807b082102160028189165e2cb42508aeb00e6531c24f40818152297a03ac277129e1b24904877108c1016e98a8717034500fe00280030722482429c8003022e1dc425f83bd0fae12d42f7878f0c5a0bea01ac00505fa44ec01f80d305cd000e00f8002804f180c31e84b70985000e0028003068e00d45ca898f0bba0184013805b01b602147318d6d03fe33f43ac8d130832176419881ab1ffe0e440e194a50c5a260202dc003006a009c5ca849300870014ad2805b1b3e02f2013c005000601842ee898f172a00d40ab8075008612ac01384931b36398c4ef8759196a1632021c00500ea000c5ca8061068e009c02180851cc635b40ff912719fa1d6420c85d9066200fc2ce83910c5a5292021c07d0f1e1e8c079804280fb001489d845919fa034c03e818526b101f603e87df0fae0b8c04080b680fb104c29f4075800a000c5ca8061068e01cc0c483d3008e12ac0188f112b52366c13c89df196a163460e87590e1d010e0598d30807f03d401f95c5186a295a01ac00500060d1c5ca804300690196055800480c30d440a640439a4a07fc3838b991dd61764621833102c2070c280403580060d440304027800a000c5ca8a950312124a006c0350009000e00f8003001a009c02180ef020e022c0a6818705e20194092807523c10196002800d0016036c35c8a8f00d6038c0898577088603040ca82fe8087000c013800d11860494083808b02d61bcc0a682f100860f1406281bd243e03ac8ff8c0f137a26ec31c8c7b179201948e290070a8e1ad452c4075887e26ea013c003016202ec00181070162022c00686f3004e049402183c5018a073c90f89bb18f62f240a682f100ca1a9c45b4043804e000c083808b001a02a43f989bb18f62f247548f910f1e06cc971820d02f9009e001808b001a0274083814d00e6071c0d98c0e8007007c021800301ae003435c807d0136009c4e780a10fe626f465a800312b201d2050c0050722398c0ff80a08137000c2c694951b6501f600280430006035c0068d190016036c35c87591cc6036401387f3137a26ec4808c7b1792263c04d8a2f16262dec59c8afd045a0e643b082f11c1a0dbc06f8cb500f9037e3e083d0813700147fb8e630d7220a43c791f325ca13348e18226804f009c04d40d982ae339c4d240d7800a003402186b90006036c0058a8f00d6038c08985770ae6110c2cf87f3137a32d406081f905fe41bc1c88759101103060028cfd026a188439f84c3299a164c0cc94508173150407840a19a9e344a005c0db0c661b8c0054043803e010c001800d017202844de87f30107020c04d40a181e632d405088088173010c07980030172019c4e780a18732178a033c00500ce028205cc005008603cc001800d0bc60e644ac89cf139a31ec033859f035a16cc20584bb164d02ce98a87232a09020e2cf810f015102060028d9f0f461b0453f8d6908b244ec885801301ae04b2021c003041200343d1801f0d82000c02183f10076020404d80830fe626ec63d8d9b0c5a0e72056c7a30d820e72040c0050f461b04656913b14fe116495e8cfd097a03dc3238597033a042c310403b800a1e8c01d8d9f0ee6038c08985771896577c20c86e3141900ee002803b0f461b043a7875108b6451467e8221141a0204111899d0dc5019617883e1238a0fa448b403b800a1e8c36086652276176a001c01f000a000c29e80ad0166)) (q (ReplayFast.packedGroup 6 0x17f400c855d088e109c21684a308ee11cc00982ab004e00bc4f089df196a00b43ca953b005100be001805b009a0ecc108820319b2372400d88490dce00dc8eb953a804f075c0ed947901490076001804d00b60fbc11f83b3042201bc09f85410406011400e842d0ab234c47638e750f321e5c31d80be803b000c02683ef047e0ecc108813f0406011400c847b1d8e274c2bf89468033000c026805b0766084409f806f0bf617f400c86df045e078c11a80390dce22cc00d89e113ce37f443a83630685006e0018203007e121200cc003009a0ecc09f820312f6261463d8875090a33646e482db0f3200e44344017800601341f782a107f2475c00d40158006013400280430bae14f400f8203005604e41508d9f07d63b4a008c00b001f0444002400b809a000c00f800700de0c0c01185f308f627344eb8c7b12ea002c006c04d000601bc18185f3040604fc1658017019e0ff2005c04d0006001c011801f00de0c0c2f9847b139a31ec0ab8203008a0014039816f090a1c9c3c7830708b200d403e4007803e000c02683b30422080c0028007151e036c03580310d72044c2bb844300c211ac0058053012e0a841fc843f139a2562005c005000e002600e800a800f007c04e8003001a001c18380450012095a006c04d0006001c125821104060a841ea839902ae00140ac8959294a273416585bb0111001e04e804d0006001c1018005007a055c007803300b200341d98391059652943ac821d00a5003e001804d007a0014150800f13be32d401d801a801f000c10182a107aa055c18180051a0204fc03e878f1121001600f800304060124008813f00960014037854100d208fc02980190006013402d86ad00de00cc1b4820304220ecc2428d3126e6277c2fd85fd05e632d444588090e760e441d582530dce07540c940058006012c0078049000a0c1c01381b080230134001800f040601240258015047e014c00c86ad008e01bc1d98d31005e0042023c003001e012c0248005008e0c1a025c00305420194026800304060a841ea8399001e012435d876d00ce0c1c108824b07f20f6410982511ba1011e390806302dd003e0018049008a003c3654039809a016c2fd85fd0dd9003e001804900960174034805300aa011410180190e3205bc11f806d0a7a00cc003805110b6011c2eb8367017a0ecc242808d0c7a147c20c8d990fb6279c91b81c505ae21d40cf800f080a0e4401c406d800604fc03785410d4a0262034c0030056008a02ec04b00060114004869480ab000c02a804b009201143528203076600be001804d009218bc015823f00a6006427f802f13bd0156001804500921b2c001804d0606012c01982030766003403780230be6014c00c8d308097000c0258003009a016c02a806f04060a841ea839900920114352805d027e15041fc83fb06e60f5c4e6863b0c72240c4f089591c8e0db44488077057221a202ec00300aa017402480450b8218bc346853d10b6011c2568419078e36642f2405580060a84032805500bb000c150806500920114011805d0d950196001804d0406014c00c8f3080bb000c022803d0d1901563008049008a015403f868c80b7000c147404d8006052201fcdc9102d009e2248027006301340328d130169007635c80670eda00ac0ab8154802b1db435d8bd500ce045c0158031003a12f425a84e700b5001600a8005049e344c026805c804f009c2bb402b807e00ac0198117036a00fa013c60902260174013806a800b081400240679a4a0012032cc230009018667e800480bf3464002405da722001202dd209000901668e6800480ab1994002404d81c6001201cc329000900ce17e8004804b0094066402b876a0012013c201000900560ff8004801f07c4002400786be0012001c01f000a00540038003013a003c35c80411dd600aa007c005001e000c17e8007004e066a00ac00500060bf40038027001e027c00a8054806300140ab82fd0d76045c5ea8105009a12f43a584b4801f0014007800305fa001c013805f01b600c402e802b9a32000601580951fee0004193850080630014003800305fa009c007805f0d72036c06c802b800a1db468983b7026e037417f8f6a804f00141af8618801f00140138003000e0f4c02081d9000a000c0038027005614f42eb866d07a62e5424782fd00621fcc4de89bb138e00e46418cb518f621d42448e47006620a4415878f0c5a0244306800f1a261af435f87db060a016417282c505820e3a018c0050006001c0138041005614f42eb83d3172a123c01894610e3e032c55c40418d72036c007803f812a0002019c3dd07be0f6c5768d0b006602e2018c005138e21d44dd8c7b00062e5400382fd006206ea01cc005138e21d44dd8c7b00062e5400382fd15d600c61ed8d3f105218b43c7860d1a261f6c16b805908020e44322402b8c5e12e2013c00700060056002815707a60bf400a876d0d76450408b8f33020a034c54f87a6802b00140ab83d305fa003c35e86bf12f20c14034862129b23e64ae2920920be13b4333400f800a3c4c775920900d604dc06e82ff29b1001e00380c9000e08240078007002a13a45ca87f3137a32d4001800924f60f14013880708f61d6409c4027972a1fcc4de8c83015e26ec63d8cb5000617bc00080f3139e15a40158c7b172a1c945598ac51576) (q (ReplayFast.packedGroup 4 0x7c0268003000e008c029806f060617cc40389cd18f6080c008804d000600140058157000e008c029806f060617cc40389cd18f6275c4ba800d0d72004c04783a5204e4b947ff87df140e08ec0274013809a000c002800b000e008c029806f060617cc40389cd18f6275c4ba800d04061ae467b80118f1e1212005c003009a002c00f8203008a001c03780050de6004409f8541002605bc03c85a304220ecc00b872d0d821e8c015801505420c1c125801904a61d443ac92d71da63cc40c08639057201c200cc04d00060a841cc83f9042227741b682d9120624041bf89df19b1005e001804d0766084403785410406011411f805307de00642fd85fd002e54ec4e989cd1dca22e463d856305ea006c44b8024802f000c02d821100de150439986e71136006c4f089df1dca00b40128562802b000c0268211003e04fc10180050de61cb401582a107f20e6400a875925ae25647698f310302273431c807111fe0ae41b64015800a1e8c056816700ad004e0268003000e01bc008813f0a82007c005866d040601140028043060e008410883b30496005411f83ef002e007400980198006013402d83ef047e01bc2a0804508f634c476389d30f321e5c31d841d1091004e001804d04960844183853d000a001c037813f0a82007c33685ef0bf6) (ReplayFast.packedGroup 2 0x3e001c006800b000a036c008805f0002000c026800900a608fc1d9800700de003c09f854104060a841fc839912b23cc44e989cd117223fc39b836c80130014004800a80230134001800b000a036c35c8f1300d6003429e82030bae0104068860d054218b476987590272014a007c00f001b))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458773 : (runProg 6 (evenMask 217) (s2458773,get4 s2458773 0) p2458773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h45 h52 h58 h59 h61 h64 h76 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z527 76)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458773 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3104 u116 116) u122 122),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z889,(R Z3910 u91 91),Z889,Z889⟩,(R (R u32 Z1609 32) u64 64),Z2356⟩,⟨⟨(R u71 Z302 71),Z3375,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1060 6),Z3987,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1789,(R Z2461 u64 64)⟩,⟨⟨(R u76 Z559 76),Z3591,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R u121 Z1252 121),Z4079,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1968 7),Z2613⟩,⟨⟨(R u7 Z701 7),Z3780,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1468,Z4167,Z1468,Z1468⟩,Z2183,(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z35,(R Z3210 u122 122),Z35,Z35⟩,⟨Z928,Z3928,Z928,Z928⟩,(R u65 Z1682 65),Z2376⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3424,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),Z4005,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1838,Z2487⟩,⟨⟨Z580,Z3633,Z580,Z580⟩,⟨Z1300,Z4108,Z1300,Z1300⟩,(R u71 Z2004 71),(R u52 Z2657 52)⟩,⟨⟨(R u32 Z749 32),Z3816,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1490,Z2224,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3262 u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,(R Z3949 u91 91),Z983,Z983⟩,Z1725,Z2409⟩,⟨⟨(R u65 Z408 65),Z3491,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),Z4041,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,(R u121 Z2525 121)⟩,⟨⟨(R Z627 u69 69),Z3689,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1346 u59 59),Z4126,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2067 57),(R Z2726 u61 61)⟩,⟨⟨Z814,Z3861,Z814,Z814⟩,Z1526,(R u76 Z2256 76),Z2850⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3320,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),Z3967,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1757,Z2429⟩,⟨⟨(R u76 Z463 76),Z3550,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u120 Z1196 120),Z4060,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1925 6),Z2573⟩,⟨⟨(R u70 Z667 70),Z3746,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1416,Z4145,Z1416,Z1416⟩,(R Z2140 u58 58),Z2761⟩,⟨⟨Z856,Z3883,Z856,Z856⟩,Z1547,Z2306,(R u120 (R Z2911 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z3916,Z896,Z896⟩,(R (R u32 Z1613 32) u64 64),Z2360⟩,⟨⟨(R u71 Z310 71),Z3382,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z3993,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1798,Z2467⟩,⟨⟨(R u76 Z565 76),Z3601,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1269,Z4083,Z1269,Z1269⟩,(R u7 Z1977 7),Z2639⟩,⟨⟨(R u71 Z714 71),Z3787,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1477 u125 125),(R Z2194 u59 59),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z950 u91 91),Z3934,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1695,Z2380⟩,⟨⟨(R u1 Z373 1),Z3443,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,Z4011,Z1105,Z1105⟩,(R Z1849 u116 116),(R u57 Z2496 57)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3642,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R Z1317 u122 122),Z4113,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2016,(R u52 Z2667 52)⟩,⟨⟨(R u76 Z772 76),Z3825,(R u76 Z772 76),(R u76 Z772 76)⟩,(R u32 Z1494 32),Z2229,(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z190,Z3293,Z190,Z190⟩,⟨(R Z999 u116 116),Z3955,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1733,Z2413⟩,⟨⟨Z431,Z3501,Z431,Z431⟩,⟨(R u71 Z1148 71),Z4046,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z638 6),Z3696,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1376 32),Z4131,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u57 Z2080 57),Z2739⟩,⟨⟨(R u65 Z828 65),Z3866,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1531 u96 96),Z2260,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3327,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z3973,Z1034,Z1034⟩,Z1769,Z2433⟩,⟨⟨Z490,Z3566,Z490,Z490⟩,⟨(R u57 Z1220 57),(R Z4065 u91 91),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1941 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3754,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1428,Z4150,Z1428,Z1428⟩,Z2154,(R Z2776 u56 56)⟩,⟨⟨Z866,Z3895,Z866,Z866⟩,Z1553,(R Z2326 u125 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3198,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3920,Z903,Z903⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3388,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),(R Z3997 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1804,Z2473⟩,⟨⟨(R u76 Z570 76),Z3615,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨Z1286,Z4088,Z1286,Z1286⟩,(R u71 Z1991 71),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3801,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2203,Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3237 u59 59) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z958 52),Z3938,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1707,Z2388⟩,⟨⟨(R u1 Z382 1),Z3469,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),Z4032,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1864,(R u57 Z2503 57)⟩,⟨⟨Z610,Z3651,Z610,Z610⟩,⟨(R Z1321 u122 122),Z4117,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2042,Z2704⟩,⟨⟨(R u1 Z795 1),Z3837,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2237,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z3301 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1003 u116 116),Z3959,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1744,Z2418⟩,⟨⟨(R u76 Z448 76),Z3517,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u71 Z1155 71),Z4051,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),(R u52 Z2545 52)⟩,⟨⟨(R u6 Z647 6),Z3712,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1382 32),(R Z4135 u45 45),(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2121,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z835 65),Z3875,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1536 32),(R u76 Z2264 76),(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3335,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z3977,Z1041,Z1041⟩,Z1774,Z2439⟩,⟨⟨(R u76 Z501 76),Z3572,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u57 Z1229 57),(R Z4069 u91 91),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1949 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z682,Z3759,Z682,Z682⟩,⟨(R Z1452 u61 61),Z4155,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2164 u105 105) u122 122),(R u120 Z2782 120)⟩,⟨⟨Z873,Z3900,Z873,Z873⟩,(R (R Z1582 u91 91) u96 96),Z2340,(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3205 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3924,Z916,Z916⟩,(R u65 Z1670 65),Z2369⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3413,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z4001,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,Z2483⟩,⟨⟨(R u76 Z576 76),Z3619,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1294 u58 58),(R Z4104 u45 45),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1999 71),(R u52 Z2650 52)⟩,⟨⟨(R u71 Z730 71),Z3809,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1485 32),(R (R Z2220 u105 105) u123 123),Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3257,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z3945,Z972,Z972⟩,Z1718,Z2399⟩,⟨⟨(R u65 Z396 65),Z3481,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),Z4037,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1881,(R u121 Z2516 121)⟩,⟨⟨Z618,Z3665,Z618,Z618⟩,⟨Z1339,Z4122,Z1339,Z1339⟩,(R u120 Z2049 120),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3854,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,Z2252,Z2845⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3313 u96 96),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z3963,Z1013,Z1013⟩,Z1749,Z2422⟩,⟨⟨Z454,Z3524,Z454,Z454⟩,⟨(R u32 Z1168 32),Z4055,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1920 6),(R u52 Z2554 52)⟩,⟨⟨(R u6 Z653 6),Z3719,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1390,Z4140,Z1390,Z1390⟩,Z2128,Z2753⟩,⟨⟨Z847,Z3879,Z847,Z847⟩,(R u32 Z1540 32),(R u76 Z2268 76),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3352,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z3983,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1780,(R Z2456 u64 64)⟩,⟨⟨(R Z526 u91 91),Z3578,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1235 57),(R Z4074 u91 91),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1958,(R u52 Z2600 52)⟩,⟨⟨(R u7 Z694 7),Z3773,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1457,Z4160,Z1457,Z1457⟩,(R Z2169 u122 122),Z2786⟩,⟨⟨Z880,Z3906,Z880,Z880⟩,(R u32 Z1590 32),Z2345,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3158,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z892,Z3911,Z892,Z892⟩,(R (R u32 Z1610 32) u64 64),Z2357⟩,⟨⟨(R u71 Z303 71),Z3376,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z3988,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1794,Z2462⟩,⟨⟨(R u76 Z561 76),Z3593,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨(R u121 Z1260 121),Z4080,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1971 7),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3782,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1471,Z2188,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3211,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3929,Z931,Z931⟩,(R u65 Z1685 65),Z2377⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3425,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z4006,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1846 u116 116),Z2488⟩,⟨⟨Z583,Z3635,Z583,Z583⟩,⟨Z1307,Z4110,Z1307,Z1307⟩,Z2005,(R u52 Z2661 52)⟩,⟨⟨(R u32 Z755 32),Z3817,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1491,Z2225,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z988,(R Z3950 u91 91),Z988,Z988⟩,Z1727,Z2410⟩,⟨⟨(R u65 Z411 65),Z3495,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z4042,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1890,(R u121 Z2528 121)⟩,⟨⟨(R Z628 u69 69),Z3690,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1347 u59 59),Z4127,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2072 57),Z2729⟩,⟨⟨(R u65 Z821 65),Z3862,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1528 u96 96),Z2257,Z2858⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3321,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z3968,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1760,Z2430⟩,⟨⟨Z466,Z3557,Z466,Z466⟩,⟨(R u120 Z1202 120),Z4061,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1935 70),Z2574⟩,⟨⟨(R u70 Z668 70),Z3749,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u76 Z1417 76),Z4146,(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R Z2141 u58 58),Z2762⟩,⟨⟨Z858,Z3884,Z858,Z858⟩,Z1549,Z2311,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z3917,Z897,Z897⟩,Z1640,Z2361⟩,⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z3994,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1799,Z2468⟩,⟨⟨(R u76 Z566 76),Z3602,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1272,Z4084,Z1272,Z1272⟩,(R u7 Z1978 7),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3789,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),(R Z2195 u59 59),Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3935,Z951,Z951⟩,Z1698,Z2381⟩,⟨⟨(R u1 Z376 1),Z3445,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,Z4012,Z1110,Z1110⟩,(R Z1850 u116 116),(R u57 Z2497 57)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3644,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨(R Z1318 u122 122),(R Z4114 u45 45),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2022,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u76 Z778 76),Z3830,(R u76 Z778 76),(R u76 Z778 76)⟩,(R u32 Z1496 32),Z2231,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z3295 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1000 u116 116),Z3956,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1736,Z2414⟩,⟨⟨Z440,Z3505,Z440,Z440⟩,⟨(R u71 Z1150 71),Z4047,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1901 u69 69),Z2537⟩,⟨⟨(R u6 Z641 6),Z3707,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1377,(R Z4132 u45 45),Z1377,Z1377⟩,Z2117,Z2742⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1533 u96 96),Z2261,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3328,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z3974,Z1035,Z1035⟩,Z1771,Z2434⟩,⟨⟨Z493,Z3568,Z493,Z493⟩,⟨(R u57 Z1223 57),(R Z4066 u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1944 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3756,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1449,Z4151,Z1449,Z1449⟩,Z2156,(R Z2779 u56 56)⟩,⟨⟨Z868,Z3896,Z868,Z868⟩,Z1575,(R (R Z2327 u105 105) u125 125),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3199,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z3921 u45 45),Z907,Z907⟩,(R u1 Z1653 1),Z2366⟩,⟨⟨Z315,Z3390,Z315,Z315⟩,⟨(R u6 Z1077 6),(R Z3998 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u52 Z1811 52),Z2475⟩,⟨⟨(R u76 Z572 76),Z3616,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R Z1291 u58 58),Z4089,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1993 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3803,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1482 32),Z2214,Z2818⟩⟩,⟨⟨⟨Z88,Z3245,Z88,Z88⟩,⟨(R u52 Z960 52),Z3940,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1710,Z2389⟩,⟨⟨(R u1 Z383 1),Z3470,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1120 7),(R Z4033 u91 91),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1874 u5 5) u45 45),(R u57 Z2505 57)⟩,⟨⟨Z612,Z3656,Z612,Z612⟩,⟨Z1325,Z4118,Z1325,Z1325⟩,(R u120 Z2043 120),Z2707⟩,⟨⟨(R u1 Z798 1),Z3839,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,Z2240,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3302,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z3960,Z1004,Z1004⟩,Z1745,Z2419⟩,⟨⟨(R u76 Z450 76),Z3519,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u71 Z1156 71),Z4052,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1914 6),Z2547⟩,⟨⟨(R u6 Z648 6),Z3713,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1384,(R Z4137 u45 45),Z1384,Z1384⟩,Z2122,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z837 65),Z3876,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1537 32),(R u76 Z2265 76),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3337,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1043,Z3978,Z1043,Z1043⟩,Z1775,Z2442⟩,⟨⟨(R u76 Z504 76),Z3574,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u57 Z1231 57),(R Z4070 u91 91),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1950 70),Z2594⟩,⟨⟨Z686,Z3760,Z686,Z686⟩,⟨(R Z1453 u61 61),Z4156,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2166 u105 105) u122 122),(R u120 Z2783 120)⟩,⟨⟨Z875,Z3901,Z875,Z875⟩,(R (R Z1583 u91 91) u96 96),Z2341,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3206 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z3925,Z919,Z919⟩,(R u65 Z1673 65),Z2371⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z4002,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1830,Z2484⟩,⟨⟨(R u76 Z577 76),Z3620,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1295 u58 58),Z4105,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2000 71),(R u52 Z2651 52)⟩,⟨⟨(R u71 Z732 71),Z3810,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R Z2221 u123 123),Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z3946,Z978,Z978⟩,Z1721,Z2401⟩,⟨⟨(R u65 Z399 65),Z3483,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z4038,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,(R u121 Z2519 121)⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,⟨Z1343,(R Z4123 u45 45),Z1343,Z1343⟩,(R u120 Z2051 120),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z808 1),Z3858,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R u76 Z2253 76),Z2846⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3317,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1017,Z3964,Z1017,Z1017⟩,Z1751,Z2424⟩,⟨⟨Z457,Z3545,Z457,Z457⟩,⟨(R u32 Z1174 32),Z4056,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1921 6),(R u52 Z2557 52)⟩,⟨⟨Z656,Z3721,Z656,Z656⟩,⟨(R u32 Z1393 32),Z4141,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2130,Z2758⟩,⟨⟨Z849,Z3880,Z849,Z849⟩,(R u32 Z1541 32),(R u76 Z2269 76),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3355,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z3984,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1783,(R Z2458 u64 64)⟩,⟨⟨(R u76 Z555 76),Z3579,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1237,(R Z4075 u91 91),Z1237,Z1237⟩,(R u7 Z1962 7),(R u52 Z2601 52)⟩,⟨⟨(R u7 Z695 7),Z3775,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1460,Z4161,Z1460,Z1460⟩,Z2170,Z2787⟩,⟨⟨Z882,Z3907,Z882,Z882⟩,(R u32 Z1593 32),Z2346,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3178,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z3912,Z894,Z894⟩,(R (R u32 Z1611 32) u64 64),Z2358⟩,⟨⟨(R u71 Z308 71),Z3378,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z3991,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1795,Z2464⟩,⟨⟨(R u76 Z562 76),Z3594,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨(R u121 Z1261 121),(R Z4081 u45 45),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1973 7),Z2632⟩,⟨⟨(R u7 Z704 7),Z3783,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1475,(R Z2191 u59 59),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3231,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3930,Z937,Z937⟩,(R Z1687 u105 105),Z2378⟩,⟨⟨Z368,Z3427,Z368,Z368⟩,⟨(R u70 Z1102 70),Z4009,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1847,(R u57 Z2490 57)⟩,⟨⟨Z586,Z3637,Z586,Z586⟩,⟨Z1309,Z4111,Z1309,Z1309⟩,Z2011,(R u52 Z2662 52)⟩,⟨⟨(R Z761 u12 12),Z3823,(R Z761 u12 12),(R Z761 u12 12)⟩,(R u32 Z1492 32),Z2226,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3291,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z989,Z3951,Z989,Z989⟩,Z1730,Z2411⟩,⟨⟨(R Z417 u105 105),Z3498,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1144 71),Z4043,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1892,(R u121 Z2529 121)⟩,⟨⟨Z633,Z3691,Z633,Z633⟩,⟨(R Z1348 u59 59),Z4129,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2074 57),Z2730⟩,⟨⟨(R u65 Z824 65),Z3863,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1529 u96 96),(R u76 Z2258 76),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3323,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1028 u5 5),Z3969,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1763,Z2431⟩,⟨⟨Z472,Z3563,Z472,Z472⟩,⟨(R Z1210 u96 96),Z4062,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1938 70),Z2577⟩,⟨⟨(R u70 Z670 70),Z3750,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u76 Z1421 76),Z4147,(R u76 Z1421 76),(R u76 Z1421 76)⟩,(R Z2142 u58 58),Z2770⟩,⟨⟨Z860,Z3885,Z860,Z860⟩,Z1550,(R (R Z2323 u105 105) u125 125),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3183 u58 58) u61 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3918,Z898,Z898⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨(R u71 Z312 71),Z3385,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z3995,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,Z2469⟩,⟨⟨(R u76 Z568 76),Z3613,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1274,Z4085,Z1274,Z1274⟩,Z1979,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3792,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1479 u125 125),(R Z2196 u59 59),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3235 u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z3936,Z952,Z952⟩,Z1701,Z2382⟩,⟨⟨(R u1 Z377 1),Z3446,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1113 7),Z4013,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1851 u116 116),(R u57 Z2499 57)⟩,⟨⟨Z607,Z3645,Z607,Z607⟩,⟨(R Z1319 u122 122),Z4115,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z2034 u56 56),Z2700⟩,⟨⟨(R Z789 u96 96),Z3833,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1497 32),Z2234,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3296,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1001 u116 116),Z3957,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1741,Z2415⟩,⟨⟨(R Z442 u12 12),Z3510,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u71 Z1152 71),(R Z4048 u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1902 u69 69),Z2541⟩,⟨⟨(R u6 Z642 6),Z3708,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1379,(R Z4133 u45 45),Z1379,Z1379⟩,Z2118,Z2745⟩,⟨⟨(R u65 Z832 65),Z3873,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,(R u76 Z2262 76),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3331,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z3975,Z1037,Z1037⟩,Z1772,Z2435⟩,⟨⟨(R Z495 u12 12),Z3569,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u57 Z1225 57),(R Z4067 u91 91),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1946 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3757,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1450 u61 61),Z4152,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2158,(R u120 Z2780 120)⟩,⟨⟨Z871,Z3897,Z871,Z871⟩,Z1576,(R (R Z2328 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3200,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z3922 u45 45),Z909,Z909⟩,(R u1 Z1656 1),Z2367⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3410,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z3999,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1821,Z2477⟩,⟨⟨(R u76 Z574 76),Z3617,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1292 u58 58),Z4102,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1994 71),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3805,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1483 32),(R (R Z2217 u105 105) u123 123),Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3246,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z964 52),Z3941,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1715,Z2390⟩,⟨⟨(R u1 Z386 1),Z3472,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z4034,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1876 u5 5) u45 45),(R u57 Z2506 57)⟩,⟨⟨Z613,Z3661,Z613,Z613⟩,⟨Z1328,Z4120,Z1328,Z1328⟩,(R u120 Z2045 120),Z2710⟩,⟨⟨(R u1 Z802 1),Z3840,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,Z2250,Z2843⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z3304 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1008,(R Z3961 u45 45),Z1008,Z1008⟩,Z1746,Z2420⟩,⟨⟨(R u76 Z451 76),Z3521,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1158,Z4053,Z1158,Z1158⟩,(R u6 Z1915 6),Z2548⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1386 32),(R Z4138 u45 45),(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2124,(R Z2751 u125 125)⟩,⟨⟨Z840,Z3877,Z840,Z840⟩,(R u32 Z1538 32),Z2266,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3339,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1045,Z3981,Z1045,Z1045⟩,Z1777,Z2444⟩,⟨⟨(R u76 Z507 76),Z3575,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R u57 Z1232 57),(R Z4071 u91 91),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1951 70),(R u52 Z2595 52)⟩,⟨⟨(R u7 Z688 7),Z3762,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1454 u61 61),Z4157,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2167 u105 105) u122 122),Z2784⟩,⟨⟨Z876,Z3902,Z876,Z876⟩,(R (R Z1585 u91 91) u96 96),Z2342,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3207 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z3926,Z921,Z921⟩,(R u65 Z1676 65),Z2372⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z4003,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1832,Z2485⟩,⟨⟨(R u76 Z578 76),Z3623,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1296,Z4106,Z1296,Z1296⟩,(R u71 Z2002 71),(R u52 Z2655 52)⟩,⟨⟨Z735,Z3811,Z735,Z735⟩,Z1487,(R (R Z2222 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z979,Z3947,Z979,Z979⟩,Z1722,(R Z2404 u45 45)⟩,⟨⟨(R u65 Z402 65),Z3486,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1129 7),(R Z4039 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1884,(R u121 Z2522 121)⟩,⟨⟨Z622,Z3683,Z622,Z622⟩,⟨(R Z1344 u59 59),Z4124,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u120 Z2054 120),Z2723⟩,⟨⟨(R u1 Z809 1),Z3859,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1517,Z2254,Z2847⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3318,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z3965,Z1019,Z1019⟩,Z1752,Z2425⟩,⟨⟨(R u76 Z459 76),Z3546,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R Z1186 u56 56),Z4057,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1923 6),Z2560⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1399 u12 12),Z4142,(R Z1399 u12 12),(R Z1399 u12 12)⟩,Z2135,Z2759⟩,⟨⟨Z850,Z3881,Z850,Z850⟩,(R u32 Z1543 32),Z2270,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3372,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),(R Z3985 u91 91),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1784,(R Z2459 u64 64)⟩,⟨⟨(R u76 Z556 76),Z3587,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R u121 Z1249 121),(R Z4076 u91 91),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1965 7),Z2606⟩,⟨⟨(R u7 Z697 7),Z3776,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1462,Z4165,Z1462,Z1462⟩,Z2171,Z2788⟩,⟨⟨Z884,Z3908,Z884,Z884⟩,(R u32 Z1599 32),Z2348,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z3915,Z895,Z895⟩,(R (R u32 Z1612 32) u64 64),Z2359⟩,⟨⟨(R u71 Z309 71),Z3380,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1067 6),Z3992,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1797,Z2466⟩,⟨⟨(R u76 Z563 76),Z3596,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R Z1263 u91 91),Z4082,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1976 7),Z2633⟩,⟨⟨(R u7 Z706 7),Z3786,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1476 u125 125),(R Z2193 u59 59),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z945 u91 91),Z3933,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1693,Z2379⟩,⟨⟨(R u1 Z370 1),Z3441,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z4010,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1848 u116 116),(R u57 Z2493 57)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3641,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1312,Z4112,Z1312,Z1312⟩,Z2013,(R u52 Z2663 52)⟩,⟨⟨Z769,Z3824,Z769,Z769⟩,(R u32 Z1493 32),Z2228,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R u120 Z3292 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z998,Z3952,Z998,Z998⟩,Z1731,Z2412⟩,⟨⟨Z421,Z3500,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4045,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1895,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z635 6),Z3694,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1375,Z4130,Z1375,Z1375⟩,(R u57 Z2078 57),Z2736⟩,⟨⟨(R u65 Z826 65),Z3864,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1530 u96 96),(R u76 Z2259 76),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3324,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z3970,Z1032,Z1032⟩,Z1768,Z2432⟩,⟨⟨Z474,Z3564,Z474,Z474⟩,⟨Z1216,(R Z4063 u91 91),Z1216,Z1216⟩,(R u70 Z1940 70),Z2586⟩,⟨⟨(R u70 Z673 70),Z3752,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4148,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R Z2143 u58 58),Z2771⟩,⟨⟨Z863,Z3886,Z863,Z863⟩,Z1552,(R (R Z2325 u105 105) u125 125),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3184 u58 58) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z3919,Z900,Z900⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨(R u71 Z313 71),Z3386,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z3996,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1801,Z2472⟩,⟨⟨(R u76 Z569 76),Z3614,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1277,Z4087,Z1277,Z1277⟩,(R u71 Z1988 71),(R Z2643 u116 116)⟩,⟨⟨(R u71 Z721 71),Z3794,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1480 u125 125),Z2201,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u52 Z955 52),Z3937,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1704,Z2387⟩,⟨⟨(R u1 Z379 1),Z3452,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4014,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,(R u57 Z2502 57)⟩,⟨⟨Z609,Z3647,Z609,Z609⟩,⟨(R Z1320 u122 122),Z4116,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u120 Z2040 120),Z2701⟩,⟨⟨Z792,Z3835,Z792,Z792⟩,Z1499,Z2235,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z3298 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1002 u116 116),Z3958,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1742,Z2416⟩,⟨⟨(R Z443 u12 12),Z3512,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u71 Z1153 71),Z4049,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,(R u52 Z2542 52)⟩,⟨⟨(R u6 Z644 6),Z3710,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u32 Z1380 32),(R Z4134 u45 45),(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2119,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3874,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1535 32),Z2263,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3333,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z3976,Z1039,Z1039⟩,Z1773,Z2436⟩,⟨⟨(R Z496 u12 12),Z3570,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u57 Z1226 57),(R (R Z4068 u45 45) u91 91),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1947 70),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3758,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1451 u61 61),Z4153,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2161,(R u120 Z2781 120)⟩,⟨⟨Z872,Z3898,Z872,Z872⟩,(R (R Z1581 u91 91) u96 96),Z2329,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3204,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3923,Z913,Z913⟩,Z1661,Z2368⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3412,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z4000,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,Z2482⟩,⟨⟨(R u76 Z575 76),Z3618,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1293 u58 58),Z4103,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1997 71),(R u52 Z2649 52)⟩,⟨⟨(R u71 Z729 71),Z3806,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1484 32),(R (R Z2219 u105 105) u123 123),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3247,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z967 52),Z3942,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1716,Z2392⟩,⟨⟨Z391,Z3479,Z391,Z391⟩,⟨(R u7 Z1124 7),Z4036,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,Z2511⟩,⟨⟨Z616,Z3663,Z616,Z616⟩,⟨Z1334,Z4121,Z1334,Z1334⟩,Z2048,Z2713⟩,⟨⟨(R u1 Z804 1),Z3841,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2251,Z2844⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z3307 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1011,(R Z3962 u45 45),Z1011,Z1011⟩,Z1748,Z2421⟩,⟨⟨Z453,Z3522,Z453,Z453⟩,⟨Z1163,(R Z4054 u45 45),Z1163,Z1163⟩,(R u6 Z1918 6),(R u52 Z2553 52)⟩,⟨⟨(R u6 Z651 6),Z3718,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 Z1388 32),(R Z4139 u45 45),(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2126,(R Z2752 u125 125)⟩,⟨⟨Z845,Z3878,Z845,Z845⟩,(R u32 Z1539 32),(R u76 Z2267 76),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3341,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z3982,Z1048,Z1048⟩,Z1778,Z2448⟩,⟨⟨Z513,Z3577,Z513,Z513⟩,⟨(R u57 Z1234 57),(R Z4072 u91 91),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1952,(R u52 Z2597 52)⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1456,Z4159,Z1456,Z1456⟩,(R (R Z2168 u105 105) u122 122),Z2785⟩,⟨⟨Z878,Z3905,Z878,Z878⟩,(R u32 Z1588 32),Z2343,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3209 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3927,Z925,Z925⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3422,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z4004,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1836,Z2486⟩,⟨⟨(R u76 Z579 76),Z3632,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1297,Z4107,Z1297,Z1297⟩,(R u71 Z2003 71),(R u52 Z2656 52)⟩,⟨⟨Z739,Z3813,Z739,Z739⟩,Z1488,Z2223,(R Z2828 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z3948,Z982,Z982⟩,Z1724,(R Z2406 u45 45)⟩,⟨⟨(R u65 Z405 65),Z3488,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4040,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1886,(R u121 Z2523 121)⟩,⟨⟨Z625,Z3686,Z625,Z625⟩,⟨(R Z1345 u59 59),Z4125,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2059,(R Z2725 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3860,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,Z2255,Z2849⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3319,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z3966,Z1022,Z1022⟩,Z1754,Z2427⟩,⟨⟨(R u76 Z460 76),Z3548,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u120 Z1193 120),Z4058,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1924 6),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3743,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u76 Z1415 76),Z4144,(R u76 Z1415 76),(R u76 Z1415 76)⟩,(R Z2138 u58 58),Z2760⟩,⟨⟨Z854,Z3882,Z854,Z854⟩,(R u32 Z1544 32),Z2304,(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3373,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,(R Z3986 u91 91),Z1057,Z1057⟩,Z1786,(R Z2460 u64 64)⟩,⟨⟨(R u76 Z557 76),Z3589,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R u121 Z1251 121),Z4078,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1967 7),Z2607⟩,⟨⟨(R u7 Z700 7),Z3778,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1466,Z4166,Z1466,Z1466⟩,Z2177,(R u120 Z2790 120)⟩,⟨⟨Z886,(R Z3909 u91 91),Z886,Z886⟩,(R u32 Z1601 32),(R Z2351 u45 45),(R (R Z3103 u116 116) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458773 ok2458773)
