import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2431407 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826572574767) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 10201653272) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 122060287819926)) (node (node (lf 385041) (lf 1859763) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 128653061865496) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3326223) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215841098488869093392) (lf 131956025983066) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 110514274869385) (lf 59930162520101)) (node (node (lf 10805813403) (lf 3195229) (lf 10805813403) (lf 10805813403)) (lf 104465551376534) (lf 7449731147) (lf 495455339820105770))) (node (node (node (lf 1597603) (lf 140203907735759) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 15301927012) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405487) (lf 14564270233)) (node (node (lf 927837191354318982) (lf 69826438225983) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944578930204834) (lf 102266661453876) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97926090784102505085681668) (lf 17114587355)) (node (node (lf 1253401) (lf 3277089) (lf 1253401) (lf 1253401)) (node (lf 8855301943827363070096) (lf 139654083887216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 50033081278531) (lf 1062977070778040484)) (node (node (lf 6375596059) (lf 3342701) (lf 6375596059) (lf 6375596059)) (lf 864792845361676440) (lf 62127843434569) (lf 68727060930667))) (node (node (node (lf 1122439) (lf 62129856946257) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 12080783412) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421881) (lf 122060556427466)) (node (node (lf 5570224147) (lf 17249067249) (lf 5570224147) (lf 5570224147)) (node (lf 11879686309) (lf 126456320278586) (lf 11879686309) (lf 11879686309)) (lf 8412670170696942895236) (lf 17248788697)) (node (node (lf 7969822186296669536392) (lf 3244337) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824083) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 1297054836638056464) (lf 10201636888) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 103916399648923) (lf 5704933395) (lf 110016382146554406048989228))) (node (node (node (lf 237573) (lf 132507057856689) (lf 237573) (lf 237573)) (node (lf 252227970163589128) (lf 15704662122) (lf 252227970163589128) (lf 252227970163589128)) (lf 7121298999747529801888) (lf 12839492372788972978204)) (node (node (lf 29139004497941) (lf 3326211) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (lf 15503777987) (lf 6913024035)) (node (node (lf 120407194820755) (lf 3342661) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 13758980293) (lf 132506789388457)) (node (node (lf 6644097059) (lf 15301910628) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 121510599237829) (lf 139104396091565)))) (node (node (node (node (lf 286739) (lf 69826438324303) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 12080701492) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 48933972287513)) (node (node (lf 385055) (lf 8389492828) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 98967321215016) (lf 96218878664867) (lf 96218878664867)) (lf 15235342531) (lf 69825364451359)) (node (node (lf 7822230220957885309060) (lf 3277077) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 128658162139236) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125705) (lf 59380406698020)) (node (node (lf 10805813397) (lf 3162463) (lf 10805813397) (lf 10805813397)) (lf 3825639449) (lf 14027448523) (lf 131407546245323))) (node (node (node (lf 172037) (lf 131407411994799) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 15704580202) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12953575583) (lf 51133398278219)) (node (node (lf 401425) (lf 69826371108926) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 119858847760436) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 17114587343)) (node (node (lf 3246879172297385738248) (lf 3227941) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3557187603) (lf 12175328513094859710530) (lf 1892455)) (node (node (lf 10805829787) (lf 3252619) (lf 10805829787) (lf 10805829787)) (lf 34638710399003) (lf 12396716465226540187664) (lf 59930565189709))) (node (node (node (lf 1122313) (lf 62129789599792) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 1573009) (lf 11745419427) (lf 11745419427)) (lf 106115691389105) (lf 120960977551514)) (node (node (lf 10134659219) (lf 141304224686273) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 999920078052524192)) (node (node (lf 50031738724379) (lf 3277117) (lf 50031738724379) (lf 50031738724379)) (lf 29140480991253) (lf 5436448843) (lf 1071984270166999238)) (node (node (lf 106113677893785) (lf 12080685108) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 48933972369477) (lf 139104396091627))) (node (node (node (lf 630829) (lf 141303419314353) (lf 630829) (lf 630829)) (node (lf 128104984289447) (lf 16912621692) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933327044768) (lf 14832853149)) (node (node (lf 83417800140907063963435012) (lf 3227913) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 138551887888456) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 15504023779)) (node (node (lf 981871590655615122) (lf 3260743) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 14832771277) (lf 1080992019110461608)) (node (node (lf 11476967587) (lf 15704563818) (lf 11476967587) (lf 11476967587)) (lf 11658900734477227884572) (lf 990910679573102740) (lf 9298240007368016167084)))) (node (node (node (node (lf 1204357) (lf 110620845065368920025317422) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 1572999) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 14564368585)) (node (node (lf 1433745) (lf 141304224653501) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 116559507521576) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 17114587355)) (node (node (lf 10268893331) (lf 3277079) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 128658296356966) (lf 132504104607919) (lf 132504104607919)) (lf 128107668971721) (lf 128108474425541)) (node (node (lf 14832345237) (lf 3342687) (lf 14832345237) (lf 14832345237)) (lf 12416622745) (lf 13893198023) (lf 131407411765419))) (node (node (node (lf 1220741) (lf 140203773452463) (lf 1220741) (lf 1220741)) (node (lf 25841275035683) (lf 16912539772) (lf 25841275035683) (lf 25841275035683)) (lf 12819325103) (lf 423388948615282762)) (node (node (lf 1450129) (lf 140754603065566) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 131953475846196) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 17248805085)) (node (node (lf 101715094462613) (lf 3309863) (lf 101715094462613) (lf 101715094462613)) (lf 1482931) (lf 129206509478091) (lf 495452590436827174)) (node (node (lf 10671579287) (lf 1105925) (lf 10671579287) (lf 10671579287)) (lf 2287666513556575436826) (lf 132505178595529) (lf 68727060930661))) (node (node (node (lf 79791760605864921497911300) (lf 132507192107185) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 14228267092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744817) (lf 68725718605909)) (node (node (lf 12013723795) (lf 3162371) (lf 12013723795) (lf 12013723795)) (node (lf 3288719399) (lf 15302393956) (lf 3288719399) (lf 3288719399)) (lf 12027736546106338197510) (lf 1153042465383121056)) (node (node (lf 10404368998033204142098) (lf 3244351) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524986900) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 7084274890716363292816) (lf 1572997) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844155546) (lf 51133264076869) (lf 130307900350669))) (node (node (node (lf 1679505) (lf 8892402629997261095088) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 98966247473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 99516071190675) (lf 3260685) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (lf 44535120437257) (lf 15772475619)) (node (node (lf 4093878299) (lf 3293515) (lf 4093878299) (lf 4093878299)) (lf 12416508055) (lf 15906611405) (lf 1925227)) (node (node (lf 12013854883) (lf 16912523388) (lf 12013854883) (lf 12013854883)) (lf 139101174472891) (lf 990910679573102740) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335431) (lf 132507192090799) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 14228185172) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 14564270233)) (node (node (lf 1695879) (lf 1153060608667254972) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 128654135607336) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 1826975)) (node (node (lf 1253527) (lf 3277083) (lf 1253527) (lf 1253527)) (node (lf 132504104607913) (lf 131957099724906) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769480) (lf 130307766132901)) (node (node (lf 2214846487) (lf 3178861) (lf 2214846487) (lf 2214846487)) (lf 106115288703145) (lf 16040714439) (lf 1062978719843958954))) (node (node (node (lf 73735) (lf 9372026984762365821102) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 10201735192) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551866527) (lf 423388398255423514)) (node (node (lf 1812111379) (lf 140203706269886) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 109963645616186) (lf 11879686315) (lf 11879686315)) (lf 125908377215173) (lf 14967054497)) (node (node (lf 119309428007061) (lf 3244331) (lf 119309428007061) (lf 119309428007061)) (lf 1532083) (lf 120410416439491) (lf 128108608643271)) (node (node (lf 14966579351) (lf 1187845) (lf 14966579351) (lf 14966579351)) (lf 270248416591036442) (lf 16174948553) (lf 68727060930605))) (node (node (node (lf 7379454313395251101828) (lf 141303419363537) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 15302008932) (lf 26940786663433) (lf 26940786663433)) (lf 106115557105825) (lf 68725718556749)) (node (node (lf 29138736029715) (lf 3227907) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 16913006716) (lf 4228243499) (lf 4228243499)) (lf 127007486189767) (lf 6778806339)) (node (node (lf 102814874558611) (lf 3178821) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447603) (lf 7315497029) (lf 132506789404873)) (node (node (lf 3422855203) (lf 14228168788) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 414379549934632980) (lf 139104396091621))) (node (node (node (lf 1679517) (lf 811091) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 14832803997)) (node (node (lf 117110136283283) (lf 3211535) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 139652204838996) (lf 1450033) (lf 1450033)) (lf 396360752573235208) (lf 15772442787)) (node (node (lf 6241394717) (lf 3244369) (lf 6241394717) (lf 6241394717)) (lf 104465954128038) (lf 6376005711) (lf 59930565173323)) (node (node (lf 8338730055520019054755) (lf 1187847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 14899937478) (lf 69826572574823))))) (node (node (node (node (node (lf 286725) (lf 69826438324327) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 11274616839) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 14899789974)) (node (node (lf 647185) (lf 1851570) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 131951596797976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 9298154428528259072156)) (node (node (lf 6641530511650192507012) (lf 3178773) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124826914795126800) (lf 138553095848026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 119311039013063) (lf 55531981545509)) (node (node (lf 10537361557) (lf 3277149) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 6375989319) (lf 495455339819909162))) (node (node (node (lf 873787397950718084) (lf 140203907735727) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 15435874311) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 1794139)) (node (node (lf 1187857) (lf 8523726942) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 12886376500) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681079912863791333380) (lf 14967070879)) (node (node (lf 48932092846103) (lf 3326241) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (lf 58829979639883) (lf 1044961022799544484)) (node (node (lf 4228112407) (lf 3162479) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 62127843418185) (lf 62129722712141))) (node (node (node (lf 1237127) (lf 62129856946225) (lf 1237127) (lf 1237127)) (node (lf 11745435815) (lf 12482723857) (lf 11745435815) (lf 11745435815)) (lf 106115691421873) (lf 999920078253801626)) (node (node (lf 3422773267) (lf 141304358904001) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 128655343566906) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 14832836769)) (node (node (lf 7969822190145161576584) (lf 3309873) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 1053955576194228418) (lf 131407143526567)) (node (node (lf 106113677910173) (lf 11274616837) (lf 106113677910173) (lf 106113677910173)) (lf 103916399583387) (lf 6107586627) (lf 110016824881924623630434348))) (node (node (node (lf 368645) (lf 141303419347153) (lf 368645) (lf 368645)) (node (lf 252227970163572744) (lf 16107044881) (lf 252227970163572744) (lf 252227970163572744)) (lf 9445602264933595545776) (lf 14832853205)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 126457259802696) (lf 11879702699) (lf 11879702699)) (lf 15503843527) (lf 7181459523)) (node (node (lf 120409073901723) (lf 3162439) (lf 120409073901723) (lf 120409073901723)) (lf 6936804533563976614036) (lf 14832738507) (lf 128108474212521)) (node (node (lf 6644129827) (lf 15435874309) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 119311307415701) (lf 139104127590605)))) (node (node (node (node (lf 548883) (lf 69826438324271) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 12482723847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 5973385241)) (node (node (lf 647215) (lf 8389492796) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 1576312102422429726)) (node (node (lf 1237015) (lf 3162391) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 131956697071716) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035269) (lf 55531914428452)) (node (node (lf 12684894365) (lf 3211615) (lf 12684894365) (lf 12684894365)) (lf 3825541145) (lf 14027448519) (lf 130307900334283))) (node (node (node (lf 303109) (lf 140203773485263) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 16107044871) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114341567) (lf 51133398278171)) (node (node (lf 663569) (lf 141304358887615) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 125356405981236) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 17114587295)) (node (node (lf 3246879176145877778440) (lf 3309861) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3959840803) (lf 12175328519692063703115) (lf 61029808136231)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (lf 33539064487979) (lf 114912858317001) (lf 59930565189677))) (node (node (node (lf 40134926082057) (lf 62129655382064) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 13422362641) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389089) (lf 122060489179290)) (node (node (lf 10403094675) (lf 17249050817) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 13423345736) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 1153043565163249824)) (node (node (lf 50031738740763) (lf 3309885) (lf 50031738740763) (lf 50031738740763)) (lf 33538930286629) (lf 5167996997) (lf 1071984270166999206)) (node (node (lf 10805813401) (lf 12482723845) (lf 10805813401) (lf 10805813401)) (lf 102816351084699) (lf 51132995625029) (lf 132507057873101))) (node (node (node (lf 9887797121271134814212) (lf 132506789224625) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 17046683665) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 121510733455565)) (node (node (lf 83418980732527781374738436) (lf 3178765) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 139651399532616) (lf 11745452199) (lf 11745452199)) (lf 40136939708425) (lf 15772459235)) (node (node (lf 981886983952629915) (lf 3342663) (lf 981886983952629915) (lf 981886983952629915)) (lf 846776247694688404) (lf 15906513101) (lf 1049465172316979368)) (node (node (lf 12013838499) (lf 16107044869) (lf 12013838499) (lf 12013838499)) (lf 106115557187765) (lf 120960776315028) (lf 8855504637150434525356)))) (node (node (node (node (lf 1335429) (lf 132507192090855) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 13422362631) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 14564368537)) (node (node (lf 1695889) (lf 140754468831452) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 119858042454056) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 14967070879)) (node (node (lf 10268893331) (lf 3162395) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766697) (lf 131956831289446) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443769540) (lf 128108474425509)) (node (node (lf 14832607389) (lf 3195235) (lf 14832607389) (lf 14832607389)) (lf 12953526441) (lf 14966972619) (lf 1071986469458690250))) (node (node (node (lf 1351813) (lf 9372026984762366017742) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 17046683655) (lf 56627600613411) (lf 56627600613411)) (lf 12819325087) (lf 423388948615282714)) (node (node (lf 1712273) (lf 140754603065534) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 138550545711156) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 14967087265)) (node (node (lf 119309428007063) (lf 3326247) (lf 119309428007063) (lf 119309428007063)) (lf 12550840499) (lf 120410282221763) (lf 56631426072614)) (node (node (lf 12819095707) (lf 1089543) (lf 12819095707) (lf 12819095707)) (lf 279256166205636650) (lf 16174948559) (lf 62129722662989))) (node (node (node (lf 110512261243017) (lf 141303419363561) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 14630469649) (lf 1384489) (lf 1384489)) (lf 141300197744801) (lf 51133398294557)) (node (node (lf 12013756563) (lf 3187075) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 15436611686) (lf 4228259887) (lf 4228259887)) (lf 13490512067) (lf 1859683)) (node (node (lf 87421711769747) (lf 3277119) (lf 87421711769747) (lf 87421711769747)) (lf 252230719546621972) (lf 6241787981) (lf 132506789404901)) (node (node (lf 1335331) (lf 13422362629) (lf 1335331) (lf 1335331)) (lf 846779546229620890) (lf 51133264076821) (lf 130307900350637))) (node (node (node (lf 1286277) (lf 9445818464107209818288) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570601027) (lf 139103053766813)) (node (node (lf 117108257235091) (lf 3293453) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 128657088397396) (lf 16040452263) (lf 16040452263)) (lf 396360752573235268) (lf 15504007363)) (node (node (lf 6241361947) (lf 3342667) (lf 6241361947) (lf 6241361947)) (lf 12819259543) (lf 8707854109071898132676) (lf 61030211084387)) (node (node (lf 15235080355) (lf 17046683653) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 14967054535) (lf 1957999)))) (node (node (node (node (lf 1597575) (lf 140203907735783) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 14630469639) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 14564368585)) (node (node (lf 1433759) (lf 139104060407996) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 131952670539816) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 17114587343)) (node (node (lf 10671546515) (lf 3178785) (lf 10671546515) (lf 10671546515)) (node (lf 7084346957107568115856) (lf 138554169589866) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 4228128799) (lf 3195245) (lf 4228128799) (lf 4228128799)) (lf 106115288703129) (lf 16040845519) (lf 1071985919098699946))) (node (node (node (lf 188423) (lf 9372026984762097385646) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 11274616849) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 17114325167) (lf 122610379350219)) (node (node (lf 3422724115) (lf 141304359002353) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 17248805073)) (node (node (lf 6789122479188201341064) (lf 3309867) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466531) (lf 129206509461699) (lf 128108608643239)) (node (node (lf 14966841503) (lf 1089553) (lf 14966841503) (lf 14966841503)) (lf 279255615845777434) (lf 8855378520966094717072) (lf 68726792429645))) (node (node (node (lf 237585) (lf 132507191877809) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 15435874321) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728433) (lf 68725718556701)) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 17047224446) (lf 7449468971) (lf 7449468971)) (lf 15503794375) (lf 6778806307)) (node (node (lf 120407060603027) (lf 3195205) (lf 120407060603027) (lf 120407060603027)) (lf 103915996995749) (lf 7315628109) (lf 132506789404841)) (node (node (lf 6644080675) (lf 14630469637) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 396363501956268052) (lf 132507057823949))) (node (node (node (lf 1679533) (lf 811059) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 119856968712216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644359235) (lf 16980353229)) (node (node (lf 99516339658901) (lf 3244303) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688749) (lf 125358956118106) (lf 62125695688749) (lf 62125695688749)) (lf 396360752573218824) (lf 8634112179769926238370)) (node (node (lf 4093878293) (lf 3293521) (lf 4093878293) (lf 4093878293)) (lf 104465954128022) (lf 7449747535) (lf 59930565173291)) (node (node (lf 1351717) (lf 1105937) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 122060287819926) (lf 62129856897103))))) (node (node (node (node (node (lf 548869) (lf 61030076833871) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 11275395112) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 1777753)) (node (node (lf 253959) (lf 2072701) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 138548666662936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235326147) (lf 1826911)) (node (node (lf 7822122132367603810436) (lf 3195157) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124826914660876304) (lf 139652607492186) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 128107132035271) (lf 59930162274341)) (node (node (lf 12684861595) (lf 3293533) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 7449731143) (lf 486447590205374506))) (node (node (node (lf 1089541) (lf 140203773485287) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 15436144742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117051) (lf 52233044189259)) (node (node (lf 139273) (lf 8523726910) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (lf 97926681115941660810297348) (lf 140202699612367)) (node (node (lf 2066179465188917542920) (lf 3178789) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 3959857203) (lf 58829979607107) (lf 1062975421309026468)) (node (node (lf 6375596055) (lf 3285391) (lf 6375596055) (lf 6375596055)) (lf 34638710399027) (lf 12396576851988690042896) (lf 62129722712109))) (node (node (node (lf 1368199) (lf 62129789829200) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 12483436602) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421857) (lf 122060556427418)) (node (node (lf 5570256915) (lf 17249067201) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 131953878499386) (lf 15906250925) (lf 15906250925)) (lf 8412670172896167501956) (lf 14832771233)) (node (node (lf 7969822190145161560200) (lf 3195187) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834789) (lf 1053962173398221003) (lf 127008828350631)) (node (node (lf 10805829785) (lf 11275378728) (lf 10805829785) (lf 10805829785)) (lf 105015911276715) (lf 6107586579) (lf 110016824868412175078228012))) (node (node (node (lf 368669) (lf 132507057660081) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 16107315312) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545760) (lf 14832853197)) (node (node (lf 46732801155093) (lf 3178761) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 128656283091016) (lf 11879702695) (lf 11879702695)) (lf 8486430125394151096454) (lf 7181459491)) (node (node (lf 120409073868947) (lf 3211591) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 15906480331) (lf 132506789159081)) (node (node (lf 3615787041520735256611) (lf 15436128358) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570810909) (lf 121510330671253) (lf 139104127590573)))) (node (node (node (node (lf 548899) (lf 69826438291535) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 12483354682) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697964) (lf 5973286937)) (node (node (lf 9961593105864873607174) (lf 8389361724) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 12886278184) (lf 129204361732267) (lf 129204361732267)) (lf 1017924579749298371) (lf 1827035)) (node (node (lf 17044108140563) (lf 3211543) (lf 17044108140563) (lf 17044108140563)) (node (lf 106114751783081) (lf 138553766936676) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906181) (lf 59380406452260)) (node (node (lf 14832378013) (lf 3277151) (lf 14832378013) (lf 14832378013)) (lf 12953526453) (lf 14966989007) (lf 130307900334251))) (node (node (node (lf 565253) (lf 140203773485231) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 16107233392) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 52232909905995)) (node (node (lf 1187977) (lf 141304358756543) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 126455917625396) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 14967087321)) (node (node (lf 3246879176145877762056) (lf 3211559) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3959840787) (lf 12175328519692063694914) (lf 60480052543558)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (lf 33539064487963) (lf 14027448525) (lf 68726792478797))) (node (node (node (lf 79790579942186610048679940) (lf 141303419363565) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503515811) (lf 13422960712) (lf 15503515811) (lf 15503515811)) (lf 141300197744825) (lf 1810525)) (node (node (lf 12013707411) (lf 17248952513) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 14228652116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027628456416746422278) (lf 1153043565163184288)) (node (node (lf 50031738707987) (lf 3162431) (lf 50031738707987) (lf 50031738707987)) (lf 33538661720085) (lf 6241755211) (lf 1044962122311188646)) (node (node (lf 12953329821) (lf 12483338298) (lf 12953329821) (lf 12953329821)) (lf 855787295844221098) (lf 51132995624981) (lf 132507057873069))) (node (node (node (lf 1286289) (lf 9445818464107210014928) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 17046839422) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 139103053766869)) (node (node (lf 83418980840616371454885892) (lf 3195149) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226795) (lf 119860995244116) (lf 12819226795) (lf 12819226795)) (lf 48933703852103) (lf 15369789635)) (node (node (lf 1286173) (lf 3162443) (lf 1286173) (lf 1286173)) (lf 846777897163456660) (lf 14832738501) (lf 1080992019110232232)) (node (node (lf 15235063971) (lf 16107217008) (lf 15235063971) (lf 15235063971)) (lf 106115557187757) (lf 118761551593620) (lf 9298240007368015970476)))) (node (node (node (node (lf 1597573) (lf 140203907735787) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 13422878792) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 1777865)) (node (node (lf 1302663) (lf 140754468831420) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128323) (lf 1827023)) (node (node (lf 10671562903) (lf 3195163) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 138553901154406) (lf 132503030833321) (lf 132503030833321)) (lf 7969930299079227113608) (lf 130307497681093)) (node (node (lf 8117414157133615939732) (lf 3228003) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953526425) (lf 16040714443) (lf 1071986469458690218))) (node (node (node (lf 1613957) (lf 9372026984762366017710) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 17046757502) (lf 56628003282983) (lf 56628003282983)) (lf 17114325179) (lf 423388948615217178)) (node (node (lf 1204243) (lf 140754602934462) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 139650057355316) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 14967054545)) (node (node (lf 88520954912905) (lf 3162411) (lf 88520954912905) (lf 88520954912905)) (lf 12148170915) (lf 129206375243971) (lf 60480052314150)) (node (node (lf 14966579355) (lf 1106053) (lf 14966579355) (lf 14966579355)) (lf 279256166205636634) (lf 14027432137) (lf 62129722662957))) (node (node (node (lf 6198790635083801870468) (lf 132507192074449) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 14630920282) (lf 26940786663461) (lf 26940786663461)) (lf 106115557171377) (lf 68725718605901)) (node (node (lf 801725406134829203) (lf 3195139) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7449485359) (lf 15705047146) (lf 7449485359) (lf 7449485359)) (lf 127007083520195) (lf 6913040483)) (node (node (lf 102815008792731) (lf 3309887) (lf 102815008792731) (lf 102815008792731)) (lf 270245118056103956) (lf 7315529805) (lf 128108608659657)) (node (node (lf 2617548835) (lf 13422862408) (lf 2617548835) (lf 2617548835)) (lf 855786745484361882) (lf 51132995510293) (lf 139104127639757))) (node (node (node (lf 1417349) (lf 9445818464106941382832) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 12886147096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644342851) (lf 14832804045)) (node (node (lf 99516339626131) (lf 3326221) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 131955623329876) (lf 16040583343) (lf 16040583343)) (lf 360328107062231048) (lf 15504007331)) (node (node (lf 2214830101) (lf 3178833) (lf 2214830101) (lf 2214830101)) (lf 12013854871) (lf 1695823) (lf 61030211084363)) (node (node (lf 12013887651) (lf 17046741118) (lf 12013887651) (lf 12013887651)) (lf 103916399665309) (lf 14967054487) (lf 62129856929895)))) (node (node (node (node (lf 1335443) (lf 132507192058063) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 14630838362) (lf 99517413531813) (lf 99517413531813)) (lf 1432179320012783646) (lf 14564368537)) (node (node (lf 1695903) (lf 1153060608667254972) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 138549740404776) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 17114587295)) (node (node (lf 1237139) (lf 3211553) (lf 1237139) (lf 1237139)) (node (lf 8855234388183685070992) (lf 139653681234026) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 130307497435301)) (node (node (lf 6375612447) (lf 3244397) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 8781650092566125297862) (lf 1941613))) (node (node (node (lf 319495) (lf 9372022478413690945710) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 11275477032) (lf 96218610196643) (lf 96218610196643)) (lf 17114325151) (lf 121510733373595)) (node (node (lf 5570207763) (lf 17249067261) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 119859250413626) (lf 12684992683) (lf 12684992683)) (lf 7822338331541218279556) (lf 14966988961)) (node (node (lf 7969714099905612644488) (lf 3178801) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1466515) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 8191210140627843104918) (lf 1187973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 6107603027) (lf 68726792429613))) (node (node (node (lf 368657) (lf 141303419347177) (lf 368657) (lf 368657)) (node (lf 252227970163589156) (lf 15436226662) (lf 252227970163589156) (lf 252227970163589156)) (lf 141300197728417) (lf 12839352759550854397980)) (node (node (lf 46731190509587) (lf 3260675) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (lf 13893165251) (lf 7181492323)) (node (node (lf 120409073885339) (lf 3227973) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995733) (lf 3984911095072614334532) (lf 128108608430249)) (node (node (lf 2886000675) (lf 14630821978) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 414377900465750036) (lf 132507057823917))) (node (node (node (lf 918828892453732484) (lf 679987) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 125354526933016) (lf 1400875) (lf 1400875)) (lf 5570650179) (lf 16980353181)) (node (node (lf 117108525703317) (lf 3260687) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 126458467762266) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614661) (lf 1876069)) (node (node (lf 6241361941) (lf 3342673) (lf 6241361941) (lf 6241361941)) (lf 101167016493206) (lf 5302214727) (lf 61030076801099)) (node (node (lf 29139809902627) (lf 1187975) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138605) (lf 14899937430) (lf 62129856897071))))) (node (node (node (node (node (lf 286727) (lf 61030076833839) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 12080021511) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 5973385289)) (node (node (lf 647175) (lf 68726792364093) (lf 647175) (lf 647175)) (node (lf 10994736881380318609451) (lf 139648178307096) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13624729795) (lf 69825364451407)) (node (node (lf 7822230220957683957892) (lf 3227925) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 126459138850916) (lf 97318524526761) (lf 97318524526761)) (lf 114912455614601) (lf 59380406698052)) (node (node (lf 14832345243) (lf 3342685) (lf 14832345243) (lf 14832345243)) (lf 3825639465) (lf 7449862223) (lf 495454789460115498))) (node (node (node (lf 73733) (lf 131407411994831) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 15704342535) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953575599) (lf 52233044189211)) (node (node (lf 270353) (lf 8523595838) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 116560312827956) (lf 3020251173) (lf 3020251173)) (lf 97926681115943859833552900) (lf 140202699612319)) (node (node (lf 3246879176145877778452) (lf 3195173) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3557187619) (lf 12175256455500821782594) (lf 1062977070777794724)) (node (node (lf 6375858207) (lf 3342703) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 12396716465226540220432) (lf 68726792478821))) (node (node (node (lf 1630343) (lf 62129789829168) (lf 1630343) (lf 1630343)) (node (lf 15503532199) (lf 1572881) (lf 15503532199) (lf 15503532199)) (lf 141300197744829) (lf 999920078253801626)) (node (node (lf 3025491222364862709779) (lf 17249050865) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12684992677) (lf 138550948364346) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 1153043565163249872)) (node (node (lf 1269787) (lf 3309875) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 1679437) (lf 131407143297191)) (node (node (lf 12953329823) (lf 12080021509) (lf 12953329823) (lf 12953329823)) (lf 105015911276699) (lf 1744981) (lf 132507057873125))) (node (node (node (lf 630813) (lf 141303419314385) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 16912449553) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 16980353243)) (node (node (lf 46732801187861) (lf 3211529) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 131954818023496) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 106993846205060452603936802)) (node (node (lf 837756402579759250) (lf 3227975) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 14027432133) (lf 1080992019110461640)) (node (node (lf 11208532131) (lf 15704342533) (lf 11208532131) (lf 11208532131)) (lf 11658617006051033448476) (lf 120960776315076) (lf 9298240007368016167116)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438291503) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 1572871) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298023808194401697948) (lf 1777877)) (node (node (lf 1302673) (lf 68726725247036) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 109962437656616) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 14967070927)) (node (node (lf 1252017190627065862) (lf 3227927) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 132503030849705) (lf 139653278580836) (lf 132503030849705) (lf 132503030849705)) (lf 128106595131529) (lf 130307766132963)) (node (node (lf 12684861589) (lf 3318163) (lf 12684861589) (lf 12684861589)) (lf 12416622761) (lf 16040730831) (lf 131407411962059))) (node (node (node (lf 1122437) (lf 140203773452495) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 52232909905947)) (node (node (lf 1319057) (lf 140203773386943) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 128654940913716) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 14967087313)) (node (node (lf 88520954929301) (lf 3227943) (lf 88520954929301) (lf 88520954929301)) (lf 11289668610479358230546) (lf 120410416455883) (lf 60480052543526)) (node (node (lf 14966595743) (lf 57349) (lf 14966595743) (lf 14966595743)) (lf 34638576115755) (lf 14027448521) (lf 68726792478765))) (node (node (node (lf 79791760533807327459983364) (lf 132507192107217) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 14227767313) (lf 15503581351) (lf 15503581351)) (lf 106115691323553) (lf 51133398294605)) (node (node (lf 10403111059) (lf 1157564759124345024) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 14631305306) (lf 1433647) (lf 1433647)) (lf 98531217785703672605851654) (lf 1153043564894748832)) (node (node (lf 10404224882845128286226) (lf 3211583) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524986916) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 12953329817) (lf 1572869) (lf 12953329817) (lf 12953329817)) (lf 855787295844221082) (lf 46734814781461) (lf 139104127639781))) (node (node (node (lf 1417361) (lf 9445818464107210014896) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 92369177608216) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 86321931657363) (lf 3244301) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (lf 44535120453641) (lf 15369789603)) (node (node (lf 1946378261) (lf 3195211) (lf 1946378261) (lf 1946378261)) (lf 12819308695) (lf 15906480325) (lf 1080992018976014504)) (node (node (lf 11476983971) (lf 16912449541) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 120960574849172) (lf 9298226494919463764140)))) (node (node (node (node (lf 1204359) (lf 132507192090831) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 14227767303) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 1777817)) (node (node (lf 1433735) (lf 140754468700348) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 126455112319016) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 2089183)) (node (node (lf 10671562903) (lf 3244315) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607917) (lf 139653412798566) (lf 132504104607917) (lf 132504104607917)) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 1302559) (lf 3309923) (lf 1302559) (lf 1302559)) (lf 12416524441) (lf 14966972615) (lf 1071986469458493610))) (node (node (node (lf 1105927) (lf 8855513644349823500462) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 10200743953) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 414381199000682522)) (node (node (lf 1543675923) (lf 1153061708313116862) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 12886425658) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 17248805081)) (node (node (lf 101715631349909) (lf 3195179) (lf 101715631349909) (lf 101715631349909)) (lf 12148170899) (lf 129207314784459) (lf 495452590436827174)) (node (node (lf 12819095703) (lf 139269) (lf 12819095703) (lf 12819095703)) (lf 279256166205571098) (lf 16174948557) (lf 68727060930637))) (node (node (node (lf 7379382255801213173892) (lf 132507192074417) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 15301640209) (lf 22542605918217) (lf 22542605918217)) (lf 141300197728441) (lf 68725718605853)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 16107700336) (lf 3154468903) (lf 3154468903)) (lf 13893181639) (lf 7181475939)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (lf 270246767524872212) (lf 6241755205) (lf 128108608659625)) (node (node (lf 2885984291) (lf 14227767301) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 414379549934633028) (lf 139104127639725))) (node (node (node (lf 1417373) (lf 9445818463007429755056) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 109961363914776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 16980353237)) (node (node (lf 117108525670547) (lf 3162383) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 138552693194836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 396356904081195016) (lf 15772442819)) (node (node (lf 4093911069) (lf 3211601) (lf 4093911069) (lf 4093911069)) (lf 12819161239) (lf 5436465223) (lf 61030211084331)) (node (node (lf 15235113123) (lf 139271) (lf 15235113123) (lf 15235113123)) (lf 139100906021045) (lf 14966907031) (lf 69826572574827)))) (node (node (node (node (lf 1597587) (lf 132507192058031) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 15301640199) (lf 125905692598437) (lf 125905692598437)) (lf 12953575611) (lf 119311307448473)) (node (node (lf 1695919) (lf 2089087) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 139649252048936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 14967070927)) (node (node (lf 1302679) (lf 3244321) (lf 1302679) (lf 1302679)) (node (lf 8855301943827497320592) (lf 138554572243056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979623499) (lf 1062977070778040516)) (node (node (lf 4228112411) (lf 3309933) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 1712209) (lf 62129722712165))) (node (node (node (lf 581639) (lf 1974385) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 12080021521) (lf 11342766243) (lf 11342766243)) (lf 9371810785588751483038) (lf 122610245001371)) (node (node (lf 3422740499) (lf 141304359002305) (lf 3422740499) (lf 3422740499)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 8412634141899923931268) (lf 17248805025)) (node (node (lf 7969822190145161576596) (lf 3211569) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824099) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 1318945) (lf 10200743941) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 5704933443) (lf 110016824881924623630630956))) (node (node (node (lf 630801) (lf 132507057856721) (lf 630801) (lf 630801)) (node (lf 252224121671548936) (lf 15704342545) (lf 252224121671548936) (lf 252224121671548936)) (lf 106115288670369) (lf 12839492372788973043740)) (node (node (lf 46732801122323) (lf 3293443) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 119860189937736) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 6913024067)) (node (node (lf 102815008776339) (lf 3293509) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447573) (lf 14027432139) (lf 132506789388489)) (node (node (lf 3422871587) (lf 15301640197) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 414379549934518292) (lf 139104396091597))) (node (node (node (lf 253969) (lf 6577340466) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 126454038577176) (lf 58827831877675) (lf 58827831877675)) (lf 3615931174303144902723) (lf 139103053717709)) (node (node (lf 117110136316053) (lf 3293455) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672361) (lf 128657491050586) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147973) (lf 59930162520133)) (node (node (lf 6241624093) (lf 3178845) (lf 6241624093) (lf 6241624093)) (lf 104465954029718) (lf 6375989323) (lf 495455339820105802)) (node (node (lf 55528088969251) (lf 10200743943) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138589) (lf 14497136790) (lf 69826572574799))))))
set_option maxRecDepth 524288 in
private def p2431407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca40fd8a610dae02cc05880ad01260244398879d0f4e1eac3d4870510e621dc53487f3107a1d9444a889311a632f413848d387ae293412986d7070609ac397872d03aa1324660866d0c26295451c88d310fe3314663c38f148133161918325148a10d41c085f51169234e4fc89b9014621f42e2800f11a2234c475892500d6082c661c0e106a13306326860514a2175c2de866714a91cc653086d70e0e298436b81fb091e1cc4526849d19551cc605980b1015a1d9443a82750a2e1fcc11784c70e6132fe13a87f3197b08bc3974cbb949a32e63cf8c94996f1a143224cb591d601aa659c3d7111932c65228caf87ba2232656c329168532ae3078a509687234c5a14ca9882e0f5c2334ca78f4e2222652c6151499328e07285d8994321dc5324c9f8f3a222264ec0e506a1326e36b8c998f4e325264bc7a11111325624e870692db26ac4b6440f89061584261440d881e01dc2064bd39192324c5df87df17a5324e44b88950d02300a60fc5b7183d32461c98c8f848e09e25dfc405177d32362b585670e3d322e40f824b0e9532261c98378990b3214643c67b0fc6224a642cbd91901320e0e6867d0d95320644988950cfa2efa63fcb6f0a81311e2718c4698fb15c403e867d0fdd31ee2b684bc98f313843a48603103e207408f80a098ef15b42614c75903e21d2637cc6d0fc61f946374c738dd21c8a638cc6d0fc21f7c637c67100fa101444b4c6d91262254201867098d70e14634c04b0259319e32586410c06033c33981668a0717f4281860298cb06ac0db84668ce319cc3384c6389ba1232630c42b1169317e1cf81cf0285317631086ce98b710041b34c5989b21d2262bc6130bfd315634a86c698a7136c2ff4c518cea179a627c31908c5313611f837c98971fcc4524c498d2a135c3004c47903a1d22622c7f31145310e4f387a713bd1d163a2888298830b1c03e4c3f8de21d2261ec22f06f9240648089e292a7023420e88fd134a254a5decbbd139530ee1eb835697971bac4414061821601844e78389005600a45de835313960c8c5f1841f07260e044e1822f179501864e7810b138e2f3421589f306620e341be841700c20e2c4e1824713c622945d787f91006277c4f589e7187308843b081238dd61f1c3904061939e042c4e38bcd085627cc20b812300c226dc0148027000226bc453812d034a043c0e0890b1356246a602c579180930de1cc8be697930e645e449899356262261ac30d08c130ce19983eb06c924065d789de91c70234471890098630f741da4c2f91021e52616c1650c952fd643e85da92a31204272412382461814305860d13ae274c4a88bf498570fc444b4c298fb601f24a8c9b91362042c2fe8b910b2e1a6405082cf0346105c4e78001135e043c5e6890f138e236c4a88bbd0839309e40688a2984b1c94611c79d1115308625c871e983f1f6c43b4c1d839a300e3ef8c02983710ac5e64c198ff2305e36a872c982b1b543994be3883e2f8a609c2470e95304619c8435079d303e3548c0d905e22c2605c4db0e91302617880a0980f131c3964c058af6228a5fdc68d0bf92fd60858bf50c0a2fea601c7e100f92fd65fa89f29803200c39b4bff8cea2ff625a85e6922726ac4894bfb8bfa2fe634288a697ef0ccc1e74bf58c162ed44eb4bf3914e161c45248f9811a054447c8915935a24525f8c33907e20f3a5f7c417114d2fb6200889697d71ffc4514be988020e342324be7863211a25f2c3f7079d2f8e19c837a97c31b743974bdf897601f25eec69f0a7a192a5edc4af0bcd2f663f2807c97af1a144514bd589c2180a5e9c67f11252e4e016802917252f462128b34979f0cc44414bcd86620e341bd4bb58c1e2ed25e5c02b004e097a5e4c31908d52f1e30785fc978b00ac01483569787198c3224bc18d0a22a25dfc40300f92ef61928bbb805600a41a94bb986620e3c1be4bb7918e1f6444a4bb58d2e17f25d9c7f911492ebe36a8bae97631ec44ef4bab811a2eac47b4baf805a00ac3854bad8d42180a5d5c8d3123607025d4c4cb0e592e9e19e833b00452e964d4892e9747136c5c84ba18ebe12e428d4b9f8f9e22525cec4db0e99259e4d4896697371b7443f4b99900622925cbc7d9172b231c4494b8f871a2e3a5c9c5bd0bb52e4630885fe971f10042354b8d880222525c5c32507ba0d3a5c4c56d00f92e1e24e870a970b1b543844b8387fa01f25c0c5bd10fd2dbe2b18b6e96ff1c8c390856f0fba01f25bec7230e4215bc25e4b738b322dca5bdc8310b3202825bcc29b0f352dde36b879f0f012dd636b87a70efd2dce17a80a096e31b5c3c34b6f8aca224a5b6c3c10c892dae377888296d3208445d88b096cf035c2ec4b6583f60d3a5b1c34f03f61c925b0c4390d5622e25afc0d706a52d760b2864496b71bc44414b5991aa003a5abc0df0bb12cee0078209167519c6338807c96ab0cfc1a0802296a71e543cd82cb0aca01f25a8c2f103f12d3e416882b01412d3647c8b4b80d62d2646b88ec968f1fd43974b4591a6037c5a1c8d1001d2d0637b853f0f312cfe37b86f900452cf60078b3b80d623444d588ea8fab1f5c3ea807c967314f459bc6a50c812cd619983eb079d2cce4408b249663136c2fc4b2f801e023446a89ad11f12cb647c808c96571214241879296530e5c0a14b27823217fa592c2470e99) (q (ReplayFast.packedGroup 6 0x1cb4263860319c20dcc44186ed137a27f40118ba716d5338600f80cf19c12cfe5aa8663167d32a665488a4967f2d543338b3e9aff1fe43fb8a5d0de229826bac08f00da35d26bec0e50bbd35de24e84f2974f26f44fe8ba69aeb0cf40b34b3f94a22cfc3268a690d8218545268d771aea29726bdc6e9179d35d664b8a610de235d26bcc825116135de3268c9714c235c452c86eb1aeb02c40578bcf148232bc522888d07ae29246b9c41f08cd35c636a87b119292cfe35689bd13fa19346a48a690bfa047459f8a410662325c6b28a60967f17f408e8a69137a27f464b8caf14c2291459f8d6f8672220a6b6c79d1ad71fcc3ca4d69893a177a668c9bd13fa33444414d498cce2d525c7c41711492d5635680b3015e01b40388b8f16aa35243414d678bca04f25aac67716a9359659f88829ac7081c1a94d619176206c4584d5f898e17e26aeca5d1006298267ec7f319f9356e120874a9a971fe43964b558d5a2e3c5aa8a5914d2193405980af0d9e345c691cd5b14c92d565c786ad016602bc3678d4f171e352c03680710d0629a435680b3015e1b3c0588091137a024c326889f16aa29746918889111a29243ce83d7119a299441d87f9192e229453084170dd61e4c2308541003e120c24385ed0bf604c40814d238c9a1ab46914d598096097a691cb5514d217e45248d2309122f3a691c9bd13fa024c27284b90bda03e4011838d0662086c659836496ab02cc05786cf14d217e42fe84e116aa35645204b558bf2138405980af0d9e26f44fe8caf149229144668b5514ca2f2c6914d599ab2356e4668a489ab3227c46789bd13fa0e3408e83310046093410d83791aaf111c1b24d558c1a354e02584f69aa3123c27b4d4f9a4a29b26a6c0b3015e1b3a6a5cb8f0d5a02cc0578d498d9e351e4658a489a8b0cdc4414d438ebe30825c7ca5500da01c430786830d8219343078a510c2e28e42de8ca3171d350637482210eae1c8a69fc48f0bad344668887249a7b229420b8467149134ee3af88769a731b5c3844d378eae1c7a47dc8fb011934d63a9871e971f29245c78a409a671b9443f4d319006228a697c8bf18c134b63758d2b8666220a694c79d1a4f19344444d25918a2922691cc9714c134863d887069a3f0f5c326888c9a3b07ec3844d1b9036205452e86dd14c1346641d8792996303fc0a246ad9962299434b86ad14d229b4342864d016602c445188890fe61e7435888729a2f1ec44444cb18d2e1ab45348a6d0d0a193468b8331067232c45204d17914633bc3fc8a6116b62972356c6770d5934563fa86dd0e592de637c8b789a270ce41e64cf1898e33c2685c0d71a153446110876c9a1f046462b4d0d8b8a21fa685c48f0bd934261038b848d5b1a5c3564d07840e1c2a682cc4510e5340e3ce87069a031fe44514be981ca0d4a356c68d14aa29442de86ad17d22904524864d1a02328c51c4d01815e02b408c83950285328e3058ca299fb1fe43fb8a5d14c21bc43c94be98d6233f4536868517d133fe08c814297d3229c20b8be8971f02c40578b8e97d302bc5f48a4899fb01c4036868d0d0533ee00e801f0df533e6103835699731b5c65c4cf7816602c440a87c910e533d624e85d699e719343664cf18fe61cb2677c7f7114533b636b8ceb8f3e1c22475c06b0a4e25b44754ce9849a1d42673c24d0e993396333889699c716f42ec4ce18a86192a66fc6fb11053376401872c99b7200c3974cd9871a11aa664c7f30e5d32ee24d8706994b1a143204ca1865a21fa06ec61714c21b5c3078a5101ba29a43d38ca481bb037451e8207040a07fc65d860f14a228e45208a610dae1814650835f0c2a293464a849d0f3a1e7c6648a650c9a335e463889c9943037451e81fb040e08140ff8cbb0c1e29445208a3914c21b5c37e8605016602c40578091011e18545268c95093a1e743cf8cc914ca193446386cd19ae328443985f50d2e0d6420083f70ed610fc39f838099af0cc41b54cd58f3a226a669c7a7111532ee53086d7197629a43d3860f14a2329664a8ca4997732ec30b8a38999b16fc2e08b3c9977037451e8a610c1e081c52081ff040a07ec36b8a51199e334c6668a650c2a32ea669c9fd137a035c5ac836908da334619a83370045333e36b87a9093e1c1a666c605016602bc4638615149a12742ef85db0c9a16f4366868d14a9332e03689bd06ca0db419b810499931b5c38385df0bae1ea42df8b58998f035c1b44ca1816602c43ce879f19412d664fc89b90146036c0718b3c8e630f5c1b240dd81ba29740fd8a61016202b43988b59048e09d2660c6d70f3e1c1a5acc6d70eb61c1c3cf8a64969b13ac094492f882e0e0246ac9ad11a9235e46b849716b123b65a6808c91b7222c53447319956127465240dd94c21b5c3988a650f3e1fd406e48d3864a2e0206ec1fb0c0a02c405687070e5e211c11781d5055a09c466389f9137202c405680a30e5e1cb4422822f08de1544274857704e20e0c46988d711aa23b44ad800f00d6128419480dd0b820d440bf85d891a727e44b284cc8e6307ec53086d70e62234c5208201198229b4401825313f202c405680a30e5e1cb411782750eca293426588a3114a0b740d3808d11f6236c4978238998b1e1c3c0854f0a4d33064618a4891a729841c786d7016202b4138822f0e5e200c4608a6c8e63) (ReplayFast.packedGroup 6 0x26ae4e489aa935327044d449a593ca26924cdc9e11335265e4e28996932b27344ca499393ba264a4dec41f17e102864de80a0931f26f44c7498593762612020c02f008100de4d9803692af00944ab49b58066374a02cc02f00b10156017805480af00bc02b404f814a013a026c0a5009901460528050809f00e4027404d80720132028c03900a102864da80a08037006c05040198032028200bc0170141008e5168022940b28640114a019422008a4feca31004527ee51a8022936328a401149ad942a008a4d5ca09004526a65008022934b2894011499b9442008a4cbca0500452656506802293272874011498f93fa008a4c2c9fb0045025e04b8022812b02540114047808e008a022c045004501060208022806f00dc01149579362008a04cc0990045010e021802280d7255c035400f92ae003a491c957124524ce4ab8932811b263c04648df931e237a4c0c98f130925ee4c7897a92e3263c4b848f1934a23c2470c9a511c123764d288dc92d326944b448ff935223fa46cc9a911b124a64d48928921f26a448749079352241a474c9a911d11b9e4d686e6865f26b4197496f935a266a4a6c9ad1301251e4d6896e926f26b449b4927935a249a482c9ad120925164d5894c926b26ac49a490b9356242a373c9930dcd23fe4ca86e691fb265c373432f928a0cba47ac947065d023647f808c91e323f4046406b91ea01aa477c8ef00d52386478806a801f238400748df91be003a46ec8dd001d236646c800e98f3006c63c4c71919231c2468c02b11a1300636e8c009b43011c6d04da78676369a6c9c3951b252f961998be499171bd46454c839196320a5bdc04716f50c0e0548302860b02a418241c1814e0702075c02901d503b601480ec860302a4180420f8056083a105c02b04150836015820c821f00ec0874239807a08e211dc03d0475133601f84cc89a300fc26844cf807e133a251c02d0945128601684a0894b00b425245a581561692027c027009d0136013804c8b4f02ac2d345a9815616a2028c02700a103a601480e89ba70aec6e94dc5873237124a8c04712a131ee01a8c7a98ef00d463b44e5808e1392260c0350981016602080588b7702cc2dd41038062040a082c0310209041e0188106863b02c418e431b81620c6a190c0b10641074605781d080ab010402a40578082015a5b9c04716e512f601a84bc821300c4084431f81620c7a116c033045909460228250898700d426144bf806a12fa262c035098908ae019822a844f00cc1134229806608a2112c033044936062b08d80881f00d420748d18daa1b7c370800f041a23444d589249c570ce46d44e2980a6050a713c7f71149389629e86409c471a7c3204e2189c61d4270fc1cd08d538760e4846a9c37166c2c688749c3321bc2c78876969f107c5a74e178a7a1bc441387929c2b014c28c4e13838e119a6dac4db1b69384626d86029c1f014c0a24e0d8b3616643014e0b843e09ea704c18108c9381e256848c9c0b12dc3934e03836a0f3a700c5b70d9937fe3e587cd00f937f63ea88949bf70a4c1e64df982fa223247bc8f7011937de15f829e9beb359423144a789f213ec23784a69be70f944464df181c20f941a84def87ca22346f6c17d06a137ae30b81449bd316443c948f380d6263c4794de790f21c1a6f2c1910d91378e3ce87249bc31e844454ddf839a119a6eec6d515dd376e2638dc19b82228a6ecc3190eca36c246ac8d5001d257e4c7895e96930c040358b49127d30be61783cc92bb26a44ae495b935a256a6ebc3f1112937563cf8af29ba707a411541f183e207bc1e64dd1898e1d226e7c2bb0799373641288b89b971fcc5eb4dc985360f326e3c4ad0e3d37161108c329b8718546e0c6850bf136fe26985f89b7b1fe45eb4dbb918a36e634b88b49b6f1a8445c4d6587ae222a5a7c39306720de4117824715e22f8c08f8a1914a2090c0508b4f15f2359439786d50dba2bbc5e58af29b6b18542894db38a7612326b2ca1907260ce41bc8be3023a27641238af1100635945794b4f9432294435488b90fe62d3c39786dd15e536c646685b910e936be25b871e96a70f541e6818516a530a63ce884a8fd31f7461447e78fce01ec3f449639356258a6d6c7090e1a1b642504dab8daa1fe43974da9848e0de26d3c24d0701369603c80770fd5368e3228641059606145b7807c99cf1bd46734da188662dca6cfc6810cfe01f26cec67b0cfa01f26cdc457088e0de26ccc07900f6102a6cbc1bb087d36561b48365031e04126c9c429022a0dea5becb7d1b2300d43914d8f8daa32526c6c2150e4130260228c089b17208c21b88b29b1300c401a85ec9b0f16f467a4d85887a1aac45a4d838daa1b5c58848f7935623da6c0c4830a853586018818f180534f601880350bdd268e4d589a29a370c941a74cf7886a0e02670c3390701319e36a8d06891735242454b3f8c222cc2245c48b167e348a5d3c6d3179d122e2458a6d14d22cfc53280b3016202bc3268889111a1e741eb88730fe634f21bac3751105122e59f8a6516aa1ab4047809300e22e9c45d8cf71ac222d44588a5d0fe6346c39684c70c0610d41b98c671106122c2a14c9b898e042c3014ba794d22d5459f8a650d5a02cc057809300e2198c4608a510d9e22d445886150fe6206c68d8815149a29745308c9b14b2))) (q (q (ReplayFast.packedGroup 6 0x3e5e3e7872499870c941ed8cc29f2b002c3734f9384fa1e527c8c3871e053e3e46489ec9f1b0f7c44582ab07653e2e20d841916593e26602858509f13e1e3de8a109f0b290400b801b003226aa7c1c3dd064a32bc7c0c3b50c4e229a7bfc651195d3df61ca8eac9ef729f45708f2d160d3de60d1819b02553dde36a870a9eeb067c7ab4f73864a0f74657888b0ab63aac6f88f718cba23844c14f6f8ab619744c38eab00d53db600c89969d1f3a3c0754f6b8c26315a7b4c31710ed315e08c837b18ae0dfc19d833d0bce12040224f678ef60a12030c029004e01840944f6589721c9a0a0c11902813d8e05280ab06a2035c2f7848f09723d8627d8a4a9ebf12e42f34f5d9a363aac7adc1fd16793d6625985e69eaf0c94755835111c202e448c81509eab3aac5a54f53870e0c941ee8caf11163b6c68d8f0306a2156c0fe80df0b9a32d447788d910fe244c49a86e302a23d4614283b8892b23dc24a8b2c9e9f1b5c5574f4d95621fe45564f4b955e1fdc5584f49912e22543f286709e8f127427b4495996a125446a4f45928e2cb27a1c7591815235e7a0887f0e160cac46b4f418db61b6446a4f3f8b82043a79ec6db04753cee2ab85da9e7316fc2e088d49e6f0be42344f358dd61c82799c1ef05393cc63268d3e9e5f0cec19e89fa9e5b04646294f2b9e520934301869f1dfd314e30c8c529e5309342718efe9e4f12742ed4f25807200f412f4f23814a02a41314f21893a175c43c8b869e3f0b5416f825c9e3b26ec0518c6f14ad3c6e23a887e9e3317642ef8ed5093e32d278bc8990c8a0f5c78b4b578b822d5a24ac5bf092a175a78bc14707693c5624787249e270f5c44b4f118de21e52787c49d0e193c363fc8ad29e172c2c3fb8b089e132b543fb8ad69e0f08bc66d4f058df20a443ca4f03864a0f6c07383509e0306bc2334eff8036005c0224efd8096098277dcb3f1629245648a8937050a0ee405c81509ddf1ba43e38eee9deb1fcc4f88cef10063bd458f8b1501ee1ba43a9874b0e46093425980449df31bac3e987249def012c27d4ef594d227c46778803163e2c543f48ef38dd23bbe3a987209dd713843a84ecb8dae1ea43c04e9f840e1b54684880f1d95202e36b880b1d3d3a46748866d112e0f5c4498d3d07463bac7768eef18de3bc63e787d914c233bc5324eef8cda34f452c8c8118e22c246778b0a9ddb081c68d4eeb8cda225c44982cb0f3a34f4524840b1b4606140c786490bde164c2478d810f9e2b44774c2070e193a463368d3d147a368c3428a8d190231c47488a989dcf2c7c3fc8b1491f30b6c47c4da3912e368c4494ee59a722bca771c5931b013a6e34486871d7a1b9446a8ee11659052e2de85d70c6618c445388a30296152c2c08e9a9dc3106440588a49dbf204c3a44edd85f2212276dc3871d570c947554ed986a63b5e43c85cf0e153b0e3c98ec311313b562df85c116853b4e08c813e9da33af443f8ecf8b8a2362761c51d1d853b3610386d51a12309c765c70b165a15645a54ec993a2292456a8895112e1a043ea4ec78f8601ac4d04ec594b6288c4764ec38c9a18d2685c70b1a160d4a760c6131d7f04642fe4ebd8dc63aee2e1887e9d730c9436e887f0b8a170c75b872f100e23ec46c828103fa079275bc23504662cba75ac3170b3e21ca759c7230e3e0b241124eb18fb221b2752cea515953abe2f3889d09762efa756c11906f53aae1ec8203069d3aa6131826103aa08ea753c03d064a2eec119825511b2346c1ed88ee9d4b2b944ea8a4d19013a8e58c8ad714ca27b46404ea18966123274fc709165a1ea45a54e9d88363a6e20c88ec9d3322041bd4e9787ae0d3a74ac6d710fd3a4e0a68b3c9d2333bc54d4e8f920e23ba640c9590d0219fc3ea8c809d1b295400d80170032264a007c4a3001e2582267c47b0aee17642eb80df09d215442674e8b8daa1b5c57e882515fd3a26192887e92b3224c44b84050fa9133e251895912c62d0c37084ce9d0f2dbc246856f0ada224a742c49f0bad3a0e546838715453a0614687969cff1aa4355801a9cfb16342cb85189cf7398424485fe9cf30a6c5a94e7782020ffc1b34e758716012c1314e738fd201f425d87249ce30bbc17981f89cdf092c3a84e6d853637fc3ca4e6b9bfe1e4a734c09f0b26399e3cd8a19053939963ac87489cc7165c2c9848c9cc3011c02185fe99b71b7466d4e579cae397e58e87a7161d397658e8b21162e396e3fa877e9cb306d40b34e57963a393c5874e559b06394e3d387069ca326c44cd8e4f8dae1c1a71dce3b16321e9c5854d9180663642726c03300620da2725c6f91c930cd44414e478dee220a722c4b50a29390e25585149c831bcc3a44e3f86ce0db419a82269c7b02b402c4e3b8f421ec45844e3982ce192271bc02103ea15043cd4e358dee1be40114e33806a12cc63c4e318bda06442f34e2f823a0dea716c31d058a0ae43ca4a21803a0cdc5104dd3995e22243d88aaa990b00c401a85e898f3010c022837e97e301e40b34a35808e01143a84a318f2628643f84a2d8f2a28a63928a1583d22852512c2071715288607c8a1d86d20d9c163822694331e4c15f879a942b0aec1124a11840a2e12506c6f318f128264658c84804727b40114a0593b22812500c9d1140127f64f889fc93f727d44fd49b193d226c24d6c9d51359) (ReplayFast.packedGroup 6 0x2a1402781cf072a3cdc7544f959f2a402a814c6670d1a1b2a813c5a500d625f25a2c3251d563c0c1a98b451969409624f87b31dd1402e2738325070e2eec45388a319de105c3f987f90ffe404c80590251ef6081c79183531dae037c79288d71f15409675189e514ba2c44811cb9f20371014504500b870e29e480581cf15de0e5477683d708c940665df88969f2b0e141928bbb1986229c4518cef083610643f987f90ffe404c7ff9019143e2bbc52b8f8b11f623dc072860b121e246c1a981c103fa049c79c810f1f2a21fa80cd00b1f8e3a8c1eb8b9f16213ffe1c28cc3064a2eec75582071e460d4c0728a171f163ffc74e50138c3619dc7af8f139f463c4c7764fa39612278452c8c809c272c7c45389ed14ca105c7098a83039e18841ca846508062efc6ce85b50da13a8e3748fa29c27228c1c38cc31d56106c53189eb14560c947098f8b1d3a3a8c57a80e50c160d4c0fe8f391e761762751ca6313d628ac8068ea310162c2a709c7f3082e0e1c4f68a650aea20344048b1316323efc26d86f116161d44776824f049a0f5c7168e131dfd2d7e5af9019119e2eae80d8bab202526364788b2d131a1a2c2de8b4b2043126480fc64f0bad404e3428a751fb3185c75f4bab95ae0e1c1928eab1776330c8098bf3114a20045238a0f159618347ec8bab1599404e5238a0f1596012c30690152025406e1d18ad713a2292480d8a75114e228c67784170fe61fe456a8ad3203a185c08c84e11f8a0e0412785fd0d323ca280ec6f10ea21d24127824d0ede1f3c3ca8a15053a1c9403d82bd16563e7433b84bca037291c5078acb114e228c20d84190ffe23c44888921200d406671e88cb163e40465749011201e0e1c75589ef14ce28bc025860d1986405480988a510023f6457b8bab81ca31ac0ce8baaa02f24840e04fd980961a1430785f90bfa131c08584f90256168c0ce8fd8a02b30142c184f8a027228474e85a3108a156477b501195d22c7c5338a2f1c7a229c451841b08321ffc47889111242401c807ca8519ff073c1ca861719fd401e1c3860d19863cf60e08fb496bf3cf45af88cf19ab33543428ff114e9335656b8cd5070a1a141928bbb17e622943f987f70ff220048038689201e291c5078ad1165a3ffc7aa500f95aa3efc569500d8c2a19dc7af5007870a0c941d19007159e3e9456680e506a6081c5685007870a0c941d190070cce3e948058fc707ae3e7456a500b95e63efc578500795fe3efc57e4cd5870a1a1419288a1139e291c5078edb1986401c5668fc701ca0f5c1a981fd19aa3e2c7cd900a99ab1a1c6028acf108a199c66a50078c2a19dc59f85f915a63d7c2638c1915a13e9630d8fa496bf1a144658b1f0c032d7c45287f30fee1fe458d8b150de2401c542862109b604643005007870e1a141928b3f1f462bdc58680e51ac5401607285da96bf1a145af8ff115092d7e450841908363b6c1c38a6913de27c45338a2f064a330c8028b151fde401c7c58f9b11c63a744c885471ffe2c3434586151d722c6c5af8af720173ce46514b5f89722d7c718807ca013186c80150078d0e30142c18b031092306439a8615161a0954801835301ca2bda802c6851661400e3318f5e966318545984f3d914e106420d84e7064a228c3f9900315b23a0c56b89cf148e283c67787f90ffe2b545698f8b11f63efc4748ba515a23b6c1038eed07b63a747ff87b3009e1c2479e825ea007228c3f984190836105c2738325119628bc5338b1f070e33bc3fc87ff16362c547c588fb0de223a45d29001150a013c0e78621072a3aa417c846107ae3bb41a88b0d01ae1d5409f874b0e92044412684d513f940061c389ef14ce28bc1928f551ffe3e8c5864fff840e1ecc1a9870901b23d027fec3e111193ea619d8fa89ff70f7c7fcc7b911153fde16a82df04c13fd6130825f055a0c0a7f9c7af11153fc630c8ebe9fdf1b84119872e86eb136c37487550e9a0dd43014fbf8de21f3c3aa8fbf0f293fb62f38feb89063fa62b084be9fcf256c5a582051b593f9647488ee9fc70d4c2ef81fb1e293f862de85d69fbf1734477887f0dc623627eec35101ae17ba7edc6110bcd3f667aa8b2c9faf1b5458b4b5f8972184477c85ed03f62d7a7eac2d304c13f4e33685ea9fa325742504f678c223d7a0f1c1e31ecd3dd6479893b07ba0c947ba4e338dd617ac2f3888301e60cec7194fc7870a32727bacb8b1eea3f1a7e7c4b90bd93f364a885ec9f970bfc3dc88469f9300a401583549e2309f43f98801050a24ec4798a5f1e22296a7e3c3b903fa0a127e2c33d067628027aac38519863d527e1c6d3180d396672c86489f5f3ebc3204fc18f8e1c7a7dfca150e413ef619e88829f771d4c37487d90e411e8e2d187a310893ee619d8fb78df2220a7dac04b18d604ac06c810e9f670cec5b54fb18c66153431c480b9012202a77ac0d706a607ec1038ef516193ebe0da86489f5b012c7c44fab849e1d427d4c24906f130fe5838c3f16113e9e0c180cb02053e963368d3d0bce17ac322864101ae060c0658167090615841a8809d011e0f5c2a187d5113537b61928dec9017081c4054fa38eaa302a47cc32506a20ed41d980df034223e27cdcf8b1f36154c5a54fa191e226343454f9f87b60d427cec7cf113537b61ed8dec9f3722847c588450ab62d2a7ccc1fd06a5)) (q (ReplayFast.packedGroup 6 0x277266ec9e112b22c2261fc67d112d2eae36586d10b1a16ea5afc20719d92d1648e81c08c03228c67787f9162117ce2f98a8d0be62a6c50189c5138628f451d8a9d064a232c3008e3d151e2d7c3428b451522181c8178bab152a12746608a99187e2a4c34386890b7a2cb443f85db01be3d025d5c8cb140627144e18a3d14760c948118c6f15322a4c3fb86870b7a229443f8e9b19fe037c5ab8a6f0ca63e6c1c483d906a12d7e54d8a8f1c7a232c50189c5147a28ec67f8a6f0c1a0e2466188a7114633bc817841b0ffe2a6447b88fb2046320448d890f152a2a440e0849d01ca049c79f85da8c0317cc54e88cb138a28f419286010d0a1854641901915262d7c54a8bab152216f48168e95153133564ba85a49757232c33b86cb039e3cf25afc6151906271451e8a088c032a6c3008b5f114525664ac867d20592d7e30a88cb138a28f43f987f9152e136c3788751049e09344c68c832059263634c86951dfd18066778a988be718042f98bab15b117ce3008e3d16be3354808898d0be530fe3338958968b19dc3078c3f19061b2c3638e130bce073c0818567003e12fa4c6c6851c7a0e1c8178f1d200e40c45a287f7114a106c66e8cff1e7a2b844c68aee9e7b183c6418e130bfa3c5e08e810299bb0e1c77683a716ed2d161c38f1d2062401c8178cdd168a3c5c452841b131a3cf43438f7a931b3b6c1c383251776181c781898d180a160c80a84f30096127467f8a7c9ef70e1c4528cdd15de3cf45768eed180a199c1eb8f7b10893c5e1c38cdd2062401c8178edb064a2eec45085871e2e1a2481990249e2f337434283251f4a27844ec89dd093a199c78b879d1dd140c601c803d143e081c12f5025870e401c76d832517762bbc50b8eed165a0f6c5a587b309363ba27d2ccdd070e1a14812860720623e9457d50318d0a40d480c5025a06a40645764b45864a2eec5098ae115ba081c81283531dae2d1443f4cdd870e337278ec685206a0e1c8178edb064a40c43fb88a5083640dc81e90390f4640ec78e866718de225c4ec8cff07ae3f1c4e050398d0a40d44ea8c6f207140f605580a9109140ee3438387205e3b6c1928bbb2076181c781898d1696243448e8cff03823ed44ff503b942e2cb467f8f5514f13c7637e8edb070e0c945dd8f1d14362bb467f86071e0629ec4c6804b202940e61928bbb1426292c56f8add0d0e3c0c2de8cff1f36328c53b50378b8e40dc30785f0a06f1a1461f9035815e02cc24586cca0631a14818832517763c4c7578ae5144e297c57986870d1240ce3038f03131940c633b9031015e02cc36650319e2627a461f502f8832407640088a4987f183c61f8c8317b31f8c5ec50079e46081c52b500194f23ffe0e7839508c93e961038eed093a3c841eb8ee90c9a3dee3ce88989d5f3c4c57f89e918dd35360cc81c0987f19dc75745f39c7a0e8c45388a319de1fcc3fc87ff1a9a3dec61f80af0166122c52e86cd0be6407261fcf7b1c7a3c4c3b7860f187d3dee71e86ad1e261dbc61f85c70be2320261fcedb070e0c945dd8f3d1e0630fc1038fff204a3c8c74e8cff13fd30fe5708a1f14ae30fc3038e9d098e168c24c84f29e7b2bbc7ff8cff14f13c4e8118ee18dd61f3c01980350e49353645187ff114e106420d8cef15ca289c52f8cff11ee23ec540891b121e401a66ec6771e251ab63568d4c8be300c401a89d90cee17c2356c0af01661ab43684cd5864a2c7c573838719aa1a1466e8b0b040e0d4c77086170c1e2a0c0728af49dc30e1c192820706a6035c4f68a6514c627ac51590191602384c57a86071e422e1c3278b458db21b6c5a24e138cee17aa66ec38715ce3b6c4f68a6514c627ac515902318de2c6458086870d12337430286170c1e2a0c57a8cc31dc2263266eca6513da1a147d24cd5870e2b9c5318a2b1c7a229c451841b083233fc5418cc30c1a3eb4474c8f711f6246c4878f3c8c032d7c3008ad919aa0e1c56b89cf148e283c76d88a7114633bc3f987f90ffe2b545698fbf15a23bb41eb83db1d923a748128acc8c032d7c47486011c25295636e8cdc8c031a1430083871db60c945dd84e714aa3c0c8008f7b040e409479183531696039476b88e710fe013c36c86db04be00f45a24f7b870e29547818edb064a2eec34284e7143e278452c8a570c2a320c80c8afb0d0e16f443f902d16121fdc36e88a51f36328c7bd502d92b237f42018d9ca033199c6d1500194aa0c9434283a3203216f443f86d30c2a35348008033006a364439287550f9e279436e89e8a0031a1480040c78b7a0c9406f814d018d40ae74e851f0c6d406630a90191a9a3e9280ccc830022277433390290c8a071c0b34a55870e1a1452a82071dda0f5c8058a5113b218546418dfd19da2bca805c677112d2956805832517761a141d18aef143e295c59f8a551f462c1c34386891d71402e342900d14a22764800c6151f4b320c5044f1d9e3a294a79bc5511d39295630d86771f4a1b1c4ee8a550b6a4062709c685163e0e1c4f58a2b09ce0c9476d8e1315ea3cdc585820706a6039476b80df11ae239c49f804f1f2b098c12f82d106053cde30a8c8313da29945044e138cee40347ed8b3f1616123c6338b1291d3139c5af8e131f2a28bc5338387114e228c6778417083610643f987f90ffe2c6c47d8b2d162a23a45d286f12002) (ReplayFast.packedGroup 6 0x81c1a98f230a5a202c06c88fc929b1a1c7c58e9d1e821c242ac870a9217183477b48fd864a0d4c06b8f1d16061a1c7c58f411a151efe1eb85a9070e20fc2968a6714d22c34405812100aa1dcc574804b0c1a4054478808d1242250c0e08303025a0d3473a40c197d603044dd80a314ce293c5e98a4681830e1c20b8beb01823bb43df8af714a227645668aef0fb2406c474c8c7113a367418b84670d8a34123dfc3871dda105c5f583a30f7e17c44f88ad9119a23a454281cf072a11a416184130cf2315a474c3871dda2c345348a2f0832106c09080550ee62ba4025860d1986228c7c488e88be3231c33b85f10d5a224c5e987d915a11efe20b87bf0a5a202e56c8a85119a3ffa3dfc121070e3bb419283511146035c3f9852d13e229a456c8b0d00aa23343b985eb0bda2ba433c8675091e012c30684fb0fd23ad403e477d862e21ca3b9c5b91741030619283d70b52030432fc387177516a65178a170a5b231c80544a588ce219436840c1882e0f5c06086e711460ea41ec83db070e0c94252852d1f163a744828fb10b8a170c0758f9911a914b61c388090b0218d4326852d040e0d4c2aec0d70bd514b62ae84e71c7a16a44638ec9113a1f647d144a5882e0f5c06086e711460f641ed838708360c9432f8e33094a202c81f852d1de9129620c841b11c6269c45183d907b60f5c1c3883f10223b3425246e795ee29e456688c71ffd197e45183d7070e0c944048ce5094a081c1a980d711fa2b647698a84894b339425284e711fa38f42d4d00f15b1157648588c71d923a947af8fa2894b339471984a48183228c1d383a907b20f6c20c841b107e0c94060855d1f163a7447189a71f6221e42e285c311aa07f40f28eb71022147c3c2855b0c69157645187f307520f5c20d880d1012160431c86350b8a170c326855d01ae17ac57b8af115e6231c3e486f11d8515761ed83d7070e0c941a981fd040e2354491860d0aba2bdc5788af315de3efc56e455d92160e1c4638ec920263a92060c8a307b20f6c1eb8419083633943738f8b1d3a238c478895b128e25344b7897d1222248432f81c11d5e339471988a307b20f5c1c3841b107e0c941a9820701821834252c4a50a5b231c44e8e910fb22bea252cb03161a400c57440c186a6081c63581270b52043c00580c1094a21fc29687730efa1572296c7bf0a5a1572373cce507ae1b9c757c0d7207d339657b8a5113b22bb446389818d1a406247fc23b06060972373c80907ae0e1c41f832506a6081c47f8e330dce183447e890b961a3d7c57448fd918e1ab46728ec88dcf16042bd8809101a0e1c20d83251f5a23f4373887e91ff2bdc5288acd15de231c75748fd9c66411a373c32506a6081c0fe83d907b61b9c00588fd11fe257c4c088f3133a129482246e7864a0d4c10381fd07b6248c373890aa08f0c941a9820707b20f6c2f3848f1216030409381c1123a25344b78f55208b197c822490b864a0d4c10383d907b6242c32f892312de3d54822c7bf0ab9248e486891d2089242e4bf89871216248c822c10f0382049a81fce331e3a2c0c81bc8c7112d38ce33b866316052fae2f9884315362fac71988a71406270c51d83dd064a32bc7fd86590cb62d2c1da902f17e60684596502d83ae0a9c1424e33938628ec81688a697d72fac81f90370c1e2a441ee832506a20394719503f8d0a2a6c81f83891d7e29ba81fd03f0d0a106c4e18a3b195e3fec32c865b1696247475f85fd038229bc085860b20870394093503f9406270c51d83dd195e222c7fd87b71bda40e25f5ca9b1406270c51d8beb207e40de1c48e338c2e29ba5f5ca9b1c66280c51d89c317d640da820c1db041938ce5488a9b20820e24537838307ba32bc44587b10f422a5454c864d082e38ca820ca03138628ec81fc3dd195e222c7fd88a30f6e1ffc6f68e9ca05b0f741928caf11163fec81683b50f6e05cc7b8503b81ca04a281ccf710d0e3a72788c7b110953aa623282e505860c72421c5f310863c44754502d87ba0c94657862707693d463d888449e230f741928387195e222c7fd8fc9069e40bc6f6879d0f6e1e840fe8f51076622943fc8f109ea337b419283dd1f92228481e8cb51eea24d43138f509d530f741928a2b13d6298c1c38eed1db632bc4458ded0ab623cc4cf87c1122a1dde1d987771149245665783dd1116156c1c38ded0836106474e86871ea63dba421c5f320723aa481d860507ba0c941c38eed195e229c4518cef205e193420d87f91086295c48a8f63205940ee1ee8a2b13d6298c1c38eed1db632bc44588a7114637b42ad8e9d11e620244cf87c0a0730e1c56b8a47114e210c45150258832106c76d8f911ea619440a54ea98be640944538387064a0f741a880d70832106c4518cef0ff2210c48a90112059210e3ff87f91d560c945dd841907ba32bc4458ded0f6e210c4778e9d174a3aa281bccaf1ff640da373c4750dcd40de32d86591d3940ce32a86571d3940b67bf8a4e922b2e2c0fe8eab205a08ec496832507ba0d446578ded122940b605280a904c13aa601c8ea8a04b408c57a838707ba0c941a88fc701ae2a0c769c1cf072a3b4a811c38707ba0c941a880d7202317ac7d2c64d195d3e6e0e786ca9ef716242dd4f3f8dbe21fa79ec4ff090212fa78ec6630bd5339678e8ce515fd3c764ac88970cce)))) (q (q (ReplayFast.packedGroup 6 0x2e842ae45a98b522fac1d180c1110a129420688cd082e31fc4ad8e3d19ca2e5c53b4c7f8b522fac1d180c1110a129420688cd082e256c71e902318fd33760e7814498ff103453c8b97872a073c23481450586063c209495b8746221463f840c8b5303041ee8325070a32742d448fd8d0e309a2d4c12117d60e8c0608885094a10342d484a70c1a2b741ee8885074632bc445864d0f3a17ac2f3818f0206104c06482c70bfa17fc77989dc894f129c76d89d712b516a65f588cd0d5a048402a83dd17d632bc445864d0f3a16a2252c0c107ba2fac19284a511fa3f1c20c841b082e315c3108b9698af32bc328832507ba3f244ff8a371ea523f625280c107ba105c5f58c5717422edc56888cd11f9315e2528c570182105c5f58cdd172f339456588cd172d33961c383dd0832106c19286071db63e44657888b1f920d4432886590b9a175443f880b1eae3dd43bd83b899bb030420c841b19ba3dfc4e78a0f148e3d4a66ec0c118ff2fac46686ad0b720f74657888b0c9a1e7436881cf00aa16a262bc4a501822e861ee895f864a3f1a252c0c107ba2fac252895f12f6315430e8387174131565db8a7c92f70f741c2860f1741257e302895f159a187430d84a714e9257e20b88cd12be183c800495f92be275c76d861512b5257e302861b094d235e409874a894f0e1437e83dd0832106c41f83251db632bc4458fc919862e2c3ce855b03f63bcc46b804b094e228c80a832507ba0d4406b8caf1116156c3268fc91db617bc7b1848f1d3a00fc27b44a780963eb476288030f82267c4af897b0b4e129a46bca4b14262b8c74e9039184d129606083dd17d6235c1c38a47141e273c7768ad1195e222c5c58eab1bda3dbc819879d03f6245461384a491af2fac46680c107ba105c46b855d11fa2ede1c38eec8abb03047d283dd070a15745d0ceed15dd1576192855c91af2fac46680c1082e235c81190008abb15741a84b979ffe29da5aac5b318a927762cb89508b53233435685b90ebe1464368887710da16a42cc81c706220c5c00c822491af2fac46686ad024201541c280c107ba0c945c58fc91d560d440fd80d711ae40444adc385149e285c56e860d122a228c6578f731f5a40ca46bc8cd0b721d7c28c8c230b533bcc43b886d0e420c442cc82578dd620f20a5c48f0bcd03065f583250182095c1eb814b070e183c57b8c9d0c2e2a1224ac4bb1a69052e1eb8325070e3bb41a885a901ca052c30b8a7c82970e1c19283d70c0a0d442d480e50296185c53a414b8fb20e1c19283d706a2037c7c8834f03fa2eec76d88c70832106c20188930c9a199c5aa8d9d136626ec4ee814b0d0e1252405c0ab014a3d822d4c3d7070e3bb42d4860f15dd16a62d48b968f7f1a1c45145a98cee19ec3338b5513b22efc56642578c0a106420d8417107e0c944ad8a2f14ce27bc40583871db6330c3078af701ca32742d48353074e2c340fe87bf11ae2edc0fd89ef14ce28bc3028ef3162a309c40685830e6a185412b8ba115d12ede3ce87c7176e2c6a5d0c4f909ee301479b495b9742256a5dbc809114615fc3c14ba18c0a3b6c7c88387064a2eec4638417206e193436186670cfa2d545ab8ba1159e27445238a0f0b7a052c6fe887f1d362b525d0c66716aa19344638467062e36744ee8fff0b7a328c4e049f18f3a1f24772495b918e256c4e88a4919262b324adc8c7082e40dc33b86c30cce2d544ec846711d30c5c6ce43a9840e34e2060cbeb0182105c19283a3070e0ea41eb8c9d11d229a456c8a85119a01660e7839508d20b0c2098193031e1b440a285b900b123a6192838707ae327477688e9118e1ab456889e114fa100c4ad81cf1b3a269e2db86d091d3231c3568325070e0f5c64e83a30fb22e5c33d86670326256c567840b0b7a0af416388e910fe2b543698ef90f321e542ca848318fd256e5df894d805e00c44e088ff839e0e540a243a9870e105c19283a91dda327440588c7176e23f65688fff14f923a643f834f0dba07ec252cef315a50ea61c384190836105c41f832507b60f642d483a9145e27bc586880b0c1603941a981fd0f7e193425248d79d3a3e2c2ab8f390bb51efe072860b16ae176479c8922894b105c40580e5064a0d4c0fe81fb15b2233453489f1094a3bcc58a87bf11461a1436386cb0b7206fc6358ae88f7f27bc5338a2f064a200c4068b1b1d3a3e2c3758f391e763f8a252c8cd094a1fa21d4c83f08320f642d483a8894b073425245a9870e0c9437e820717760d4c81880df1dae235c43f892d127e1b6c36a88fe8753231c35683a907b20f6c2d48685176e2b444ef8a1f13c2295c66e8c711906300c57d889d0b7a1a1c326902a8dcf0c5c23345a9918e0ea420b88970c9a199c32f8afb0fb216a232fc5bd0c6516a656789dd11d103065f5838701821a142d48af714a227645668c831806197c7768a0915dd197e57b88c713ae285c5278387082e0c941eb83db07b21b9c32f8aef040e0d4c06c88990cce2534576465f918e2b344ec8a5113ae285c527841b082e3c4c6378af315da22743438d9d062e119c36288770ea63ae457845a9870e16a477685f1161a299c5178685070e106420d832506a2035c78e8b030d0e23c448889211d8217b454284b919862ba40e0860d1f6916a61c384190836105c19283d707b60f642d4865f0f7e) (q (ReplayFast.packedGroup 6 0x1a5c45845cf8cda17ba027c9d1009e35b21acc6a90141013e76b804f070600540098011064622044dd89b3006a009401983591a7a27647d689fd20061c944f085cf138a0e641cf89ab135231540728df106a6400410086591e31173e4f083830646173c43f8fb11fce196c32c86db0db20e0c19189bb1366009444387bd0e021bfc65a834f0bb62d0c4e480db073627027d8cfb11111173e1919013111222343de87bb20221c142e78fb4a02321e44dd89b3004a177c385817b2021404e43c89bb1366009432c865b0b961c1c38587bd202307fc666500b8b9621fa801c015002600441918881137626cc01a80250066400c4f087230f8e1d843a989e9132e269466d86dd10061cb411a823310fe22944518f3912b5400e00a8013002227f41c1879d111622240bf8659064640047f38996a0030e0c4dd89b3002a004c012801107320e7c4d589a918aa039465a835304023b5443f8fff8e06176a7f3c3231ede3f8e77482071f9317541a94fad86b200540098011009e2fb444989ab0f3a1f643e489e113d20e4c1d4899686b30d6476bc0150026004401a8031005e18142f689d90c0e182c4d689c10b7214540e7813d0bee1b3a1acc64d002a004c008804f064626ec4d980251f1227647d689e106b227f4444888d056e1eec7d88ed70e0a177c0bd834d196a272476a839903fe265a76bc04f07060c8c76b8fb586a63dba7a1c8131e853ec643f86ff0bad0d6600a80130022013c1c18f8913b20c8c7da889507ae0d644d583951f613ed63268015002600447d689e106461f244f486d710fe16f433389929f5b220401a80150026004401987250f3a1f6444489fc9f13183c6c4404f802a004c0088881006a00c401983311356013c5028d890bde19347c489f514023eb44fe8889111a32bc3ce83d7132a1c944f087a713623ed420b83c51ad735ac4524fb58d8611927d6c013002a00440278fad14093e267c4843d1f6a364641086a91161013e4e8804f1adb27d42158f88809f0054009801113a20cc44d5888100ea00bc019804f070e271418c8fa30eca1d6c19c82710ec227544d2822f0486278424e86d519b61cbc14e87071ada26c2027c013002200544e8888100ea00bc0198d91009e1d8418c87650eb6278413889d5134a08bc24e86d519b61cbc38389b10fe61e743ca82eb06720a72027c0130022005419889ab0646220401a8033132e013c1eb834f040e2784392879d0fb2222c4fe404f8026004400a8331135627446c88997009e0c8c23581bf1f9226a4072860b18d60d4c4d682070ebe27827e4c9d10026004400a8331135636444cb804f1bd7073c235404f802a004c0088323110226ec4d98035004a00cc17c88610e4a2784103834f06a6098c1eb80e501be039c76b889513fa315443f8ba10db23d045a188e7196a013c32c86071e4136460098011002a0cc44d589d106462204018802f1b2227847d18997040e0d4c07289c1039e37aa7d1c02f00663e8a7e3c33913293efe10387089f6b10ec0504b698d362da27d8cc9d13513eb601a80310cee17ba7d1c31904f53e463e387249f1322cc45a882310421aac05049259daa24941054f758db21b6c5a14141806200bc0a04f7380462e0c4d24f6f866227227b1c2e111d93d8624f849716793d5e3ce87b10e4a27827a9c5930c913cee30785ea9e6f082469c4efb8fa61f4403e4ef580f201dc3f74ee5880e102403e4b89912a224c20384091711310644a88930e42064c6204edf87f20fec6cf807d0ade224a766c7c710d93b260c383d29d87081c54f4eb9879e0af41ea4eb583521b2216bc2d703ba0a0a757cbf707a60bb46fb4ea584421c8274dc6d30297052c3834e919106033419f80469ccf16947f389769c671c24682c87b069d06be0d781d099cb10d41e64c7f84421f4c3e8836506d2063c03e4b3b84022cea62bc6f11dbd31561f18c1d8f7a222a5d0c6db064e21fa5c1c6d50ff22e0c3964b97807e2e825c1c7f91146160c5cb803f114a2e0c0d386d50f6240f4471896b0e0e160c5efc46f09992e865a5895a972f1fe436a87b1108a13a43834b8385ba36aa5a3c3dd06a127c6354882f117125ee37986f51361256e2c18915834e2cb2474c0d906520d4244ec5eb0bda064c5ef47739cee2e0a2f8c6dd168d157638c871b0ae5129e4408e66894b0e1419285b9094a129c0728d63119a1ab458689e1114e229434287f30d8e320c6ce8c030ef9129e2dc88cd0d5a129c57b89d915de081c4f888a7114a1a143f986c711d221ca296c4b51fb5129e2dc88cd070a0c947558cc30a5a1574253900b145d157646686ad161a278433b889d183a1b42296c3d71a36081c2f88b0c894f16e45dd852d14ce229c4528bf30d0a1b1c71986891d3e3bea252c5b9119a1ab43af87730a36123c01a84b7094a2bdc072860b0bbe229c32686850d8d129646687d9177e2274474887680b303045f584a500b2129c30283dd176e3b6c4ef8a1f14ae2454812897b0ab9129e1d18885081a233425345a98032006c02144a787ba106420d8325195e3f24253855d18ae19443108ce51496284c7a9455d8c2e183c53c44a787ba1814445879d064a3f2476d8387193a129c2dc861b0ebe21b45278a170fe6245445140598b522fac1d180c1110a129420688cd0d5a0f7420b855d00b231522aec5a90182) (ReplayFast.packedGroup 6 0x166c050509f902e1e4a801c383009e00c400a8013002200cc500900313520e2484ec369139133763108cdca07f1b7c37088d89f23190478cc59b0f25066e0cd819d114d0c7e173831e9dc303948434ed1872a3a9e08c8be29bc7046430b8bfa9baf10d445c4d8983a21b3a642c2f104a127a6179825084b309644f286e9214125361ca81cf08c117d6117838084b309644e845d384a20e022bec8c1116515261bc838102320e8212cc015002600446428997207e00d4019909d135609644f685490ba63fbc4a686d30dd61cb439789e90afa1c9c3af89d50bea105c21588a513e917d611780130022005484e89ab009e00d4018837907020e5408589a9009604a40728a050c1e17b22bec015002600443ce87d913fa222444583dd0efe0f8c1f2857d08ee17d24a6c015002600446428997213a26ac2e98fef04b227b401a80330e4a1c8c7c8879d0fb21d7c4f489fd13aa1b74444888b07ba1cb4397877f07c60f9426484cb0beb153476845d384b227b401a80330fe6174c39287231f2221744f48803214627d22e9c7f30dd627a440189f51186428a2a4c6051b122764305894c84b3429c12c8015002600446428997207e42744d580350066152439a872d0da621ec36e872513621e74770884713fa095444485d306a5152612c8605098e152484f8dc113e915262638605006a00bc00a80130022167c2768515135909668538de3085600540098011190a265c81f909d135620fc394804f137600d40178033213e167c6eb8edb064a428436986eb0e5a1cbc43f89e9098e08bc23c837907020e5408589a904b21e7478c872713fa1db469785f50a290966423877f04b2152409480bd1d4d428602788829baf378c00a8013002232144cb903f213a26ac215804f132a375c42382ff11063fbc02789b3002a004c01280110da61bac396872f13d208bc12c87810efe0de41c082d708ee0e54085893911b226a406c81289baf005400980110f3a3c644fe88bf1bad427e00a8013002232144cb903f213a26ac01a8033108a21243ce8f190e4a27f436988bf0e5e225412a905787ae0fc468d89cc9bc700540098011190a265c84e89ab107e26ec4d98035006627d43fc88431766228c0d38de320ae107442289550f3a023439285830da61cb26f1c015002600446428997006a00cc16e82fd0e5e211c3698de2a13b013c0188033071a0da281fc04f07060e1c81f5057937626cc4528c051146069c4a94c859f12004c00a801114020e4c854802320ae26940278c8502320dec20b842b176627d2642c0150022004c82b89a514020e4c642909d135642a4011909f0ec627644ea89a901ca4282855c1c70d9142a61c987611f45428685390a10f3a3c644fe88cb2072224a850c393005e00cc8508271045e1cbc422873510f213a42ed50a78fe61fe44fa90a5918a428e21588b2a143013c17c8269108e32243fc842b13e9427e00a80110026415c4d28035005e00cc393872304f61e7437582f913d21fd44234c858726005400980110c0a05046c48c84a13b013c0188033071e0da2768c9bb136600944778cb5126a25b416b87870a4e23641948ed0a137077c0ea834ea0af00d401990569f2f1bac7cb50998b8221fa84bc4fb212b13dc2bb85a6a127124459e5091893a325443c85da9f2300d40198f909e33005400980111e31423e1fb836aa11b18fc3cb4f198f421ec478c89b10dd62782845c651111942265fd8992a10f16f432885d8a10b10dc1e650838c2617b2840c29907a941fe494820ca0fb160c396501b905e406a7adc299086e0f52101c2031eb541ee36a89a4a0f322f46dc5077914e2fcc7d0507591aa256a839c60f0bd141c609381bf0d9535a63048d68a0df1fdc5bb506d93c20054009801113d241ae3d38e50a0d330142d2506791922252832c7bb1dd2418e2ab8888a0c302e40a74ff987c63fe282fc035005e16e430a851aa0bb1bac3924d6d9ada27622e7c0350062173a82dc0e50c1626ec0128ca30bb605fc2ab905987d223844a445f3802a004c00889ab0be627d282bc75718e5412632c8888990b41244ec45d38c0a005400980110c9a174c6428a04a0ab23e47b84cdd806200bc66e444186d211041b5505388e2149a828ccaf1355413e470894907cd4136301861109c9412e355842f118a22d2824c60b135141160278031006610041b5503f9c9a27227d6c3eb079901d6174831c809f00540098011066226ac02783231f5a276481f9045112e0f5c03a89a9208f0e2464e4075809e0ce4198807500e640fc82288972006102a822c04f1196274281fd03f202340444e0503f9f5a276400a801300220cc44d5804f1adb35b40729039802a004c008864d0cce338c4c95037917a22c2815c0e70bb1409646588949f8f16f4651404f8022005400989fd009e3f1a811c1291a9a04b27bdc30d05ed3dbe0e786cb0d9a18847bd404f809e222c1ee8f6ea03720c405050199196225a809c3dd111535b600a8013002200d401886050c1635b2808c9d1200700bc67f50018c2e27027a9cf530c893f9e121842706fd3eb600a8013002200d401885ef0c9a19dc7d689fc9f6b18446c44fad809e22227abc6170bf9013e00a80130022013c01188811e3300d40198f56809f013c46689d09daf14f40504d6d8bda281269ec2990f29271669e8a048dff))) (q (q (ReplayFast.packedGroup 6 0x42d44d685f319a61ec44d889ed13271bc47a145f3802600540088a0113fa0fc44e640a1a00600540098011005e280412c89e10726265c10389c50062279402789bb004a02841a980e101b217cc43c87090e1615642398b4b11de24fc4ae84a1009639d412f82d106062d7c5ad89b08be700540098011005e28041c989970686264c4ea879d10fe0044009801513fa0f5c12c89e11366009436d86d911be252c83385f293ab096485889e09327400c00a8013002200bc12c89e10726265c103803113ca26ec4d98025144a265420f89930e121b6c36c90651679264e0088015002609644f08a25132a0f5c027879d110e1ec43d389ed13620f3c1e688130de2051c14c87930a3a18dc4c981631dad02861eb8015002600440178a0104b227841c98997040e00c44f2804f1376009443d887d064a1c2438589950f3a156420f89cd110e1ec43d383e513da26c41e783cd196a204c3788147053242cc85a8471135a18dc732899309b2058c05049cd802600540088a01204a27f24e2c25913c200bc8018015002600440728a010726265c103835306ae21ec43e83250e12176415b888720b500c601889d092df139430145d3893a354a252cebf0c0618642724363809642a2134cf89140900d632b888c806309644f086d50e5200bc801804f00e600540098011071a0e541c989ab1352265c7df803104d2264c01a8995083e0d8c0b489bd079e27f41eb888d0c9a19444e24363809e004c04d811f0ba500d64fa88fd002a004c00889971356016401a83598d12229a134c01500260044017838d13560e544d4825913c20e4c4cb82070daa400c7df835904d20054009801113fa173c4ec80e506a60d5c43e832520b509a600880150026400c017838d13560e4c4cb825913c21b547df803113ea1e74394804f170628943d389ed132a26c420f836304d20a6440c84a5211a0f52134c011002a004c017838d13560e4c4cb825913c2400c5128995083e1ca4027825104d2248e08f8380894b107c1c982590532206418882f710de21cc1b885030ed509a60088015002600bc1c689ab0726265c12c89e1200628944ca841f0daa3efc01889f5072a26a4394804f04a202841c08575021609a40cd8127025603940258a051f6a26b21b1c011002a004c017838d13560e4c4cb825913c2400c36a8fbf006227d45c188cd13d900c6215825913c200540098011006227f43d887a713da26c44618815116500c645f803084d309644f080150026004436a89ab132e3efc10389bb136600d41ac82690e5e229411a895284d31fe4134435984b2278400a801300220adc62a835713fa03944914269937626cc4078b2d12de200c12c89e1040e3ddc2ac80251d3e1f0c0a0c3e501c20d5a01ac89f002a004c008825913c2265c4d589bb1366009402c8cc31db63a7c452403184b227841038d090f3a415c44a402f93a2013c01789f508560dec1bc8031118a22cc45a81b913d100c612c89e1002a0044009804f13a200bc4fa842b1b52269436a8379045e0dec39787f304860d62017c25913c200bc0a089d1002a004c00880311f461d943ae8f7280672e0c0114031802a004c008899704b2278401a8023005e1ec40a084e72006013c4dd8031004a00cc68b888b07ae05fc1b189ab18aa41947df8ee900d621ec36c89611fc6128201ac015002600444cb802f02822744801825913c2013c01a8759134a1b5472689ab144a3efc4ca879d083e0de412882f305ca23342dc8872806b417c0a0402f82822744801825913c200bc00a8013002227f482289ab13aa27d41348cdd135200d44e683251f46265c4218207018212941a9861b01ca27627d1c25913c200bc00a8013002200cc13b8fa3048e08bc8008022806b27444ea89f519ba2f8c4de81b1006940066d589a484d327444ea826913e935b608f837a93ab013c2158d2f13aa06e41bd426993a2232c8018cdd04b227840098011002a41144d5804f006a10a40e3837908ca11a41eb83f104d227347768996806b050430a89d1119600540088013135241144d581412006013c01880351ada0dec0858e1313b2039481c90709adb232c0098011002a41144d58427014216bc36386771ad900d63428bef009e00d4017837b06f217dc34a851501421af4172846899bb050466e89d093ab013c2158d2f117e0de445982f32141248e2e78a04828327547c489d9002a004c00889d1009e00c40199001028226a483689f5213a09644f0849d002a004c00880e51246176c08585bd211141b62158dbaa00327547c489d9002a004c00889d1009e40041bd810b023226a48368dbb13e941b6027803100664274491c25913c2127480189bb004a039484885df0bb6049c2ad88790b82066c0bc8b87124608245a5500184b227844ea89d9093a0054009801113a201cc20b841f084e10a42158167014227d4453868520da27f482289ab2002264c3338644a00316f42ed80e5200141b612c8015002600448368bdd132616f432885d6a173081c6b1887b170d42de2cf82f910e142d624986d90e1542ce4d9802506520c9c5a145f38022004c00a89fd07ae0fa444a88bf0be542c6103804f0e121b4c4414c3d821630f2857c68d0c8142b62d9886ca153132427b50a7904e38821acc8b903720d6280dc8bb116939360278e4c93d3004c80d89e8a143) (ReplayFast.packedGroup 6 0x27e4877823311b137e61f28df906ad43be4fc80a3137223bc65a88d9126a0c9c14381e4a1db263c05880ad012609ec3b290eb89ca43a608e8602a1bb1bc452e86f70df2263c05a878d0da627e405880ad0146024404789b90126222438487071a120824100848f0aae28f4138822f0e6611bc5a18cb50cb6195c5288e8d0bde032c3224d5d94b21b4c874478d8da61a5c86e8d5d14b21e3437890e994c20374873c7a70e11438e440839306f51e36058869714da43746ae8a5914ba2e0c53280b30d0a228c3f988a7184e200c530878d21c31adc439478d882e220436989f9014626e43ce878d1112222c383870907ae05fc1598557079a3a745224d5d94da1a146ae88a2a1bb438453290dd149a1a5c53686850da6024c45187f321c6179c5288d5d14b232543d38a610de21be437b84e5131e439608e85fe9abb1ba43758d5ca1c702cc058807121a21c4438a8870a1c31a5c86fca6d0d0a35fa86ed0dd14c21a5c53686850122023c049868d1d1a437c7af8a590f4e3a6a86fca6114a216f432888890c621dd445150dd8d2e29b405786f10dd6297452c8b8314ca3dac52450db8ca2222286cc485098535fe6bf88a2a1af02cc05786850d9143560b28648a1a7035c09650d1890a12fa867c4851f11433634b903484630bf411882609f330c9c7cc50cb8716012c0944d63870e358a864c6451d19431e07f85eaa18b1c2c43d8352a187107c8608183166943061c68366a17f0c6443750bd880a1f5285dc3f706660f32859c79f0efd42c63038cf49fd32cac7f450a986fa32141bd50a1832231ec84ec01f0209425614d8798a0f70da41b2818f20f542461998365211b0fcc1fa807ca1130cd4377836906ca1c84391818f0ade41ee165807c96a31be43c482c916a22d4a83ac437105a22e280ec2d3203941c6444888d0f6e0f8465a5067892217541ab8351056a07641948b3ca0bf1bbc392505b8ae2064c03e4ecf8b863b3a82bc81d0d2a16720b7c6310cbe229c2c0819f017205bc17088f111f62cb448c88d91e82053c822c32b10fd410e821867d1b3a300c1fc8894a087225c44983fb180540e63ea8409112d40962dc861b0d8d404630785f8a0071d6c800c2450e9532ee3dd8cba9fc70f741f1841d128a32d27dac8c9063221da7d1c6631e753e3e30390909ee703fc1b34f6b8b7223343684f49805a00ac3864f43937e28dc4794f2b80d626843e04f299472006400d801713513bfe3fa8aae9713143463d401180222e2276fc0111dbd1dce00887729dcb0044772498d802226322d4c0110b512f660088bd89df7004477d4dfd802237f2640c01119012606008898098ff004463f4c418022310244ec01111393a460088e909b4700446d14ed780223d2274fc0111ed531b60088c6c9cf700447944e7980223bfa739c0111e5539b60088e729cd700447364e4d802239e204bc011012d38ae0088e6a812b004404a40438022010a63cc01118f102660088098808b004402240478022011a51ac011146937fe0088e7a9b3f00446cf47e980221fa26cec0111b392d4e0088b529b2b00446ff4cdd80223652649c011192531f60088c7c980700446014bd380222f4a637c01118dd28260088a08977f00445df4c71802231c2338c0110ce12dfe0088b7e80fb004403e47d580221f524fac193030e0f421aec011008e01044c789f50f3a19dc74f899b1e8633741ae8e2b004639342f785171ac2218c44b4e2b80223a7c4cd804719ba3d0c1ae89f50f3a01047158e4d1dae145a66ec0111e863a7c33b89f5131e3dcc44b835d0a1a17bc6b0818f0faa33721aec6771ee6225c7a18e9f13ea18747c485ef031e0d727c4c56f097d3dce7a186b71cc93d0e0088e9f133619dc4fa898f0bce123c7a18c030faa008c66089b09e8700444fa86770bce15bc74f84bf091e17ac4cd879d008e0104080818f1356225c76b85190e0e3ba436a89970eba269276bc6bb1cc93a7e74f8e618022398274fc6771e76004433b89f51cca263c5ec818f0d6e225a732c0110086011c3014e4d802222040228047091e1434383874d20f538ae00886fd107e19dc4fa898f112e33746408a0099bb0b2c3f58da5096a179c2f7861f06bb0d7408149f58cee226c44989f514012cee2b0854093eb0044223845718f127b63f9875093d31ec45c249e585760a724eac01113a927863f08894922b15e448a49d193a228024ecc8bd112d27563f987f9146a26924e8c011008a010c198838d06f92736378875092b300444ac49c9917a224a4e2c49f092e2cea4e0c2dd20e926ee11a8f1f0e5d25664658958936708140ff8b3c8be70e4c20f8e2a8b9f0044022804306460c9467b899484d308041938352805f0e4c1bf4025864a3a5200ac0e52171004e1c4904280230094008860b202100460088015002609a2012c02f004a27041ca89d084b31bc44148d3c804b00bc01289c9071a2742039c8bb1165013e02590951ded009600a801300222714502802513a209644f08209005e400c00a801300220e4c4cb8edb132a013c62a89fc809f107c02780730022173c1f889bd02d206c40d48381045e097417c82ff1f1e119a050c84f0d9900c63ad8c12804b004400a801304b2278401889e5005e400c4dd802514020e4c4cb820701420d5c1a78d1b01c221ec4ca87090e161e742ac8cb52166)) (q (ReplayFast.packedGroup 6 0x4e65f8a69014626e444480130cb201ac4c840b18162228c67787f314c21e5429f80dc8027004c6a3868b14c2069c7134a41811e02440498e8d091602c4520864499a334944c74a4191060ccc6ba41e1997e29a42de86510c1602c42ec80e51482175c8458889091e126424882b70e4a2d640fd8221147a012c12f81e103be21fa46dc60b197e29a44fc80a30122023c4dc80930d0a1a5c34688db14d9263e305848b197e29a44fc80b3015e028c048808f1372024c35686cd219a1854342868d14da293446dce8d0ca216f42ec80e30bae422c444865f0c62228c45384990fdb0adc0cf85811ec501b62458cbf14d202cc0578091011e024c1eb87ed07ae28e42458cbf14d2171c05880b3015e0244047806f00da024c4c788db21162234746865b0cb21a343648615149a332c5208cd114ca2334695841099a3122c05887a114c2190429f8cd09997182c4fc80a31372419c5fa48db87ae236a17dc2fb07ae1e7446dccbf11b5263e51c838307120e2c5208a3d1492088422383311c5e33723f6c6cd0d1a437217dc79d091632fc53480b3015e0244047809305f61fb436642fb9a461e742458cbf14d202cc0578091011e024c17d8a4d0c2a1b243f6c68d21b63a3217dca390f3a01bc0388cbf107e1fb417d860b091629a40588091011e024c6658f8501ca421c746868d0c8a190429f888301a635d419f898e999728e42e38d4f1de2332c1c68a489de3182c65f8a6913f2028c4dc81fb044228f40258e7505fa0bfc52488c514da222445188a70cb619643ff8f7911d9353e51c838307120e2c5208a3d0442332a17dcd4f0027122c3428d47197e29a4048808f0126222432d86510cb23a3417d8d490025351e2bc85871089004e30580b10122023c04981a5033a33440098f8485f727e405189b90d16262c4c88b4b11c60bec4008846997f351c65f4d5d9ffe2fa26a4c53f0c8132fe65f879d0d5a02c46a48a590c2e183c30a8a3914a229347c780e5179e29026a4d0cd14da32fc05980af1a921b343428ef0964b1d5c5924cbf9a92224a5a3c51d0c81288639687350dc208e23c5c0b3015e1a34364445783a6263a06ec29b131d02c622b8a69168e29640588a510f1629743788a6101ba2884526849d0d5a231c6ae4a2181ba1e2c52e8071168e02c486c80b3015a146c39c851481bb1e2c52e86f1168e296406e86d30e121e2c52e86f114c2115c5348b47091629643ce879f172a29923c5cb4714b202c45288cbf0f16115c534848b0da618545268c950f3a224c4e48a20997f1e2c22b8a69197e1ab434b8a21918e288264ec369019233725fac389193a03945fa478b8d0a2d1c52c87290162294436980930f1629345c38d7f0c0617e406e86f90dee04744c74d7f8912139265fc48b016602bc364478b8916185486b40b1968e122c0388cbf090a43443c585eb1afe1be44c780c901622e42135c38104d60dea058cb4714b2024c048808f09161e2c2f58cbf090a35fc37c898f01f23e1436986f114ba123c3858207147a01bc115807121a202c405684c709fe305411782749aff298465f848f1afe32fc2478b4714b2115c534848b0da61c1c3ce8b949aff2d1c52c8d5d998229923c5c071168e1e2c65fc48b1957183c2f34a21944229925a3c6e90dd6115c5348b471956299424586e90dde1bb44c786eb14c2115c5348093197e22f45368cef0d0a435c30a90ea997f40d486690de995702cc058809101261f644388877117620f25a3c70f168e29942458457172a29a25a3c48b0da61ba452e86eb14c21fd439684c70e1e1bbc376898f08ae29a4449811d0bfe1adc3014a25823a0e02510cd7f14d9115e24584568f1b05941e94457816602bc3c686c9011e0244049878d00e2115c37586ed0a86190474686e90dde263c3028cbf147232ac2de86510dd629843748a5d11021b4c05980b10bb2035c0728a410bae422c4448c970ab20f5c15b879d14ca0dac389822110e228f43f98fef0e5a11bc5ac44578c0a1e34048808f0126357437886f90dee263c510838308ae3e145128a51197e28e407290871d1a2d745228325168d32fe30c811312dd28960498091011e115c7c2806f1aba1be41158a250dee263c3c685ef019232fa864c655111132fe37b86f12099289652c8d5d0de2297436980b3016202b4038848f21a21c1c385850d0f3a1ec41038a65147a32fc43844578c0a357437b86f9131e01c486484570bde1e2e30890d088af1bdc37c898f14b21bc452e90c914421e344428881016602c4048808f00de01b4049807114a24364512822706d60f5c8458e8d0c822d743c5878f0822115c44588730f622992512d0c90f1a22144408091011e01bc0368093073228940fd836b07ae10445ae90dda1163a32512c6d3016602c405689e90e122e1c532879d21b9288652c86f114ba1bdc37c898f11021b4c05980b1015a289451090c906d207ec4f487090e1629943ce848f0bde29445c390dd949a1d9428b8cf110e143263c68091011e024c06b80cb01f2191452890871d1928863c688810122023c0498a21143a294406b80cb210e4322512ca590de2297437b86f9131e02d43b8878d11021b4c048808f00de024c7c2822b21ba1ec43dd87bd14ca43b451e8251070e2894103870b1376123c6fc90ef092e29442f780c906f943be4dc80a311de) (ReplayFast.packedGroup 6 0x4c3ea5187856e413a8c2c209170a0adc1a751838eb2207426c874ea303004c73c801700360064023874ea2ff004c337866b00f9439e36b90e6a2fb0b1c115517b802609c45ce8056a2c30ce45da86970c1e047408f88b90bf21664887916105de0f540c28168a2f30e5c7565177918236e28bac2c906d545ce45990f7070145c600982211d4a1c8c2b7907aa2df1b2c36785690b754236009908ca2db0b1c0c98410a2d70b2c164836c9c7f03ec1cd8e3ea2d3422c549484d80261f543ca40a1909a02827b6c01300363db287ec01306fa1d3487e874aa2cf16548b2c64b175a19048b1c1872225458621b83cd05de22e2701c1bb1c05457e2f585ef0c3612fa8aec0130cea19e403e515b8f321e4c177829ca2b3004c00c8017003626528abc79322ae1e5a482c9051219455e37c82ed053940e600990391125455600984b91ebe1c7c3918e310ae20b2403e5153813e0a642a25151804214ec14f514f802614dc03e8669229b055c3224b9d8eba2e728a5c2151ce1452641888b8a22706c488948638d96218c364505789c616cc82b5147831207428a2c7a1155d450e0dd9138a2831d4c3a54d778c0e35da89fc41717f144f626b85f8a277200c55750f98eca43e289cc1b30c8944de46690bea26b073c367513385ae24d465a50618c6e18c40d09060a2631d9443b430b861621ca897c31708d544b636b8c94a257393c5575129802621bc43683170b6e36745df88988237046c04a5127838e3e12892c1c70d95448e5c18ab0a243004c35e81cd1b2a21ca0a7c2431911030e061814ea23f093c3a5511d8b2e30227bdc1e71ef608b2729c6d71ca5446e2b18542a2332afc1038a8aa22f192c320818702cd445656287b1157d444e0678166a223004c45a90fd1161443e00980170b513bfe5588eff1559443608981070289442e1218378a213063c20a510788764402882c6a9220720ac4585101905a22ca87fc0130032006c00b89fca1fb06dc5b950fb80a609ea87cc05304f143de1798e78a1eb047c2fe4e79802639e2060c3430181133e43c84ce80b30d0c02c484384a6210a5f5c89f17d539563b88e549e6f1eac79b4e2f867a38ba41ac013030601f2419c833013e20d2733c0ab1ccd030644f80c09fc70f947f1405984a601625fac60b17e9210e44f8842936700ac4d949c5805627125f5c34317d53ade01e8eb69c6f220471b4ec593c63b12859c6d7216512563ed84949cd3166c7345003903e400a48ac0ab1229256e01f895a9cdf1bd473750958df24252879c82513993f9e1c98fe6a19f183c7094ce5867233920f1c2ab03c53a863768ea09e670bac79940938b22024a38ac715219d27960f489e492f71bc44bd50f18026006400b801b134943be0098019002e006c5004c5998b243b600980170036006451a4c098026302273cc0191cf143ae0fd848f0e4d437e1c6842b06f1437600e821b19b9435e19f8882a19b03641a9406fa03a01ba833cd810c8140d619c843506f13d8e198811907220df2778c01d0205390e1988cdd193a00748544de7803e059a6bacb4b1229353e07f839d06d134961cc8364894f121c2534d2383d2089a67ec3f71135301e603851499a3046460d4cbf8bbe307606b836c96b30a6c3ca4a6d847e0de2534c01d020d297600e8a5c917f22fc5f64a6592c6133252ec1e719b929666f385d694a3008426140718db601c2526c79f108929262158c88948b0f5c1b34a3d901e229416e848a94731e747df49f987be30724dcc6d50e0d1e2e00f81028d5b0e441b2448b8daa1cba059c7a70dae334c057c70907ae07ec1b240ad83ce089a051c7b51969024e24384e4811f1f24449407183aa1c22037c8011091004e3568d23002629440478a4d0c36122c05780b30d92028c0498a6d0f163d7c52c8cbf14d21a14056806f00e220fc5c187f114ba136c72188a30a8233f246dc6250efd028e0098a510c1e236a047c0ad1492023c3068cff1471024632b86551695023e3568a49118a29b44668a65015e122c059801314a2183c364868511461fe452e88a7082e20043ff808f0122024c3c58e8d015a33fc51c80a30836291419c80b1147a0e2c0258f78814732fc53486ad1492231453688cd14ca27e405189b911ee2d644fc80a312a5332e41d879496b33fec819907094c300740b346ad8026294430786ac8027292400980ad19fd290632d888c931f196424c85d691b702cc057848b0fdb1a5c36444578e3e1c94137876c85f73ec425141e1882e312a0b7c0e506ad03763dc888b055e211a058c3931b5101b610d836a802728e40098a590c1632fc53489f90146024404789b9012601b434286970d1a29b474686510b7a17642eb88a3092e05ba036c98f091632fc53480b3015e1b2430a8a4d00da1ec4691406d893a32547c7888b11121c3436c86db0cb20acc5ac40139472182c2458cbf14d227e405980af0146024404789b90126004c30a86c90d0a1a5c3468a6d1d1a19442de85d901c6175c84588890cbe18c445188a70a961fb2009ca390b8e01b46a7898f05f629244668a65149a023c048809311b607846688a6d197e29a45208f850026222c44687b70cb6332a009ccbf14d23fe4072808f0122024c746860b091627e405189b907ca0f7452286450c8205940588013110e1e843db85d914c232d476a853f08ad))))) (q (q (q (ReplayFast.packedGroup 6 0x4a1e286928589fe17e2941cb231636336c58a52818d0a499e453927a96d70cfc5b59266a4db1c2c72a8aaf040e2a62933cf53077a226c9338593212a123c936913f24f549f61cd8f72a4cf499c320852f24f949fe3d38fbea4fb008491184bea4f7395c59152799612200c583526d80421a9459b852f0b2249b293bc8c10d8d499e93792669a0f341c55a5275a4ea2c8a683ca9f1a0e2c3a93aca9f161e397c7df8ab4a4e72c845898cdb1631360e6c18b090dba2c1a938d09510661672937c6ef1add49b625f926b8a1a17e2934cb1915362c2c1d48ab0a4cf103c7115265963e2c6c6768b0ca4c70d941b5839d0209498636b870aa4bf2d7c548525d8c8e0ef444d525b8a16143436352598c3617e292bcb1f1636330458652398ace12f24eac9d50ff21fdc4bd89a48f23025c04a8099110a227c41f883909ce1fcc33188a51146105c34286410f2214dc2dd86c7119e2f0c3318f1d030648e40b3845d039e0f341998fa6a4ab154c7b852538132025c14f89b100f61fdc2a18bd70c81494633190250c3616e44668f1d228e1b22019c0331335493e03e85371c5549360db81b107a9492e58a865115f944d603c807b082530fe46691349413232c61f8a08a4931ba4923c5ff0bfa165c6bf5245834a04aa403c235100e1cba921c6990d2a47e600c91f8934f23344d35241861a48fe213846893c3101c4f0508f8666423a91ecf531b02192291dc8171032443a18dc87310da0b8c15c8761063546de03e91ad236d48e636485e70ace16ea91bc56d235931762dc8c5ca46b1d848b8523391020da2918c6e90eae08545be522f8c26431a916c21d06d9484e08b910e9d271ba43ab874a82930524749508381fe420a908c6ab0d5239e28c7c6e9231d0d7619e833b06b9380e0da833907aa380c15e829e9c431aac3548e21049e4844440833b242a1d42908c24f070248442fb8e6e9c430cf400b824f144916a634b8e210b5248b2710c01d21d2388421d843d23cd3886874833d11721d1c51245a98b5222e49098da7242a180a2d4c43b087a22ac71091e70b5202643798e7f06ee1d422d4c5a90e7148b66078c61116a10ec21e90eea4570cec04a522981ae3cea913c1190c2e17ec6dc88b1087a2dca912c119072a0dfa039c82300e5488e308913ca443015c138521f84860e0290ec24306fd13563ae84d5166540de34d9036a4370c341384e7f8036137473f5219822a0dfa90bc7a1202548562708046a427047c8e4521192460e0451291c923a23bac02151fb8c16181c53b4923887a248a6d0c4e31b4210c42198738a3ef47dc8fd520fa1ee1d32592c6e91649483608f8429070147ce2718429084e47ca905c3932369482620f83cea40f2e8c902c11d23a1480e87e80b0a4030b9c43951ff961e2bac3b7860f0d6e1ad457c91fd90e61e7464a51fb8376166c17a91f9802e006c4fd51f78b3606ec17a8018a3eb10a46048331071a109c887837ca3e700648f351f19052209c88751ef925223ba8f6c6ab023e1d1c30151eb8a7e456a8f4c331071e36a28f3c4e109c6005c0234e21849a1bd400c882f1c4147960c581d0a3c70cc41c791b48e73460487687390c0547863d08846a3bf093c73d8602a3bb064408251db87ae0db28ecc82b1171475e198838f2215475603e84bb0bcd474e03c81890b761b228e8c6f50de6010a8e7ccdd020a01dc1134d59871635628e6c2c10639472e30e915d0bd547264178831221d471e71e8142a38b088c83d87249cff39fc301514f8d26453a8e1c819061e21c28e0c2e5063946fe3cb879303ee0a728dec39517c546ee3ad8fb4a373362c4598821221d46de07d8366a36b091c1be51b38c420cc47b181191d5a364c6248c08a363194431b51af90d2217416651ad87fe0ff403e51ab8c8a19040ae853700f946a61fc8dfa93b319dc4ec51a7871e0cc483d41af8da206bc3635033992640cc44a88930cfe3b928d2c1c5087a04540de43b787760edc195832d07c20f7c59e51a3842a1c8a8d0c6791b29467e1098364a33b225c44990338fbe3b92048d02f012240cc3dfc7ff0f7d40ce20d8ffb206623dc8384091a05e3fec4538bf30d1223dc596809120e1466e32b88eca333015428a5197852e00628cac8311165464e126823f0ed9219e43386caa3230fbc1f6807ca31f1d5462c518d9136462e1fd83f900f9410e4639042a313107c1bc50bd902e206400b4013802642f25a8c01316a1416e009905aa0f7004c83d509180264242821c01320854226009908892b3004c4ac40118026004276fc0131dbd1dce00987729dcb004c772498d802626322d4c0130b512f660098bd89df7004c77d4dfd802637f2640c01319013c4e0098f129303004c4c04c7f802631fa620c01318812276009889c9b47004c6d14ed780263b5a636c01318d939ee0098e7a9ce7004c7394e6d802639b2735c0131cd539360098e4c9c57004c71540198026006200bc013002d006e009801a9cff004c73f4d9f8026367a3f4c0130fd136860098da09b3b004c6ce4b5380262d4a6cac0131b2935860098d60941b004c5064c938026324a63ec01318f9300e0098c0297a7004c5e94c6f802631ba504c01314112efe0098bbe98e3004c6384671802619c25bdc01316f52dfe0098b7e80ab004c02a40578026015a5b9c01316e501f6009807c8fab) (q (ReplayFast.packedGroup 6 0x2f2a1e4c4c30f1e1c4494f87730c86105c7348e9b03764b5c1e484ad25b50f2674d81bb0ee6130c3c78711253e39a43218417259e0f2274dce6909861e3c388929f0ee6190c20b8d4916ba190489c809913f64b3c3aa875f21e22ecc0114e698f1e1c443b984c31cd222bc3ca83c5179539a63b984c30c8635245ae8fe8972342341b5478f9d362e448a187730f1e39a496b84c30c86105c7a984ab25b53d4e8a184171fd60f261e4859b0036455a74dc6a10f1d39a621887728f1f2e448a187730986190c2478d4916ba46ac3228641012e266c04c8293077a3fac44d850d21fe1e3c4fd8e690f2a1b4c37890f11706008c74d90249cd307844fd478f8c86130c3b98b5d1a92025c04c91430c8a0ef444d90ff008e14348d58293008a190424790f321e21b54734878f11623a6e74d870b0f6207ec8d780229cd3352404b91430132011402390f321e21b542478795102a34840114b918ee6130c20b840f0c820f244578c4b23ed0f263cb83c90c911dce5c88f530966190c8a184c30e224a7c38d84bb0ee639a420b90d122af005c96d50d19ea6450c2618b910e22190c38d84b309761a843b9d29f082e19143208e25028e059c29e8995030a226c4fe90d1087e1dcc6188f84a1a338947f4c043008e2eb27a9c4c317221c4494f86431ea639a40dd801700361a1420b86a125b13d4e2618b910e224a7c3218d4917e2143427f91391c4a3a0602185fa9c4b389400b4bf1a59e4b7425e4b919722190c2618bf1228638e47f4801f002e3d4c2cd929525223a027f4c6850c86130c5f891431fd2105c86884ab25b143467f5864902ce01e403b90d122b53fa632184c317e2450c3488e389d033fa48ab84be9c7319043228feb252a4a425c8c64309862fc417a8e8116563fa404b850d09fe17ac0648b9097e3103c71c8e8117e21904734859b21b2455e03d915697e3103c5f852dd80f6456a740c2f51d02455a96dcbf913f54b6645389faa5af005c2c990d4a5ab2d745b586408ee70cc41c6877306c94b4e5cc8ac1064a0f743bb9012a42f2b2490b8b2289871a3426152d1907243b27a5cf4b15694b3e2b0848309794b365638b23153a210c55952cb914a2b2490bcb1d1642485c55a52c9866232741be406180c226fa963cb1d0f422c82940cad520d72e6456944c389861c4432188830c8a19040698b6a8987130c321923d02ca2dac32083bd1136450c20b848f20d64a028ffc803115141ae21b8b37003641aa5b5cd8109060262261c4c32286105c5b5889b247a224c94a8185088e3f4c0b391130a1a007c0698feb097e19046cc8685115a10fc17a82f105ce220c5dc86d3114e47fa962c33106d14b0e88c8aa0a583183c95c513ba2762ab292ec38d14392dae92e84c3082e123c9408b6aa57f006c00b8e60a57b4a5491e52b98bfa17e4887811d09ba011a870c6b521c14ade1eb92aca5631e9c1d4529b9636200c58a525d8d424972949cac3157e3304562525d89862dae91e81b3252a19042b084832525130e261840f253649745b58e390c864ac434f801aa56708a41664d07961e2c7436b8d06a563103c260850d0c920594730529b96d6190c94d52af802e008a94dd29b081e105c24792b6a54326c44cd8cc100454a6e2078e39091e2cdc00d801720d743fc4d8906b13352dae261840f082e10dc3248641077a226c24792808987103c71c929b091e2dac95792b1087e4acc26186410d0a166c95c92a0a5770cc462d52b991924aa42218898a563103c71c8b3709864ac432352af881e38e420b848f255e4ade9408640a567103c32452af881e2cdc5f8c6490987006c00b8bf109854aa6464887296d7026c2078649255e4aa42868b6b25654ad60c29112a56717fc889818511354ac64568892a55f103c32092af0d221a1424792a1882e4a8294ac0cb25294abe17382f52536123c4398417115a4a02956ce3b11154aae572860715e54aa626084c5003e2fc294dc50b0ace1312933c07900f610425b5c4ff09021302321c643228600645b5929b2556499a94dc6ef0e364aa2933cb6b247a0ef444d86431b0219043429143003210dc20b848f24cd2dae321914300322dac38d8c0900320bb4377929aa54738ec9518b0c96d72dac955c6f9253d2dae04d8b6b0042007491e8167252a01e4949d291097d2dae321802116d64a4c377871b254a4aa400c81630376191c6c08537053612f43ca87550ebe20ea954c33f05e24a9e14a81f8a54b10dc21c8018a5272dac321848f081e4a4c32052a396361e7c58f52938376006421b929311360ef432452a1914e4a765878b1d19822c82949c417212a4a0272ccb9916112dae010801d16d61c44261840f00f239643204b6b8c864a4c27f850d16d61c6c94e8d81253e00640dd929f003206dc2fd529f85ea0bb43ca529d8c8206ec00c8c0905da4a6e19d81f896d70084261840f00f22daa94cc8cd10e54a4e01084bd00f215845b5cb6b1c7306ec0d9864696d7007471c464396d6190c949850d013a00747a992950bd54a5e19d928b0202085c03e52958306059a949cfb3013a2dac010801d097e01e40b38f52a52314342f54c31864a30c2935c33b1105190e01086430a5e16442c9926b09794a3e57986dd15e1190e5b5869f0c854a365df889aa51746b4944c38d06c9190e04e8021003a190c0b38079097a) (ReplayFast.packedGroup 6 0x4cec463876c853b2fac551412f825e0a7495e8e390e7e1d7c985535d9006295466d88a3007e4d6616e93518b06069c7d0534786f204c41c0532191464c8456a533d9cf2443c1bf532190062b4a39fc29d025e1a9c95e873ea61b165c27252bda57a3e8a39fc73f26174b3c8574d25a35a349239fc73f09ff142c27f850d0d1a1b242fd81cd222619128a2c06126a543865628beb156139b65618beb155d2fc606780428d6f4514558431b9586336c560429d825e02746c08fae825f38e43888bf109761a9c09787610e360f149868f91063623348a186b70f2a4c3c7368645053a1df415e83170d7a119a14ec29d26160c4487085ea8d6f1fcc40c90bd22b247e47b68f8500b2229218dcf9126421e549878e6d0c8a0c6c2f5933d21dd0c6e35b86b5063539b69a38e6d051a4bda9a1c15b0c894c8640c90eea61b38e4388922b11050c6e18d879482af1a4c32281570352214c42a86cc97e338e4097875f0e224b3c5f887930f32205c7d79196a4431a34322519381fa472a7c8c53d1f213c661468f0d86120b32097c6a71c721c6c38883c526b23c3475a812f09761db4711933124424d2419d9193232e07e2786c6a71c721c443ab8d7b26a1178e70b92cf17e24d0c3cc833b1b4e4c340dc8646881b14f478c43079e1a2b5a097c6a7119e4d6471c8711078a0c1c3ab8e17081a12ec6bd88830b7648ac19d833d18f204bc30e83a0881b385c25e8bf12686159c6d3869303561b32183c6a7119e4d642068e390e361c441e2876d1d6a12ec71193310b7604bc2f1861d26421ae48778fd70c7e065403e828d060e0b32990c8cf0c8a1b340c09320825f17ac3689147026e03cc097837f232601129adc331071e0d929acc6a71c721c6c28684ff0a161d8c25b935922864d149845359919e1a3436353578586104a9aac4e524b54d4e6f68f70a4b71a34307925a9d6b4b3c25e8bf10f261e647eb8079003a3ad404e883aa677143427f92b58d1a496a39fc8cf0e7d496e32292b50bf51cfe346925a881b1a9c71c8711078a103499d875726a246b4198838d0ac20de439f8792a6a34d14441533b881a1a9c71c871b0e220f149a7876d26a244d4711933124424cec19d934aa4430e4c00b82431fce0c340889220a663388c34993310c894d468d68b890ac24c0a9a7c50d09fe4c8a9a2cf2f06760cf44ca8beb1355388e29e8e22a67744e48cb82bd268944e63ca90f7227220ea206ce39081a35ec206833124ce1a9c71c871b0e224d3c25e876d17124c0c0c780f90a7a104415e933b19954d3e20683310a1a13fc98446a58c8a19243528d80a69b0ecc0cf8150a68321241588844a0cf0ee41da82d905091a9e9a686a70c8a0f1471c90670362373404e9341097213945d650678d4e0274833534da6821a4432292951f454d2e19e9349872631e2704c1851c114d1e03b815b268b025c14e5343a59e2fc47eb8018a6831a843209287259d4cfe8f7820a9cdf176c0be85d6946b43b47378a34a5eb03240214fd39fa61adc4494eb582ce465c2cd86469c734bd471c869325fa1914286850b1d6938e63468e38a67b3f5c29b930f0f2a0a349854fd78f260bbc3cc4e39a5ea190471c840e8067005c0194d21961e3f5c6904033a1fe43c400c803323f14cee1468097267308f40fc5335802e4cd299bd30f012d4cd687f90f10032266c01187b113714cce10881f8a663026c41d8156a65f026c41d532da5e21d9a995c28d0f294ca60b08094a4570cf491553178d424c5a993d2a31116495a98bc8b9262e1902992c21d06c94c8e34685f8a643233c36681a903a14c7e5c18ad6a63b39a4445531b8d0a4a7498cd2e711454c5e2ca8d80a62b071c7b5531387ba0ee2988c5ff01923982987c6f9232e1e52983c6f905221e620abc15702c24c1c03e530d836205841c081ef01294c2e03e829d01ee025a984c5ff1106047437c8042a60719049818648a60f3c1404a530586f60de40218249221d3f4e91e8fd3260706d494a5301903e0c4494c52ff988a0bda979c60f17f54946863864125e6494297ecfeb097e15b432052fb840e2aca97cc31110e54bde00b8166a5eb198c63b52f3813a3602978c50d09fe4b92977c20724c14bb65688ca715a94b9e97387f90fee2c42973cb1310062c62226c33325cd0f161e2844d090a35ba971c2930f310f161e2866325c534865878b211a422c8a975c7610eca12fa974c88306820cfc73052e7867e08a2972c6a10bf12e461998b90a5c70f142268c7725c31c446b752dfa53e0a4c3ca87990a7a20ea96ec1b7221d3b5e33883f91dad4b6614982cca553220c725833701290f1e00f853f078d1136346844ca52319a403e528b8d3e0062942c335066e398292ecabb15f22fac553515795e6455c57c5201995e47de5588c97155d46be604875089870dac1b2839102091136226848309860f128abcb9915e12e261c792c4889b0f1433183c518f62e24942444b88961134367514386624a2a89cc1f9012d43461c892c49fd3325c4d84f538662497274dc1b70366025419e80d49cd30f7455148af85ea48023c7c5fb2226192a3b9c6d30ea2360a321c3172551130e00f83c7878e192a1e4d2a311110f1e0c381b302cd0f1620b864309861dcc3c78711253e0f242599143078a0f1c96b92da878b0f1c4578795078a220a1e3c645078e))) (q (q (ReplayFast.packedGroup 6 0x199494852ff8c2e30fa616c75f18594bee049860292df006c887896ea13f14f484f4c678842319a978c6630bcd3fce1f18ff2a5df2a741c58a84898b1a342624c2d9ade1bb43778c2d25ab43a496a52eb91ee24f418152e58cc632aa0f2c1fd064e08cc0f252e18a72006a96ac78f0c054a2e3c780470c0544e65fb83d305da0a7a835d35d1731219e30b81cf10cd1316262875f215e024c5ae906b0c0510561638414898b44e4262444b8b66112a89cc75f227217e45fd80930c96059483551398cca464420f9138898b131456c4c2d812630b402344c58ebe1994334807d0c9a49b40498ad52516105c262528ba51622341eb8d12a517192c0b2828f0516011c26e823ca4db180c86cc11d20d71e3c6b74f07858e0f423c7c6ed0dde010a262d06b15b508f600d81630c9504be11e856d1e0e04bc3468669081e13142868f3d0f1e08f42b68f07025e43646b751398cd21b0c36086e700f904be970812f09061a3411e84810c96061c8898602a25736e436092e49dbf1b1423343bfa5c60a4c31e853d1dbe3ae41df83d09d03011c74050d7862e46441665075857a1e627c8d19107a13c36571860715e13c1e331823c9dbf0cfc14783d49ca7166c41c4dc98d1e1a4c00d4d07a256393c7748a9899970f34171846298cf0c442334b6d9e0e0de25b5cad11ca62b62433c8670d912cde55382071521265e1f6828b1e1908f611e8483215d21a612182f68f2316342cd88728d4b3ebc7c88fd70035142e99d934f249d130619f8dc8878b130431f844d1f221a141df83d505260a6403e818f0a160f1496b450b934a008c68089fa877f0d041df80971995130e342871b0c7e435c1e7423d8d1a08f2260c64907861e62226c33f0f210f160dc80d4847b08f45b5812f078a123c5ae86410c8a46ac97785610a7a058c14984c1089a4bac26183cd067e025c99a44c38526058c5ae8b6d058e130c89c86f90065130e0b190752669113626084c3047a04bc8d582930c8a058c320853d16d60f1424787690a160f34617844d10ae0b32285cb5d16da0b1c28586f91c9a39c400c450b9356266c4d28c67132d1306097823d23560a4c5ae83c509820f3419f8e64898308f40978b6d179508f659b92d5264e04bc1e2850b1dc619247d7926d0d4a1d94260889b1dbe0f0c4298869251608f417b46a58a161a145b586a5264e130c2478d071b06228c9af913b0e16081c54b8803153149b6097850b1dc63ebc96a833f078a49b41e68295251549b659b926d25d601ec99386a5098604bc2858ee30c9205747d7868516d64b541e2848f0786105418c92f10d3e006411e92fea5e32c3c58e8e55164549b635293270986142c5b58d8324ea1a14247926c8a1704bc96a833f264e0f1497e86410c8a4c5c286850b081e058c0ae828f079a0fb436492f103a149b66c1935f24da31dc38552f1910617ac0f99346966f2dac99386a5025e4b541e2848f26364bea352d2d5264e04bc1e286a502c64cb497887651fd62cdc00c8823052a08f418782f6a5e34c9c5b592f10ed54be641188c325f14cb69938b6b26594bee19f848f25f64c5a993d2e1025d4c5e32086450ac2057403e52d596d604bc96a86851dc643544d289b10d4234c44fd52ef825e46ac1fc889a96d72dac09792a18de235ba86bc341004627ec4ea88a296d72dac09790d70eb24bf47f58faf09861d6c86a92a1097e01ec11692eea543123c92950d796d604bc91e816525421bd486b52fb851e0f341eb83f9264d4a8624792a0a5df1a7c93bc33f0dea4a9c125801896d704bc1e287110ea648f40b2931711060cfc5b552539356266c4cb92ef1361373e5eb86c698ef4bec54e43a9961a2a7455983a916352dae04b8099012a4b42475cde1192e1e840bf88470f021e0c15786e311d51e4614d83d4898704bc1e2833309861e442b685e522fe42346e78b908f23130c307879092f72b443d38ad48f23130c2f5812f19fa0f145b58c770f221d649294791878a04bc2618cfd18ee17ac5b580f9091e49dc7f5876f25fa3ebc348868f26c226b44cd89fd004627ec3c88cc1136225ec3c9536186661bd41098241254d49de2f58b6b01f20404199848f096a423403e83cd05260a3c9504c778bd62dac63b92539fd642ba63bc5eb18ee03e408083330a1612d493b908d00fa0f34149828f13624b544d289fb0d0a34c263bcb6b01f204041998767096a423403e83cd05260a3c019869125a92dae07c8101066612ec846807d079a0a4c14789b125aa1a1434889fb24a6228c01188030ea62692261c12f078a2dac2b68c7718f642345fb816509854d7e93c88a2a6ab025c04c809526694a9e9538018a69f1fcc45191f896d704bc1e28b6b215d49de3489276a6772054927530ba12a026438dc7931fae20ea261c71b066612dc8468bf702ba130a5b5c3330ac2103c846871b079a2fdc5c88165106a0a4c1478b6a8067025c04c80950065496e12783789fa74bd48544f2f8ff21cd268ccfd71f22346275ac5f91c73131c52a412f825e4d3c3318c7a8d4f22342f1ce69156d0d764448ad50f422b5a097c35d025e226c99d930b1fa619046c0859124b50d763538e39025e226c99d8711078a178c1ae88828e7f3cbc44146a79c721a9c097889b26761c4439f87611d6a226c7c893549ad709f46b552bd860e228a39fc8931136) (ReplayFast.packedGroup 6 0x20cc18d876311d64b9c452841711461a1422b826d0f3a0a8222bc88118c6047413542a1914a106c20c88a30d0a188c1508a2f14ce2c7c6a38fa08543404c4458ab1155e0e9c514426d91060cf419d876310761c9422b821f04ce09b463c82a106fe0bdc08f8b4712de480429c864d215d23ae97386231396282c5218ac715722b1456187a11146211496585a30b42069c47582d91f410c6e3b690e1259a39b418d8beb155a18543468fa38bf2131c68a4f078c2a1a342fc888309a64d1218dce6d21c21e8497389cb14862b045458aa10dba211445192cb034e378464b88070aa63f8a060c55d06361bac0608bcf16461d843e3883b153e2ad456483dd064a1bac392838716c90306060831b1d571bac5e74dbd812a280404b838d267927d6471897d13e935ae6b583b28183157418d87c70dd6427c3af8761107603020d2c1a51b7928b61ee8325076503063118a2d145e299c58a8ac7153a2ba455980c1070e378c542860d009622944538bf3101e3e840cd9244945b188c5168a5b152e2b8c5568ac107ba0c941c38de314fe18348238caf20263aac2ad9144945b1bac3118a2d0d1a378c7d18f070fe61e4c29f809321d2180c08f930f00853e8e5448a6f07ba0c941c48351208e035c7d18a909e0f229402c8f0715493f4e1c3838b14e13c1e20c841b00b228fc5038a710c1a012c78388a2945b1bac5168aa115160e1c55c88a3114a069c5218a0b0c46378c539860d00963b5c783cfa1180a132c27c4ed7846a3f52516c7f3145936f60ce812a93eb13dc27c85510b4d0c6e18d89f50ec21c4c1c68ada93eb0c6c3b089f51b7a1c4e1988bcf0dda1bbc3898fd3246536f61c68ad293eb27d41988bcf0dda1bbc4d8811d21520e3456a4bc195822b0c4fac80314aa228c263868510a74b545e7483b8e2e04ba18dc55d0ec21d7c311831b14d627cc58b8ac916462c7454f8ab5064a0f741c38351173632bc8098edb0b9a37b43c6c55b1ee10c6e311831b14ce2c548358b1a8637188c18d8a3f155e41ac556431b8c460c6c65790130ab61e3441d8a3b20d62a6241dc3dd064a016476d8387173222944538bf3177637b452f8a2720a90c6e4e58a4315722b045458ac30636200c9698a551146131c2c184c90d0a069c2fc8eb70c0a0ca43018b9b0216046405e90cb14e51e3654b8b1100b24b4a387ccaf156918fe8c883c48abb0c843878d6e898b0fb415f83cc87974b9c45243c5867248221dfd17f0c890c8609783c506421bac39283cb098a157472e83bf0ce23e741fd807d0a6e435498543bf8dd60b1c96f83bf1f391576375876110a6142e50a8794898b3b5c4494321878a0c846b786ed0dde27ec333868d16b90c86190850b078a199c973855d0dde1bb4262868518c5130e219843100310c861e2812f0e4a142c9738321042a087c13786711126226c1fd807d098618fc20b83bd1782191231fcc790abb2f5c5ae44c3a4e214cc35d855c86430f1409787250796142c97388330eda285431f821903ce19c4449889b11960fec190807d0b6a15cc2978b8f098518fe39283cb044a0b1c31dc6671135142e82183c4898b26c469889a489870cfc1ea82f702c60062206c3410f190f2e67e82230ce10f1609784c507961bac28584c31cba27ec899840d078a4a7c0dd91f88a171bac19f90950536142c29b853d0f2a086403e883b02ba4a7c22644c387961bac26289f5081a1c6c31d853f078a4a7c0dd90f125ae00646de8022878b103438d853f0c7e18ec29b844d078a130a4fac12f098a0f2c82e86eb1cba44cc9858f070a6e14f414d82190f2a46ac03e883b253e27d2899c34102ca30b45ae864b25be4a7c29b853d00fa4c9c00b4f07825e397404c809710761e5414993169cbb14fc24687930b321c6a285d095053607e429e879505e620ea1e5c4c507962c8c28586ed0dde27ec58b8b1d0dba4b1c5908c971cba193428e90d48a170e8c2858ab5025e1c941108a9f163a2c5c59087f50dba4b1c4f98a6b192e378472e87811f961cbc0bf854d2265142e58e8b1716421fd436e92c713e629ac64b8de11ff239743c0817f0a9a23cc49d82d70be10f2e26283cb1ade142c1998f06879713141e5850b11023c1e9738c63171e30b2631c6ef0dda4a2a1e5c4c525ce142c5c783ca882b378c53a43cb882a1d8c262812f11061c9410f826d04ce0f2c948864487970d0419f883302ba058c1e5807d05ee3c1c2998c63003549c6322864102ba14cc03e4f07813225ba696cb1b1a2a2c7a5a3d0ff13fa14e46314a298f42325c3c1845b8c9a2d1a20ac4c508b610544408a290a1630b60b28b5d1d724a42514c6ef0dda22043c780450701105626284150a171a1498c4415898a116c097841502c61c9450a8a29067e0f5222dd2e7171d105669684c51e0e089419f8a15079a0f540c2841500fa08940f38a150eda20cc616801905ee116c22c92910a153c1e50a92e7058e2e3c6894d2d825e1c9222ec6c708ba1b22616c5ab0a5e135c9384bf789a61232285c6cd0a221b2a262c12f0ec213142858d2d0dd6427c69e91f902c610cc22687251453285478382248a1730b426286eb0ec204bc51487250446086c35186850dd634f484f801b002e4b6c20b850b02ba0fd45fb51b7873646da514c6eb1452372c3ca5327836e064406a4d3d903234f298bd1ab2523)) (q (ReplayFast.packedGroup 6 0x206418884212242119a197c0c1065e318c3b54fc3a11a0ccc72ec3cf079a057472e4f3f817e049a78fcf1f114a0b4c16e825c9e0f1f2c09785729d9711e44524c638b7218545fd811f24763b2c3e6885d18c53b9e1c6833109ae134c8fa8e2f26093b2e2fc85fd09ae134c08e930f1d013ad6444864d23553aae2ad87069cbb0a4c03e4e558f3a1c222b9c7cb0a6e19942b94d238f76418c4dc4d03807e00f439944798daa28f445081a709161cb401e8478978328fc1c39006948314dc2b9467187ca290223cc5831f410cbe060876b065e19c423c4b478c364bc24b3c48f1a0604ba23ccb111b0611e46388ad490130aec69144799636297c51388a3101e2b5434684788ce30cbc58880c1161219c46c1876b12ce202458d4a29a50e4bc2404ca3d0d0a289c52f8ad508f323342dc8bc10c2a1e7469386c687cf127c3dd8706865f19c4060876b065e2a5c583847907ce397458a43e793c6288c52d834321ce39546538cd3040a155c0bf88e11292228c45388091d3a0f9a23ccb0708f22c544b3c667118e467223cc685194e193456986150b72233436344778afe414a197c67101821dac4018a29065e228c23b8c71151911de51d89c3153a0e968738e55194e334c52a8a3d17320acc2ab817f172d0cbe6c184e71006122c4518baf14aa0cbc6388a471732200c1d2432f973229545d78803091608cc11a88a306860cbc75583a5834e160c11a803d011a23ec4aa8967083a11e423b887e865f1a14311832f168e299a197c1a70b0600f44ad88fb126e259c23c887f074a0cbc03482831d9511e62c1847909993aae5338331071a02ca23bc32d075e3adc23b8b70874b0e946698ad8865f251c49b832e9453030454a8623145132b630d866324a2179a62ec8cd1877073c62e4a29943e295c4018d83114629544039351173126ee00584cc8ce303046c1883f137622145148a5f144e279c5848aaf15323efc10383870f3a04bc3858c3b0ab22bcc24b8ad5119232b41528edb0ce22b0c734c3f1113132b61c387c31332267c47980e71f3232b41a94a29937628a472ecc7115a530ee33685ef1136035c61d4d6b835232de0c081d098ff16e463cc6150d8d28a64dd8c7114512e564518b6b94aa160c66d8f37199e2e640d382dd172e02347818955083928a640189bb01821dac4518685145219b46d1864510ba04bc2f385ef0c3e3e9a514ccdb1732200c4518a551d06360c3118ad1175e28a4551432f865e002c293877f0f0e1eac16b4a2985ba069c2c1803d1e6e28a451d8a9111ee02346678cb51262039c134823894533cdc16e8583200e01647df820716d526ee06089bb145e299c58a8b0d16362a7494d8ab31146122c11a8b9514a926ee51480c113761daa637c66320492e565cc8583034e01644a949bb9b062e5452f8a2716122c445578a99070e3efc103879d13762f063118c6f0fe62f02637c8cd0b721854346877d18c74a443634bc191461cb49a888a4972b360c5ca8a97155a49fc5834b958c2a1a3475a4a2994522b625b5c95b0e161ea449b894708de0b5c2938b7094532b5451480c10ed62b4c4018a551146131c3429258968f329c22d8b74945303045148e6915a22a345db8aa29453030456a8ad314520c8c19c8b9b25da2dac2e58aba94532b545698cdb045e4a0420b854892df042c09548eb823a134c023473fa3f629e43068adc8e3347d41bd467387162a0231dc07b2389157655c86071575115e8d3926726b509b6560880315850306060845704da2b6a190c0f90bdd09b641d80c104da1f3c37587250642157410a821f22b619c47ce853700fa061433892208abb20ec060826d0f9e1bac39283210f9e1bac31d82c70aba49ac112455d858e1f3c375821b1dca14dc8ad426d818215741368331071a10041b28719044619c444d426d84da4c842ae92e715a61a14475455d8182115c2ae826d07962b5456986dd0ec62b2c99092e70c46069c396872f007e132c16e8fa1207a298a2aec26d0642030422b829d853a2ada22bc8cb18dd0c86060832117b219cc0ae826d0f9e4b9c65b88a284db03043ec86671729030641d80c104da2c8c59084570aba0884198838f26b61c4c1eb8de1163915762ae80c104da485c55a8b230dd62b2441d90130f3a397439f445784da15740608b170eda115c7558a9f16462b245908a3313e629ac55a8325070e0f741a8900924ba039c06f888b195e1edc2e68f3f1eb9115e5918b21162e2c7496392170fea0cc456d838d1bc2325c1eb864d06ce1b743bf851d26050c6e32d8659196909b61368331018220ec18d838f08ae1c4e11086eb18fe1c9222bc3cb2632105c3428457179d0c6e18d826d01821c4c3b641118222010a389ceab25ce0f2c98c86850e2623ac58a4713a6321a1420d841925ce139c389896f0f4223ac588496f9ff640f44458889108a351c1f0855320d225d44bb88f7135e2d2a475cbcf1f864b52389cad7071a1c4a18dc26d0aba03044758bc084db1574060826d0dd60c6c3b18f0686371574060826d0eda23ac41d86eb11060c8c18d841712de14fc72e848d1df628a432081870c9528a62fb86851b923f9c95e496f86764d2c7e248eb8dd620ec5638ac515821fe4451868511060cec19e89951a9234a472e431b914a3d3477383dd20261e746b542a1906a17ba136c55d0182) (ReplayFast.packedGroup 6 0x26a458441578182040c6c1832f0eca188c1df815708f227bc5178a67162a2c6c5748af7158e435c66d8a5517322e1c24e8ccf0c0e1eac4d544799b06094c41f8f1910be0d0c78c8d8304a6239c8738cd3194e0acc23c48e79e32360c5728b87192a07ec15a8cbe82af040c0608d83065e1d94129883f02ae27bc5178a67162a2c6c5748af721ae336c52a8b99170e127466786070f56388a0abcf1902ae217e42e8b6b15ca2abc64a8c5511cd055e78c83430746055c32d885f16d71e9c7a48c9514960e94571485f87ce1a149488b5d14be279c5728b87192a0ad447789290416074c93889b0877f360c41f82a5077e217c4f78a2f14ce2c5458d8ae915ee2b1c5c38607093a333c66d8a55173226ae16e81d50b062e5c4d58f8a90bf0a946c18253107e188c8a6885f10ba239c3848f492026222c1a58ac31576282c5218b6b158145361528623043a32fe1a18d8304a632fc23c8f1995e22bcc52789d7074911e623c8f49192a292c57183a515c911e632d83e70f4e221c52f89e716222b945618cb511de11e451e8b87126a24a4816820b06560eca65fcca719664bb45728af325560e6424e8cbe9c470b740ea8b9712b626ae79c8e6e877f188c1df8a2f14ce2c5458d89a999b629549ac8b98877f0a946c182530c460efc42e885f11ce222c3848f490e0e05fc1a2855710fe172c5278f7091cf1e9c3dd888714be279c5728af32556127432d8bf51696239c4bb804d212d217e5568aaf147e11e45cc485d994e22345728af325562abc5c3849d069a177a1dfc3a300ee1a1419983f3043a055c3268b5d24c50a8604c854282af0d0c6538889111a297c4f38ae515e64aac3dd849d0bbe05ec8c34103820636543e6885f10ba1a1494886cd03021912081c2a10206055c34280c11e3204bc2b9929100fa45349a1899a8543055c09781030ee21a14197876504a620fc15089a913de28bc58a8ae915ee2b1c36a8b8721ae0ad41df83430b0f0c941008a5910fe3b542ad89990f850efe86b8af715d22c5436a8b87056a299c4f78771107e188c2b9858700fa156c0b68ec6854345fc1df86410a6e0a824d4c10302ae0cbc3b28e231e3204bc3428573252201f49a1816d0d0a46ac8a68685140a26ac4d68a01093a0f744338bf5135146ae3118aa11396282c5218ac1132a31546918a3d217a32d423c819717e623da711c1571c460cba8a6d14d217b1be484f8cf199e20062828ce6f11e530760fd8c1c9e33008437b91ea9c4704bc3428573252201f49a18685025e15cc03e92911a9242bc7118645229e06140c0828d140243bc678c819261d0a364668bc882af040c34280c1065e0a345868abf14ae277c1528771107e055c5778cf1155632bc80986710cb23caa678c157062a01dc10e8cf11c4a2b42678c64d19662b441cc88cd179237ac1b6905d02090a3608186850182055c14642918dee14fc2468cf11c55055e03d8663178635240ab929522bd0a361468103065e01dc34287650c8a190488992fa8423084414882cc9c4b087418a807700f60e6446691ad248a37ac78c836d1c4a0412146c2a502061dc4197876504a620fc326828d20a229664f78a2f162a2ba457b8ab30daa181c24e8b870bae08042e085bf11b23b5452c899d11ca177c3e180e52411414632683150d0a1a9c44688cd07ae414437b853f078e427c7eb8467038e006a828c64d0d4e0c5485e81c70d8a417494c9051102e206400c50bd862a193435388cd111a0f5c1c9846aa0bb071c36290bd253137ae1cf8deaa0a341444ca49258dee14fc50c428d8c460cbc129876502060a941a18587043a0c54659905d059a1bdc146909f238a006a2c3c9ef145e299c58a8ae915ee2b1c36a8607093a2e1c2eb887d124a07540eb848b1142161c40783bb03423e8282ec21d062a1a143118cb3059a0a4414691ab20ba192c29e8017238b065c92291c515a5491646681c7179147165668acb0daa340c51e91c5093a202c7d0847917e547163038acaa0bb0cdc82e51ab812a0264020804504e20e6487741038d0a0304197876502061e743e691331d6a435c5864eb58f3a3ad286bcb1515d2363c57b41038182040c1978685025e435a84ac5372129435e5868573262e08f414990d70c9a2d743228e231336058c92250d7911a2b441eb90d7081a08444cd410381820cbc8e28685047a198c5e18e2316ba46ac0ae8163248a28043318bdd062a0a4c0978573119a0fb486b826f08d6073c081915ea4b32294900c41707a908f637b853f213e34f411e51fb83220db28e2c685065e1d948e2931715e22b8c3038b15093a0a4c18a8b4123f62d744d286f9067e08fc99951fb85262d0432685d710f247ea8e2c12f0d0a0cbc3b293170daa15cc3428293062a2d048e2920116ba280437c8211067e3c140fc87f324a308bc24552458df234f400c520185262d043269200a38b46448e28b4ea403480456c5209809a155427d5201959a47ee65991c5859a10340fd8211170e26b22b9c5b70ae52f761f9831517b9451636085f897bb0a4c10e82cc8d4705941a08c2d17ba0f543518299002d393637c833f1c9944ce8bf91aa97ef1bdc29f8bf6a1ab107c72ec3391cb93db600b8f6ca0d715dc39650699dca226a831cc271d3a229a82ec0cb06d5415674e8fd58cb63ff27e2d1ad08c90cbe346832e98c7)))) (q (q (ReplayFast.packedGroup 6 0x1ec44f18a2314b62224445864d07ae30b49738999155a42bc809853721aa2b02616c17f108e211445282af203a154c6ba4999962a2c4c3d88d470c2a1a145118a5b0c4620044cc43a582060e9464c8103074a2c7c0608767185a30624c3c06b0cc3261c3304c2d898e370a473c4b5168d13fe30d866313f634945a388e709fd0e965b5810301821d9c3b483a50daa259c98c88a7082e0e4c450c68d0c2a2fdc2fc8e2f0b0e011a351ce4d0d4600ca1d2c68502062e0c51589eb14c62dac06087670c460e9458c8a3d1d9620344508cad15623e840d08c31158a35bc19c841f185a38d2656cb83101a1a145158a630c4618544cccfa1032e2662650c6f903f132666808b1e96d72dac5694c718a0a17e25b5c0c115a2040c98f8ad894db06240c5836693f736fc94248e7843a084c948927116ba00ca433c6650b6a1b1a387caf517062bda2bdcd61112508f605e80ea82071a3464c8c710205084630f90c68207040c64c80c1119a31bc2bd41038422040c11e8b2319321c3c4338ac9156a0c941ee8af9208e2a1a387c10301822c3c64c82110e1e2c5c36a8af9161e1d94575849d192a49ec3ce88e71c4a46b403e81cd05191c3e4668c7f0ed50846081823d15922c8c32682110e1d16161198fef182a1614266440d9daa32845a1421182062be411e8c9901822c3c4668665252246b418b840d0eca37ac5758057093a084493d440d9932233408180c1161e2c5c36a876b0b720a440e781c70d8601544b38ee70a290a4630a86ce847b040c5918c9901822c3c58b86d505222ad411e840d1cbe2c7493a8a6d0eca2bac5878f37162e1b544f98a6b0c46222c1f28cbb1ee2329a206cb5d081a35248c889fb0f964252536cb23161e397c5369274847b19340818b231966040c11e429182062c8c64c80c1161e0ccc1f58b6b0522103472f8cad161e2c5c36a876b073234741b24291962e1b54326866f22fe259c6538b1d052236541498cc507a52dae64c83eb06860e8c0818b2301822c3c58b86d513e629ac57c8b6b081a397c58e83e70e12329c66982b30cb6413a5b5c10319320fac11ec0c10c9a2c8c11e8b6a999b125c2e5887f065a0cac5a14cc58c7a059498389fa9933040c56d4a6d8eca3254575440d96ba35244fd829b067e13041e981b302ba365485e423d8cd24a446ca8a6d052608f440b8819081a47e44fd816317bb0cfc1e94b6b9cbe2222536c293047a3c1420689fa94b306ec78049a585da0f3a4d1c311103244824cccee70bf1084694883190cd2365410889a5051a0cbc1e3905d00891ae635c81cf2331217e8c8842108cd217676c887e8ae70074082432f8732087413841038d1a0cbc081452b8726161c7179348865f199c4638da2820715cc081832f0eca030429580c10af520463de87090566222a295d35f10ba360c408852b15c62c4464c8af08a57360c31188a3114e309c3f98803082e297c51389e715ca2bcc2958c95155e42bc3ce8ad50632256c2af92989023193442e8811194e2c4242ed29b114520463268d831146229c401841710ba2b5442f92908b0f0cec53645738ae6030419787650af7198c8578feb25c90a4629f829102ba19bc324452b893a1b545c383e718aa19c41008cb511de25b476a852b10fe0ca446c84c908fd15ce3b8810301820cbc3b28253107e15cc2bd89990b0e2c345778abf15560f7419290471bc629f22c3c7710af61b5440889ef145e2ba457b90d7158e2acc5c382b50b0d20463b88811184e268c50b8a4f13ae2aec553832507ba348c65789f9114e3e2c74e893702fa05cc1aa820120cd268e36a8c270c0e12745c3802b1a4632544058d03114e1ef45b59055154120464e98a1314962ae456e8aa51a4627e433890628af7296c4f18ae3160e2bc458a8aad0c0e315433888a3114e0b844d48cb5134620442c2857b1aed26a665d8879131d26664cc8b0d1146229c3f984171c9a1a8c4cd86f70a7e28643c9879b0532372475a49998ee21d94129883f0daa26a44f78a2f14ce2ba457b90d71566181c24e8b870412080452c855b0f8626644cf8ed520a126a636a876511ce228c45389a91a061fcc5ee8cbf969e2b325eec417175e348c36a8607093a2e1c64a880b056a1e745b58aa3063246444669299185e119c2d98299224d2dae3388201196a3b5443f89ab8692176a4d4c4171596464472e457382060cbc2b988a7082e269456c45738206030419789a90ae6229c20b89a515a526a6453841715a22696473895a8ae726942b98103065e1d9447389a900fa05b461388a7082e256c56686d50c0e12745c3802b1a4632544058d030f7a3a7455b49a9854a309c453841710be2adc5668a0f148e273c691905490bf0c5442f49a582060cbc3b288e7114e2b2c20b895b86320e6446691ad08c5239e2db8f0690bf0e641fe88cd08c515ce19781570206030442f85731146229c3f984171c9a3f0c03c924f0dee1a8c4d2485f9146229c3f984171c9a3f0c03c924f0dee1a8c4cd457382061b544b388a7082e15cc7e143bf8bbe175c0738ccc82af1f345ee410381820cbc3b282530c46040c6c1815714ae287c583927915c22c2466d8a5517320b742c1895b0992069c47d8947174a33140ee823882af055c08180c11b060efa23ccaaf07ba2b0a1dfc96725c9055e08180c10c46055c52b8a1f160e) (q (ReplayFast.packedGroup 6 0x39ee19890c29cd7093c73d4e358df239aa532c8c314c9152e3778e3488ef152c23b5133871a4aea893c697248543ee04f9150a0a7152c82950a18bca428224ac6e909293c4e4658f129677120c59d505b8596416a870c39f21f53cd63e78f34846f1ff411b872ea1bb1fec5964a418f8e290286bc0b920cd435637587cf0e3e426e84d8720a18f360c43f48919122381477250bd8aca1faa84fc22126b5422610d9088a1374b3c84ccfd713ca1e6200ac38500291c3e3878aee830721dc174883c820b032c0c1810496cf0c8c43e8b6706cd42565658a7520d303946b445698ae215a443b506395561e7c557505d859245ac1b280cd020941568708b20a0a32c7c3fc8b22a0532c2c3fc8b0ea04f02749974e498dde39227e1d2e70fea2c7278cc019255d3c1e2c4855f0b753c1619a90dc9e034bd450e4ed9893a2baa3ebc0170fad3b2e89d8ab49d6b2b944018aea9d5749e45874e8195e6200c57c4da385820b1c233466d8cda368a666d0af199a397632091630c95396e10f82cc8183039c0604e358fca08643924e2584461c92711cacd15462fa453a4dc984422e226e1cad719da2b426dfc43b117135d60c2807c9ac3155c7554d5d95561b545564d2597362b4a690c5990b2a123404c4d1d8f4231b268cc09d013620da67dc8c518c133363608bfa996f16648b34ca5843e3be2638c3990e2531b636e8e5a980f327c3924bf795a22ebe4448b958f622b5a286c50d06012dae1cc821306d92996411842d116d2906375909e83531b340d4818125ed27067c283dd22b1260632285ef03664a52473c53d11cd259e411910e906b105c45b47d78032006c4cd4769887622ca352c1cd0d99198621b8e4d012d180698e8ab68aa30f745db45118dee14fc352450f87ae0fc41a883251591103e3fe848b05a2211a081c7b3196a09a41a98ed50e0a176a060c0df138900ce060840f161e2c5c0818b210ece139c0198b1d0f3e1fd466088450aa2299468a4033881e03045878b170daa040c5198a6b00661d9c287879d0faa05b42888ab512ce2d1c57c850506524262288c0330182040c3b3840f161e2c5c36a876912ce1f5a287cde30a21103e01980c1081e2604568450d92e2250a282c6d5170a2714383440f8206030431185050f3a14345118b13081e360c9738b110e0e211442390b319de22942a88c05203a414c4a38914881f103c2868c07020603043b380330a0a1f540b68aad14fe278c5118a5b0f3a2214311850f15e2186c78e8fa70d1a2f0a287c38901ca182c287887910f63572287c7090e0e0824330450d8182040c3b384e70066103c60385050cce1e7428792e71482143497386008a1b4b9c5208835138248f42868fa70bd5180630080671372211460c8a658aee26662d2846f14ca25d2287c10301821d9c019840f180e14143ce87d502da143c27389990c031fe45d78b85137240f44228c190412154430049998daa22143118a6313d628ac5418967170a26e45a3820915ea182c330c49f138a01ac3308b568a1f2ac47a689c7147e139c4cc8aa70c362d1c2878b6a93331b5438489b9108e211460c849f055a18062bb90268a0b301c20780330182040c3b3812f0a0a360c97389990c022c4c6528b1093833f6c41a4601a5ce2d1c520889b07ae18044658c6c8c0320d49738baf207a340c60c8dab14ea0e2484d88e9159a2fd424b860113820f2a41ad2e7106a2bd2520cab1194a2aba41aca6313d628ac5418b1907122e52288c667130220d2282c999025e00cc06081030ece2fdc638928d0a6e290468c85050a222204984498191962602638c0c102061d9c4cc8c07106b04bc5fb88350d1a18549988645196e31c43644cc595420e245394ca5a16633bc28e8ca4985b059404c4c07820603043b38033180e232c0e786212051301e08180c10ece139c6168d8315ae4b9c3118c0716221e7c6624c07820630b456b8c070f3e2b52662ccc1108a228c2a885790b4a1dfc4ba896d20a5326616382c304e130b66628c2d0182040c3b38621198a32644cc8033025e20d48c58ccd15a523e64538bf311f1333660c84c7256933160818ad6995b1a1495e4c99933200cc0818ad7113630b63ce8ad3180f030408187670c421da40298b6b8ff221142cf86d50ff2259c6034a298faa226a4ccc667006520d62da8a40881f00cc06081030ece1da420786150d1a28a2207c6150d1a27ec33390af081e378c3eb8883071e17e467d84890df607b466e47d78c2a1a344fd86670c8a42bc5fb85371dca41a43eb87d5106a056c1b582131d01239e50c913289ff035c8ed4033818200cc5878b170daa2c8c0818b2113d234843d889f314d6188c27f8ab50412222c44483e5068a155c8058f7089ff030408187670d1a00cc5918b0f162e2c844f486d51a421ec451989f314d61da41a188e709fe2be41f3888b11120acc32d904f199a32d2473c03315b522861a4870a8d47340458a43a58c32420c1d284ab25090e968418211246e49f2019c3a50182040c3b4876716d618543468b0716161fe445284170bf2134c1c98e2f0b0e00ca1d2cb6b020603043b38769074a2c4c58a87b113321a344508aad162a2c4c444901311461804453864d15821fcc6a484170d4522863468b1516260e6427f88890c02229c3268417215e103c45044ff91ce13fa4cccb151626) (ReplayFast.packedGroup 6 0x2b645698d1d15a90a2e46288c115ae230445e8691087645246df87f305de33941eb82f3206a0e0c19c83810216214c462828b15a9214e6f18691025e2bdc58d8b1f150a2c5430586dd0e5a131c2fc861515d232e4586885315662fd40728b4c85171a4464b8de10c9a0f5c14551ed90461da2491d1ed124545963ee88708543027427182a10a5e45929b0c6e90ea61d229afc48f0bbd4d760db81b317862eb296fc01725bd3f0e0a881d707710c6e7fd831b1f8520966e688250de210f4876535997c22c6a7f4c01b1fd14d560a883b8a6a303c46e4534f84421c9a9a5c2bb053d3a4e1238e92a6930ebc43f47a58f4a0bfc423534581ae423a8a0c6e922814cde5658cb915a14cc65bf821f00f94bf6493820aa5c33e145dc8f6c9fd3005c00c8fe8a43b0e0c90e8e82a237118c2349191235a0b2c0c58412a0132adc7448aa298df2d7c56843c78eba4b82097c3c7025e1a444608c6e9e3b0c5c4374cbd997a09d26c0c12b146d04de233813708c52f0e88d864a968f0a7c6724b3990361d643a748698876092419d83808cdb0e5c0299262861f28fc8038a3a82cf0c3c434412f8d220f1c5e1861b025e032c78e412f825e1a445e183c7201219b43318b391a92059c5a3848f1b0239e400c804721e64d526c0c1b11769059e04d882d02ce025c37c8d80a3472a743d88a9aa2eb416c8ba4661961a305c58a4167813619840b34d8180f201dc51887f10a7e4cda2c8c763234504d621d921e825f0f1c33186910c362f0c804866d0c821f9c5a38d81025e02742d785910d8e1b2428c88c50302074409a8f1c968f2d1c1e352f3843e09ca88dc591090e446a842cd19036622e2714c39f1c51417e10d905e85170a2c84252a58dd2220a1d4cd1707513e6e58d86d7161939765578ab11bc22aca4f2c2e313c9382e8878bb48d43088c77c43c78d420f1c3318641012645425bdc61d1f3525be26384ef12dd26061898e0a91cf0c5410e827a90771bbc10c8720878f2dec47386a1078e198c6e686f1167219144c081b310764bb21e3cb7b0d42373447383c725fa198c4c048e7904a1bc4350933111ce2d8439c42a18d42027c27190e9054136de5868ab31f7e2a725bdc6a125e62f0c8a880cf0362138c2708b7b008e39749528db6a6874d0c56a8b7515a14d0e58f8b1b21662c32336c8bd0cd94cf61228e92a5ef46441e64e5d9cba150c88d807922254b86122874e8543445c97092f705414cee37591549fd73fac3cb8feb0e2a1e6a99ac42d232940064149000a6674b2c24392d2a39f473c50e5331886e4522997c09b012a0d049044c8b99160062996c2b9053d4c9e2cb859b0e91482690483d4a63f0ba4172874aa6272be45908b1d161e32e4575530b85d60bbc3a552d7a5ae2bd2983c49d040e2a3a982c2930f9a1e52907d0e7241d4c0e57387f715c93c2e7858b0ea5f713f436452f78b2a164467452f1851e0f4a976d2d318122dcc3a552eb85ea20e2972c7f72165011602280470e994b7e00d92db80323992907cf0f15c928d69078a34a5af1fdc57952d38e9a43dc3a452cb8b2a16443a452bb8e9616643a652b58b161b3a75aceb515c548ee91d8d950f2d35c658b8aeb164235c458752afa5162a12938c6dd0f012d7637686ef01310a566ef87e885172d7414a828b24e2025a953cabf15822b245628b83158d0c26184885ea53f1bac1498efb0f314a1e943871f0aca01f2945ca7f15062e0c53e51d3a3a62b4a943c72305921c7a942c42511694a06103885ca2472ab455a8ab322462aaa93fc0e506a949ee03c80770fe13a067408af0a4eb279c5138a5f11d949ae4ef8a1f14ae23b2116c22d1ce1498e187824304f1493e58a8b0d0daa2e1a4d2c9a507a5491654e801515d1490e3d38aaea483047c8875095a12a2b427dbc33f1f6d48f611781fb04e9446e325911b0c8948de20b8b9892df25bc301510b867210c48855063a0c62ac2626c11918991c3e3878af09b5f1f6c6d7523180ee088c5bf52278e4a04bc3904cf79cf2443c19c8cf6a4133ae414f4f5b887222d2330c661068205947ad4661905a0a6433086f70a7e1e6a8f5c8a71146105c3f98e4c8e1f1c3c57c51db9b2a4a628e9d31f15a13f063758fc0a38b088464e51b3919a0c443e3881910dd46c61cb921ca20310b488049ad802e006c00c89aca1970c4c10f90e09c2b18842dc8e14a0e31ed41048b849f873fec8384d7d8c0e35f24dac9b50455388621d8e209ef718348654e038376380a71fc3ff1c7d2d4619f8b509cf716f48d84c87907e3f0a512c33d14490fd61fa8e7a93c3231c4f08d9d233928264658a09190e2efa081c7b50205399e7a48e66899f00fc2674dad9e9236b24dac9b51ef5016644f80588d731af435c51ab81524baa665c421199544e619991389c4320c47104739a21e1ce2701c09b1c0546960c891d2a2431afc8904e3f80ee38fa5a8c29b16a13abe1998eae90870d0c42142378dc208da4d1c6bf134536f604c8dbca3330cfc953517f804248c2403c6dd100d459e1c891b2a2cb1a848b25129919a44a28b0c43522c139ce1278e728cc320b4330432f86260cba7e1c7291f85079637081e48c871f843215163864a4c4a8a8c60f26450f1e1e38d488d3b1a748d24ce98dea33a28a6c39324813b4e30b8ed2a2971a5c91350c38dde452a7ccc3871f31))) (q (q (ReplayFast.packedGroup 6 0x6c00b8047138243c473c873923f243cc4d8803700462d7c4e88f84806f1ce48fc812f1d1a006400d8017008e27048788e7921e6382c7308f6d257e2ce440d89ad26c21dcc4cd803713fa22ec05f8f85233a40cc3268d87140902fe45d85cf1702081c1a78a0507ae324a01bce611eda39e439c91f90032006c00b8047138243c459c89ad10364d844cd90ed110243cc3b9874f025e3a344d8898512ae00dc6de8ca721ce1e9c65d8cd31f0a19340bf865103f608140ff8e5107ae32d44778a0509260dac5a18ecf245e035c43f8f29017e3dea39cc82521fe227c7308f6d0e7228044d892b10fae270487886e90032006c00b8047146a1d4c9684dbd8ea64ac44cd4bd78cb21eb44444a0194022f5a39cc9c121e21ce400b8f850032006c6de47398e722292670c353069e05ec15b9058904b2f5c00b801b003243bc4e889c121e239840238e790fe61d3c50089b10fee20943ac8753135a266c929849d17a62812500c7f3138238a487847398fe6229c3428738938323e48774995809627d247cc01b002e006447c89c1132923e67308f6d002e006c00c88f913fa27447c28387140247e41928ce1136201645008b9923f133864658c811e2628144cd86d5250132de328868a91f328048fc80190036005c65b8a05218623e44e0d10f1cf2338247ccf850ce239847b683870036006400b8985006e26544e080591f0623e445250c3940247e4861801b0032005c6dec4171b79449e613880d0b061cd2670c41f19c132de00c801b002e32da500d10f0036006400b812f1d1a28042de8e649c17443c73c912721dd280600d8019002e28044cd86d51c164d747c24e0b8036006400b89d099ef22f44e48bfb1129280600c801b002e28044fe8a0921dd280600c801b002e382c502812f1d1a194467b801b002e00644ca910f195e280460d8f84a24f0e0c98b4e65976a28124bfc6550c6e153c444416f92fe156c65a865d056a05ba730c04121dd38a600d8019002e011c73c89cc9bff186471440418036010400b92da93ab223432689a680832754412831900821f5c3b09324996f183c73040418d1a3a3402089ad04a64afc00d8019002e473c30b860f1e52281424e85bd200a32da4eac01b0032005c6ff89d517af2f5c96f4dff8036006400b91271cc9010600c801b002e011c020910f1cf218542fd8dff0d0a449c5ce90f126c6340401153638b721d9428c535d8b9e21fa992c01b0032005c0208e79263f0e4c13c531788560dfa0e5c0fd039604f2978c5b51c894b862dc8514a57f18148e7c019257d359e3598d66909b01dc149884c804b16f401250c38036006400b88a70d0a399283ac1930d053b666018e7b8202433a6a2c33122e1010e08b81131916010a699c5f703724b4a695c0e30bb1289643e838906a1011659284e1048e1d5c37492bb1d262894022833b1b4e430c92047c18d8e1b3c0c681d08907416c0c986f70e4a15b4241907500f91de625985ef20b61c9217dc5bd211622242eb82b702f6156465a88e100d624244b089a10ef20bec07483471a563b6443f42fb801602ec17d47798b7a175c2ac849d09221f0469580e9017602e443f87791cf534ae2eb855916ae34cc5a1445b9a8a39246958e610966116c7ac4a1da306443a064ca1d0192473a965c97d212d397e72f8b22a45b2bec58187a715fd451684385db22572ba424e8b0ca22f2b643288acc98eb4c7c63a51098d2e1b1a524c24314913ae675c9109079d440e19f92f08f674c9403e40a38f66028a866cd05170d42be07286090bb53c66111807c965f091c5ce42558992132c5974071970a211c03882ad04aa4cfa1fcc89511260fe46ce4ed99eea1b8c3e04d3397420c9c69987c08a874b2c2a1422b84f209dc189822a9d4b1ba46098b251c6f10a45b94c5f8c3204640298c5e806704bc01945ab89b216ac28b4dcd813e026c1868279181211826dfd1ad245a01f26dcc213047e09da6bcc3890652433268ed0e704023cdc36b8ca719a635841a283e510fe23bc7678f70999b1ba43aa871e985b163c2cd86ce97f719ec7724bad859201f20fac1f5110238dc3ca85650f351a4655e90131551116e3758efb0e4a088c10d915b0ac601f20d9caf91db22c3a097c12f0d22116c88181b2924b0b141658466836704bc22d86911af21a446dc8b4d25be06dc0d98bfb175a192c30a809288b704bc22d853d124a1a4466649258a7a20ac3488b79262e192c4928c2c88b7116c097482580363c6222dc6911786209422d811f25bd32de8878e7925c12f0e4168dbe904b373421d882488b71a445fd8bad0c2a1b046a484e485171d5c752412f8d2204bc22d828b196e22c2429c64d06b90a2e097828b0d2236e49ae92de88b704bc348816085431eb43d788ee82c310d445a412f918a2b5442988c5118234741458bc315ae04bc22d8ad2825f1e840978acd156e1a4459882a121de06c40b08bad242a4cdc724931c9787214c145869102c62f0c96f49b18036005c00c89b0a0932a341c58a74a06b1edc82443c9910a0f2268ec28b0d2234746dc88b126ba4b7c21a8cb69a3b231445e8ad897871a4421a8dd70b2a166489590ae85171a441458b4d9b720bd4458445b8f421a4464b845b18d9214e348864517864512145c8bd118a230404d8691087636fc8a482f3144a0a2c88b851d15ae) (ReplayFast.packedGroup 6 0x4b6e0e786210d91316600b882718b1316e30a8c4897db0c8c96d8ab118b610041b288cb17d94b6e1928ac51196063620f83f11856063444a4bed88022fb444a819117b20b243ea8c7ca5a30de41728c60a3a321e444485cb0e0d06362b8846508c60634162807ca2e703fc8684d19912e1a046fe4113822647423a6d1f308521d34714837723bd102e2708e4082c3063c16383610815033e19c843502c222cc2cd8d19106e45cc1778ce507aa0fec0678168a57702740e3869922dd4abe8e98ad8a5034abc543482d905620b400b525384822e72857ca6f093a42ba361c6c3225d47b633d8bbea37306e48dc4e1395f616f45774c93893a2b8a2bdcc930cee15ec7094b69813a026c41e407396d201cc8f685cea47f2a2c1928a88a0371bcc99940d581aa0252039c0732156406a7a7cf4f155548e645981bb116148ae21784668ee71dcc449521985e60b9443749718afe0a0c49d8971011a1a2423b4d21812a005c8c784ad1a4148160e788cd08d539ce1988f630232364c7394daf8ebe36ba8e3d1ed18c147061628d9ca37b2a643d38a94a0f715c482d907aa2d32a241c48a6f1d060e0c8b488cd118a46f454f8beb15160ce475642e38672118417182b907990b8e19c831d05c60f328b4ca6f039e2a248b491bd08d211948de82c300ea47048e388b3153d471e8de8beb15160ce41bc51bd8856107c54f8beb151545a653781cf23aa46f48b4861d22ba0c5c235846920b610a400b85b30f221b3a8b4ca6f039e46f48979169152144be8978d9ca2d329bc0e791bd0c9a2a2454e916908ca107c6578a8aa2d329bc0e791d5238e005c2d991bd20b645a420b842b08862a7c6259298a2d30f5c54e8a6f039e45a423451c794de46f40e78429240a11942348a9d07ae45a6161929122d146f60e791d52456486400b8429022a119423482c3238e188471e813b031e46f420951c7839e3dac8e35219839e4862915c1cf23aa481400b92198b66185c368512f880644ba90ac89908861e42902c1cf0852280433d87df11254756188923e98c3318482591d48d3710ac697904b11661a6c17480169c7f073c464839b08022f242358e3f062e300c6ce91dca3f3073c31086d0a3cb1b8443f81df0e65335e33b8cd6a3bb10044658898a187102486151d58d36005a6c2d105220e361400b4d358dd234d219bc335066e02528e7c64d0c6546768e7840708122f648ce51cf917a1f928cdc0fb233546766ce89c8a3370e441b347e5912a225c3f28d9ca32f03d404a44fd89fa48e2855c69b215545c6232846b05ce0c721a0c3410129453e123875b1b5246d490290fca21f0e5c90c40ed825604b405b80ec93cb21b443785b3167627943cb4faf902e206400b4bf5a29e3eba081c60b01ca0e243da910f0bb62fd443e8102a21f03941c482690e0a35e41ab817f1ec141ae3fd906b108943fe19983d28143416c05050f38f2a16543cc50f187262f8a877d08d06be17ac2b685eca10310c484050ed813a027c21f4b33966646d2038d0710f6a01c2872cae715d22b845c18ae2a187369444a50ab8d56005a83dc3cf098a061c03e40f781ee0252639c6e918e61c842b7907aa12716f430490870bae263c07180db21254176691888b111a28f43de919a97bb0a6c5ee480f901e106445246a5919a1a9275dc6df1d7523e6217842d11f1416622291e48b2312e42c8424b802e092c8cb882905ed40ce34c90aa9fd31bcc2708f858bf21a54699c5ff1a6617e27b6d15d23a93ca60d586c88a8b164c2a24e8f8e421c7c11184bb00f939c608086790bd520e67388e53107216642fc4e8d950e1fdc5404e799506182c57a4e658ad61faa705ce0b0c0a17fc2fc868503721a5434b8e65002e47447d587f31cf2182c4518af89cf3228c5434e658c0a382c8724e518592089a714d32725a536263ab8d889c17136c39f4e099e92277a6f4c88b160537564138829002d36f6211801684cb099408c91e29b0f01f41898dea96d71d2c95d883884cb232c200832107323754132875b0eae02fc6de8d8684cb232c200832107322fb42b891dd06da0d9c5b58dbf110248540c6874d04ca11aa6eac8cb08020e6419b8c5b06ca03d4164807d1b7b15c45f64d898dd245c26c3cda520ba1faa3d9cafb15fe33b45804321866202642b7857106421ecc37a88828a1314243a74ca78eb60c6413947b3866202642b78565012a1bcc6534097a3ea47a204ac095012d02661cc8e77235a1eca04bc099012e005a653d215091931064448b229843157c3c94be78f9616dc4364b4da322108c2334b39839e37fa081c17f02052c966f489cc91af091c3ad88d6946b2be43288b04903f207c40e8016940b26343014a0191962efc23248d78de2235a4fec46508d238249ab49d1918a4cd24e0c3911d5926c68848bb50d2e19e408f8d88935b18840299362933708040048269069e05ec74749859d2601141238b2516e606dc1be84e124550b8645182e1114d255e1cf8be691771d8c610482587f22f6433e83fb112d1f5e37587cf11261c7c3b9c56d1881173e21e8016817f225c33e8dfc808f15bc2f340378d2e2d3200dc407112900666ea8aee802f43bc05f87d70032006c00b8023141227f2011c9c121e2006c39c91f9002e00640238037004604bc7468e7921e6443c7f486511cc902fe7308f6d0032)) (q (ReplayFast.packedGroup 6 0xe041bc82cf0216355c08c83830eb64e3c8de860d00963dec27c812b1ef2155460293a68e8b4e9435a84e101f2138c26393911c761d14735801707020de4167810b1aae04641c1875b271e46f4306804b1ef613e45f988a7025615540d293a782ea1cea3a2c6b5023e1d144bd53a58d6a47cc4bd539f99d204741bb86f30ea11ad635a897aa72b1d6c123874e8d6b24bc67493911c76221435a810b023204749c786f300621d448de8453045e0dc41bb804b0c1a098409582f9037e233423446b59c761e7430185ff0d321a5435a9301002d24be71d881f023e1a6430184e101f2221471d881b1cbe207c08f87f3114a1d1c4975391a73638ec8fac75909b6339c9c8811f23e94e4626d86150bfd141e1239183067a1d646d491b5036e005c40f82e724c60f1c28388709c272214916860f0c2e4e749c786510b7a175c24e8e12a64b21bc70c883ca5df2c1c3d38b109c274e743048b071b06384c442922d16121eb43d78a5713be287c43f9093210e077c19580e30e5e23843ba891920c142b618b915c9cc7233440f90ad1cc51d1627091f301f21d141c051f5903e102c08e4e63903e008c188886e9aaf1384271811f19160472653c213194d044e2ff85f9022e044c714404389c2138c021473b8e762c243de92748e771ebc3d3926a88a74bbc9cf843d2546355c9779391273e0cc46c9881f0f3a47d422993872725114e9ca92ef273e0e0c1989391088e3dcc9ce845108a6355c8fa92a31b26207c3ce8f63023239cc8f9824d245a16f42ff8c5323be181471e858d027621c406b80f10bb61cec2478e629aaf4e7c198939125de0e0c951879d087a3d8c64281e71aae3d8c21e8c8503ce4e5c08c8331264a110c1b253259c321e44992876aa74718847b553a18f4e1ef452f88ed16214e7e9ca91bd070e490a9cecaf30f4e2bba9cdcae50f4e2b829caca9d272a0e1c5595395a7224a8c46692ef27224e549cb5399884e10a400b471986621c629cbd1f508794e569cb939525464bbc3ce93991ec64c94117859b270e4a0a9ccc11925dd4e5e9778cd127214e569779391272738f467f539192f62b62921d24315554bbe97791bd07164e3e54087a714f94e3646691ad08ca118c0e6938b862e01f29c4d0ab116d4e1e3ac85b110d92cd61fa838d083e2f8c59a81b1a70e06c400e538797e206c40b453858c1e138c2fc522b838e48aa9c1cc3f27034be4855507d996a028c104870c984f15b425f480d984e203483e537f91fa41729bed0fd06f14dee24e860710f21c2c64a82070412080476a88e5196a156c2aa85df09f603940265379833607029bbc617164d4dd6100870aa6e720345d45371872a48129b7c61d0bd14db636a887f13d20d14445536b839e23344ab4fc98e063f229b4c41700894d9e3428b3e9f7b1bc47de53659c960252991c4db26454d8e6a28dc9211245663768094998f07ec6635079840245545d0407380e622f401b4c0d839e0e542344073956e28249ae8ac5117a42ac039907911622afc04e8ac316e617e430a860f157232e455d4073917a303456090ab11f222dc0398836981b42ac606904b22b14d7645e8072a6af358474247b58f6a081478753519ec63f64121898ca67310ac99ac39308c51f8630786ca80830c642dc87651bb221dc3e487d90fc2300c63e86a5039a166c52c846705ea0102999cc1f0fb22efc7798899265f087c6ce53278d32045c70853098cb634aa476cd23147a23b28cdc7571d4a02c217dc2fb210d458619480df06a5455643c887d10b943a645e8d84a10b1bcc37a92f4a1033bec747506b8c224552780c7f524e13a2e2dd858b0d2a17e22a2c60f09c23d6475085f90cea1512184c67522ba1ac4359830880e301a40384cbd8daa32f2067c12f019d38be36a906a9a4303e49844cdd836a4212626c3371e012eae3038baa93830cec626478f82be4cba355c33123351aa6097916089ab0ce4840443d8662270219ec4d501f1041e0978e8a81f30cec083409581f202520acc1590129054e0a9809482bf057c04a411d823a0252077c0ef012903ce079809481e303c404a416582ca0252069c0d301290336066809481a3034404a40cb81960252083c33d012902d605a8094803f007c0834169803e05a200ec01d02d103d619880f50d561aa4604878e81eb0cc407a843d0f1f0dec717878f179d2d7654e8d5915d110f621e8c0881eb39247828331013a027c07a84d725aa43a46908cdd0442094207ac0f5023a2d745e7521194f229ec8458a84a0eb2a4c3288a909cff2a1454e8f7b15d118ee88b8ace81eb392404f809d045e3c14198837b1cfe306c30191df086a131c049858b16e642a46e49147066208841b283d71e0a02546e480f5025e467493390750822115c25e86cd057a1e5c31d88c10da61ccc5898b151bc22c42724c331138204647b1843d087639fc90891df1c9209449a88094a64b135c30c85faa62f178c84550058c164012810c21504e209cc3b18056975716f481041898cf23cec0c48baa98c323148838c609653014c594418b86822f2a0c0c18b03022f72925d24b15e14b7e591905111493ef67de8fb9012931668008c58a44338bc2c3809497eb4a445fa4d49908a40bc451891511491f4e10a933882b73ee43e9929102b602543468d4882b71f4c9488efb02b648821a0c33f0681) (ReplayFast.packedGroup 6 0x3fc2a550dd838e2d3286bc7950f3216542a050b7879a10cc2188016a12702541b3506f8de61bd404a505d96021fdc57f4c87990e2c5a3facb15163e1fd458d5051a0a22c5281bc8d7162d3ff630e8eb89f7b1d746474eb982321dd47608fe70d2a005a18ec42b072a073c606846505860c7403a8768913b3e9c75c454b86d2088c44e85ed06ce12cc19b436986d2152c1b642d5908a212c15682d516912706075800921ad1de61c18f3b1eb22704079454b91021de419b44079b3e101c2a54c3d9ef630f46ac46818dde45622a5c6811b3e2f64111854b06d63d6e44083371e8b12cc392454b9b3e088c3408bd90bca1c942a591589cbf0c8c5e54e458c1e2a9a71dd0ab1eb6005a709c6ed023937ce3c58ef12621374e58f906f1635364e4e093509b23195c4774d578d2e17e495a916e8ffb1ff486e4d4980fa457436385670bcd22c617a92dc886f22cc45884372155343681b92390ed2005a621c651212525ee53d80e515d9256e558895b15561ec444583e11ba627e444f9123147e281c4e3897b18864c8c0488aa898872a2455285c70f6228fc50389c701222aa47b891510aae168c263870d1096096c27a497b95622aac3d8888b07c2374c4fc889f224628fc50389c7154e196486d8b4b15521a342fc84e11a923ef47a5495b95561ec451f8a07138e183c30a8617154e2a945388c9506363e3c06d8f74925f1bcc08e48679f4e17b242dc1cb17690bee32882fa8f4f1a5491147758d3243d239dc0bb12f50cbe4609177006e36442e742df8e660b7c39641cba22217e20b8c3911ee502ee71d879d03960cbc2dc93810f3a38ec35a88cd065e16e44428479017601540e586851cbe228c3f9929910da1df41888033245a05c49ce915d0c361b4498a81cd004601f42cb8e44865f072c71d939b0d2e0cbc18c81cb0d0a4e6c44286971cbe229c20b88a30fe60cbc71d88cd0f3a4a6435e86348397072c71d868f919a471a23cc8cd063211e20e5ce3b119a216c35a8d830f3a221472f81cb237a340c406832f273616e434783170efa21dc3f9803311462294397922d10ce08d439d805b0cae3ff44a9468f9c76072c197939b0b721ad44428d831cbe216c40691bd01764e3c466879d0d1e4e7430587750e76219c45181710f4d219e3ce81a70d1222943d3d22d0fe600cc43647458f5e34c45cc8b9714a91cee35a8d8310b6340c62187450e764e844038b088eeb38ec347939d110a05b403e80e3210e48b430a88668d1f4574812432f8d6a22142298d831cbe216c4068d03237a02ec9c78e3b119a310c3a2879d09ce1834025876b065e0be418b83111cea09840ea82350d1e21b43f988a3114a1cb40d3873b00b609547d08953065a3432347c2b50b3e16dc2d98ef700fa005c382816d032e49aa197c0bb271e183435a8d83110a397c42d880d1c7623343a2879d10ee21bc99285b70fe60b3c17a88a3114a069c39d892f24860e349c641cb9c7623343ce83190396071c0e6868f08f20cbc9cd44798b7244c2197c4171c760c644428e5f0176233442d86b51b06310c3ce84e700ae340c45288a717321fcc93c8a5f217e4a6401985b70b6648b403e801718121a24210832f08f24dfa347c1cb039a071c71d8319110a397c05d88cd10b61ad46c18c430e8a1dd42db85b90b6601f44ad8057002e0a9492182cf1a0620343d38a5f16121a3c35a8d83110a397c42d880d1a06310c71d8d93006648b482e8d5706b1364e18c879d24324c7a6abc8851cbe216c621905d0836355c61dc39322151e9e3d38d311732295452b81a7172e3e84532c6571be5216e35a92ee8eeb38ec18c80bb271e233435a879d10ee00cc3b2939b0c1a384c363864d111a1a3e1eb9334839738ec18c88cd039618d61c984688397105c71d8319110a397c3ce88a50fe64a64074c5b3273102ee71d88cd039e02ec9ce80e918761dd45bd83170c9a072c31a8cb31bd518d635a8e3b0f3a1dac446886f264a0f5c17a8466839702ec9ce8e3b119a03a45bd861d187e16cc3268775062e29940118cb3245503a60e78e3b119a1ad43ce80e921560c4421689570c6903a63ce8e3b0d6a23340e7868501764e7430e88851cbe03a445187f303961b4432fc77d22b9072e30e88cd0b6e16e42d9876b1c7a21bc18b831100fa008c0dc81ca81d3221472f8e3b119a073c3428bef12ad02ee0748685024238ec3ce88850d1e48b405d85b90c424e0c72f81718b7a19443a288a3114e0b8432f8631033e16040b8873a8d1f1a1471d88cd0d6a1e74442812f00661a4c3478e5f002e0c44622886e81d3073c0908e3b119a1ad43ce8c3b017604bc01980e9062e4c9443782f5181903a609080bb2522185c36540bba736181c44286b51b06310c916908b0ca216f4843887f0bae05ec05d8347093a03a45848a57120e0a823bad15d16f518d697c88230b721dac43746339182362c85588b088fb071c466885b0b6e2d320b8c05b0cae22340b886350c6611f42c087750a52289c7a24d5795861e9c55f492f87ca0384446817918d51d163dd87ad16111ad64978e3b110a4e9435a857d1cbd1ad635a84e101f24e943a2811f0702091c8de8741098e24bc9c880f9023e0e04117837b070638ec3ce8d57271e364c4bd4d578c1a012c13090b709f11d163a293a50d6a138407c84e3098e4e4471d8e6b002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9443f90130e761dc41ee8355111a05f42ad85110052346c1c2814911760d0c4158a1f161e3cac1c382ab1f1a45a446b83b9160e02e437086df11ba237c48c89091276078c41ad08b01d520ae1ee888d02fa404c2ad802911760c9462a8ba111c223cc48c890912762704833865112cd14461c283dd1a360e245418ad7064a0d5423dc0d71da50e1645d83dd064a404c4468de11ff2156c41a85c70a22195c1c28d1b06aa00a447088f3121224ec41543858a220f740a4883f1bc23fe444690130ab622ec32b802b11e624ec1c2814d0c5624ac4708909106a171c3d8832510fe4104129884314664a445878f5d06a211ec23980d713823c6c6aa8aea8a2320d42e383dd111a404c2ad8ff9117614440158cfb070e4d4a67dc51120261ec41ee888d1ff2378467d4835906a052441f90130f623fe41ee8de1111a14447d28af9108633ee67d817322c60e140eb907f127133ee01590130f620f74446855b1ff2378445d832511c223cc8f78919125624ec43f820d070a031467d4fa58a2200ac80987b107ba22342ad8ff91bc222ec1928671063623cc489893512560e144b38351070e08340048cfb83ae4d324b3c67107ba223480983250b9a037c43f8151033e259a288c3dd0292221441f888d0c9a404c2ad879d1ff2378445d832506860e8c68d835507060e1c1c4802902fa45a447088f311de2464484893b1382173406f887f12ce105c0f18a33242e2c1428880f91b5240fc58b41e38832106c0f1935492cf28b46188fa503c520d61ee8149107e2234809855b1ff2378445d83252116195c57c89d7142e238447988ef121224ec421869d1a360d54415c38913811a761ee888d0cae404c2ad88bb064a4cd434e414987ba22140978037111a052431d4779a05a28b20a4c835006e2b5c1ee8835006e223409787791bda22ec1928bbb2026156c5c582b50b8e23cc49d88e112120d4406b8de10f6227041c281490c1a259a1c2c3dd064a0ed48b182d92059052641a8037202604bc3bc8b8b056a0f744468ded064a2eec2ad88bb11c22424479893b06a2171c6f089c11ee224ac315887f2082076c415814900720e12415c3dd025e20d401b877920262e2c15a888d1bda0c945dd855b1176238448488f312760d442e38de1138223a4415892b20821ec406b84731aa6259e5688f1b159520ae41a8037202604bc3bc8b8b056a0f744468ded0ab622ec1928bbb11e624ac820803f08f63d723bcc3dd111a1934809888506863a0c1c48ad70c7629d43d8861d0ef22b4234ed1ef10fd008e4629101004500de01b89670d39008e46290a3209620ac0114967918a441482580168d3b0f74192869d12ce0d4406b812f111a193479d9130806f231401b49fd95ea1ec45774967918a0d0c1c18387071245a467d90ab085a0c3423481cf220e2a0234ec8c5106a0f744428343074637844b38383070e0e2454d8a830856073c60689fd08ca4534189869d082642ac01193890327064c2c786cc92cf04bc41a83dd1bc22c0451589eb17160a8645d83dd2026223432b8967054120d634788349a4b404c2e387af07ba334c446864d0ab622ec1928bbb17160d446f68f7101ae0a8475e85eb1252181430e8967000e00e44ff83850419259e2ad88bb07ba0c94914933510fd20d64b383dd111a404c2ad879d118204bc45d8325139e283c567887f0da634949148ad50f2a09f49cd883507654e6e19283dd1182404c4b388bb111a156c4e78a0f025e2b3c43f922915aa441c85552298dca1ebc9144d25902a206c6928ad492cf0f74446864d118204bc44283250c762b3c31583b50d2e183c5da841722121b2c2be85b30356259a9c8c8c110b71a5c307885aa26b118c89a911aa71f1d8485f53818ec20c649bfc39304f548a675e877b24514cd63158ecf03ae458a914c149077147be15a91ef20813e96044815091770f741928fa501ae0d441c48a37148e017c02d80810106017403f88bb24d60d5410081fb0706154451d9335149e27dc4db9013111a334c3ce873b0f621c043268a6310fe0c649148a530c563b3c49c9066a453144491c80f3047e09ca7d2d335149e0f74446864d0bd617bc24786050c22202a45dc8bb148d39863269228917722ec99a8a4f07ba0c9473080d71f4a3cea730c60f06a228941c38a371d7228ea45dd013064a21fc3699335149e1e74657864d27024dfc5238a630152020c040807f00be016c055805d070e0e2451d8a37117618747ac80f923363b1473088c514d61fe44244e618c3a073c5bd914d0da2163495d8e60a7034dfc1c383891476291c51b8761063223346068e1927314dfe99a8a4f07ba0c949148350a6a30e1c1c48a3b146e0c642158c0ca66b32bc19283dd0ca2411c51b8de314a5410638090409e3712e430d85ec870b0e141ee88e919863d547ae891d010a00ec1c281c1025511ce2398f1a9903232c64048af862223340e7920508d2416c4574c8586623d8c6428eaca64712ac3c585eca5df391c04a52dd90be005a95ac259002d4a461c38a9ea4871d4c01952398eb600ca916c331251148ae36d9044a447091c1394b6391020c8c5b151bda37a005a909d25b24260dea8dec6170ee945de0bb817b025945be5498aa910862af28acc0f30bd9454601086f921ad1d163d68744a2632bfc3288af2a22316d425b851aa1eb) (q (ReplayFast.packedGroup 6 0x1fa43ee919281130f7419281490112028454f92910aa20d4458780d7027e051c6618f03150e2be430e8f1b1c7a23fa0a3c149011202841ee832525220d4405e8a9f03fa3b6c2a88a3300560e1445d9013111a156c4708f2b13060a8432e80df055504fe0a4808915b502860a4808915b605241c2808916420c640a380bd11760c9446680a107060e24543936b2732105c0f18a2d186248e40eb82a7160a05340a840a182920e140448b21063202f40fd83dd064a0d4406b835501422c3c3b0813f150e015c072827515f205cc2f58761119a0c648ae86790fba2dfc85f92191c323bcc12b4173829202241ee832506a204fc54380e50c1e2be209fc149070a022459080a1161e1d841ee80bd03f60c941a880d7119a0c640e7839f26d6078c1398c09036e185c09f40a1829202241ee80bd070a2c841928351014202e44668319028e22ec104820102a205cc543839f26d6078c9cc4173864a22ec0a480bd01120e14590814704020f741a880a1017208240a881fb06aa0c64090817286ab035c18c84790eca37643ce90e1111e2a1c32680e515f23c6c30d8b0f0bd24c54247881f13722c5a050c3dd064a0d4406b814702920e140448b21017a22ec1da9163082e075c153936b150e23a40728af90142071c0a8835508f2376478d861b0f3a207c587888f162e19344dc848f0bd10d5620b936b063207ec0b9c05726fd05461298a33005648e43b087650eb62c14587835515d502861a8936b150e039457c88e901ae233418c8253146600ac2338151160a05cc57580a10ec21d6c5878355962e234475d8cbb167902860fd80a082e711e482d81728143183c050847920b63daa050c8cd0632028402b82751e76193433c905b111e42fc3f990f706aa2c3c5bf8ef30dd62da21aac6fd197a40dc39d4151919a0c6491c866301420544346860f10c505ce30d8f6a82a3198c466831903f611e485f805704ea43dc34987e0828f05241c2808916420f74192888d02e637b41da838915b6105c9b58a868113054412981470ce202220a8c3dd000e22341a18e83077210520a3c3dd000e2234326832504a602240b98ded076a0e0c1c4841714ea3a7c5664089800e404c1ee888d0ab602f415a802b11760c9447091ef123221fc0a3841b141e0d5404480091f85051e1ee888d017a28b461881d70c560222062ce6b0e9500ce2d98c3e800f00cc1ee8325068622340a3800702e637b41dc83b522d2105c9b54089817a404c15a83dd111a156c45d802b11e624ec477892911c22464192820d19a6419c06281510112067c3bc4007817a00ac80983dd111a156c15a88bb11c2246465a814700660c941a188cd039e0ee48f7800710fe45a44ab8417145a30c40eb80c50c563dc40a880851da9051e01983851456210c1aa8de3160100ce05e802b070a22ec1ee8325006628ac5418843202622341aa8389208e37c415a878c810f0e4c9114033810e00cc1ee8885074622341dc8147082b37b40034147919a0d0c1c1814722d1001e19288bb017a00ac1ee888d2026156c8f7887f056a23cc49d83510b9a3dc41aa862b000e285c6929066877302f480982b507ba22342ad802b070a22ec19283b8810f02f4015838511760f741929013111a156c15a80870773154402c83871bda1ddc7954087810e27fc5378355247229ea1aac0bd20260ad41ee888d0ab600ac45d869d1b21021e05e9013056a0f74446855b005622ec1928389208e37c420a8f7111de021c34e403386aa15d405e802b070a22ec1ee9013111a156c15a80330772171c20a89ff14f60a8432b8f2b11de081c34e4415817a404c15a83dd111a156c01588bb064a0e246f88f711f02106c02c8e9d083247bc6818a030eb63b121dcc0bd20260ad41ee888d0ab600ac45d8885064a48441c490471be2285c5768e9d1f0100ce3ce92430066385c39d43558b66027446680bd03f60f741d19013111a1e743268e1910da0c6418b88170b3616542cc873b0d4a0d54393807d09620ee43238a6117e2180a1dcc0bd20260ad41ee888d0ab600ac45d8885064a484483a8389208e01646f88f831ee10d562d988cd06aa3864393831709764574352807c86ab1f743f4915d0d490aae01486591fbd04ee09d813f0c4238f20f1c1cf014248120a3c319273211a489a81c708f21ce4075c05724c502862d98e1910ea386c05040bd864a0f741aa80291a360e1445d9013111a156c0be81e30dfa02f407588e11e562464484838910fe1dec1d983b9033e02e441a815081d70c941ee888d20263e34075927f0b8e1ebc15281e30a22346c0a4888506860e1c8b48761028e2a1c540921114ea29048d98bf50e71051e2e38417110a4dac20a863a81d70c941ee835520260aac1dc80b9028e3e340cf84170f5e02f40f1888d02fa1e7428880d71a360d0c1c3838910fe45a407586d31206244c0a88623105629e49b58acc90571d841d187210e3e085425980f901aa044408d8a8114ea3ebc46689e4817b0c941ee8355111a05f48098d1b1176173405e882b05563e341dc819f0c56054448b890711bd20ae05e85cd02fa156c01488e11212237a0f1c32507ba0d54446817d0052346c0f185cd017a20ac46fc38901d520ae1ee888d2026156c0a488bb064a240c484891311c231541558f8d161e0ee420d862b02a1078e1ee8d1b0712) (ReplayFast.packedGroup 6 0x33646ce81cd18064772317c03314760cc43f986090a2229aa304c8c5085629249c443b5824a00cc51d8a47039e0ed4531903d0fe6144453588c5085645349c445118fe600cc51d80a501561fdc3fc8a5f14b6091c37887511826131c3ae84f91495129e37882470ea217cc0588587094e03e2220c33d23350ed61c1830f147e291c0198a3b0106020403f805f00b6017418c88cd26d648149a88417083e4e641eb8a6b1486078c19287610eb648e49358ec514a61b5474483b50c5e229a187c0331b2628ea150c7631a890a5e07f8d4f043a472a092ca470c0a00cc51d8125149618343038a3703073ae45274125806628ec092818318be28da0c1c605006628ec1c4860b147e293c5ff82a0824b18140198a3b09a61dd459385f9146e1a541c492bf2732475c51f40fb8ef603e2019c125071628dc5238387147e182403f808100ba020c02d805f01f63b1421e9397082e229c45286850ff2298c30b8032824b291c304807f01020174041805b00be03ec76282971006297c3f980a9014a1d240c18a6704c208bc1298125071a28fc18780890f8e1bac5218339083e39345a98793241a0e0408e82990a76005a092c511146e02a405287490306299c130822f1e4607ec05387411486022451f833106f20df4085812501ae11023a0c3392311144605480a50e92060c5338261045e291c1ca8f631d4e1d0451f42978c12229420b80a9014a09841178297149e1ddc51b860b0a211dde9128a468a2302a40528261045e029c288812b01ca042c51f833107010a5e052860911461a140538ec1146e0a5c095810b178d0a5e03f808100ba020c02d805f01f63b1405480a50c1209844518685045e3c8c0fd86050c1a17e42fe8a4b098e134c26b811f0e5a295407c811d257e1b4c52f829703f11d26304807f01020174041805b00be03ec7628a630ff240f20c1c18313c228fa34ec33108024a220c1c25306863c8c18781fb118e1a740c18a370a22035c07290cf149d060e3ec8609113e03ec30b81190306202c9248f148d3b1a7451b86050fb2182444f80fb0232060c92487251d7e27749bb41838fb216e43af8c491d623cd40c1469d8c1a182c525900d149d182634e860914cd1a76535869d147e1d241c587768e931a7451f8a6b01520294130822f148e1cf619890de8d3b1a745318a6b015202941c3808904c2290c117843506720e0452388c323724a1234ec60914ce29ac523874918c2297a304ca4714d6182445e88bf0802367433d88950592450a304ca3f070e3c8c52382071412295a0adc0e50c1231aa07dca470fc228fc07d805d0106017c040805b00fe056c93a82531056298c34e926b2562299c39e81eb04511d0645d8a428d3b20ac53187e1147e03ec440869d0fb2299c0448d6f14851a764158a630d3a1d02415c7e1147e1a7402e808300be020402d807f02b649d480387491412299a3f0c33101f51dee25585e68d3b03ec1c38331147d03ee02e808300be020402d807f02b649d407d81fb0d3a49ac36b877b19d6298a3bdc69d0ef62f023d7c60b0cee293a3bdc77b14ce1a7407d81fb1e460e2c5238e3f146d1dee02e805f00fe0204041805b0d3a49ac07d81fb02b6439c93a4777948e334451b469d81f61ba40fd869d1e451d2605480ab0ef503ee07d8a3f070e4a94803473d870e0174041805f0102016c03f8fbb24d6081c7914511814a029c1c5812c81f7017402f807f0102020c02d80fb24d6056c3bb8a670e92144493a8cd307ae0d9406b80a5014e0e0c0968391146d03ee3bb8a670e92035c288805d0106017c040805b00fe056c93a80a5014e1ba43d78c7307061cf45318b7f025a03ec51b47af815202ac3a98a630ef71e8442547778ef61d2406b8511014a029c0968a370eee1ab23bdc3830eee0d92288c77b0716291c51b8ed30a22459c525477b81520294053874901ae144452582610ef608bc7b1477b946e382c5d1810b02491446303860d0a211d260ad874914ce0dac3bbc401148d1d2602e808300be020402d807f24ea0dac1eb8cd31116378452b879d1de6298a39cc73b1111056e129815b0e72291c05280ab0ef61d2426384f909b6292a3a4c6f118ae1d243bb8a628ef718143bd8a4b1c7a181c3068a4f146e1e361cd81cf19611dee302877b0de23fa426d8b3f255238a23bdc6050de2382c26d8c0b264e38a48f885fa8ef302a40558f108e833bcc0fd8f228e7b02a40558f2303f61de239cca3f00ba017c03f80810106016c39e926b040e1ce239ec74114c61cf40ad86f1015202ac3bccc290e411dde3f9903c8e831cf43a08eef14ad1d0651f82530dfa0e1c187473d947e07ec39cc3871e451a761c38bcf147d056e0ad83870cba28fa15ec2bd1b39056e0ad8253061e19761988b5a8c57047c8f84551895617b2288ca4f01fe28da0adc15b0ea6298c37880a9014a35ec51f838704c208bc4f6903c83eb1bc43a891f106f9056e12987551c7a292c39e8741098e1bc425886050c0e18345278a3711061384853851103ea07ac0ad92268a2303cc08891590bd6359c7ab44b1814a02ac27c4415a03a0c021dccb23253619821aac88b170a47441f083df24564cfa155c33121810a8619b809884af071c36281fd9f5e4a620b9cac901122ad20a8c129033204b20a4c3991865051e189807c827f01f48ae8bfc8143))) (q (q (ReplayFast.packedGroup 6 0x182c81d4731806600e401e825f03f609841568a170afa288c042803b135e283c1c6869d145e1cc450d8e731c1627fc094812b01c6035c1b691ad0a8e22fe47090168e630cc450b8731211520ae84e811c8ef315f42d48a228e6f0e2481d462f8d2e2cc22beca0f0c5e28cc45f842b10561de451386dd007a00fc2be87f30e6d1de640a8778917f18bc5198a2b105600fc68a8d85144d1de688288f9116518be3bc862f0c671a547ec462f8c662344501862f117e0e1c1988a0691a31de408c86171fb21dd4342801717de46c245fc6330ef218bc1c18ead2732283a319c7790c0a18cc45f88d10d0a3afa468c82b007a336c4518a270fe61fe451585b90ebe3b3245fc6050e5200f45098607142e378c7608d0f0eea1a544a8801709ca420c2f38e31140e193433b8169145e223466d83dd144e13545054633807a00fc3194779807a00fc4ff877914060e2c45f8a070c5e1814306860b1426285c3198e71201a12e47af8f6d145e17b432682230d02301a317c82b007a00e401f82610c5e300460a873505f228ac5138a1f0fe61f1c43788730ebe234245fc9ff071620ac01e8039007600fc45f825f040e287c130862f1802340c39a812905f228ac51386d30fe603943e38a171a8621cc468ca131187167c27c48bf93fe182c50b860d142618141a1803d007e305450f900d09723d7c51785ed1c6219346578d031be61e2c50586d31d211de64ff803d007e22fc5038c151186287c302860d0c16284c50b876326761de2461c389007a00e401d803f182a287c3178c01025228ac51380e50ec21bac3e38a171a86284c6a88fc0917f00f401f862f1456283c25b86328fb70e2c7ec89fe896f08849ad83990ec2088418c827b211246b41ff87db16fe1c9c3769233096e03c402b48bb8fb63812447c6ed179d20ae4158a07174e340a41ac0d713fe1834094482b941e20ac4628a32905700f401f862f1456231c3bc803f007a305450f86eb145e02246b78a0a8023088400887268f5f3d9410f8d9e8ef330045134633982a287a317c03d007e3cba288c6ef0dda456227dc331048e47a41c791e321fa42141b344b185360a4c0af81550a6a01f219dc09d216d0c3e391848116f9014632c8e84804f00cc0138fe500a1082e654888a83fb184425c8e30830716dc8dd41258b66005a05bc675134d02ae4628d5681532304053c6331b16208471d40a58d0217ba041c3190105010623c80410fbe2efa041c39f21f1020683d889480ff0f3c02fc15900f901768e580fd1ed900ce0198a4680b7073c1c986210ec62ce40298e0f21960454888807d031e06446e680170b5e39f496d4033806628ec1c980b7147e016c533808100ba017c19c906d00fd017e0198a3b024a0294053837b22f2042c6c0405d806628ec1c9805b14ce020402f805c810302dc51f841f085601fe521800714d5016e504805b01f2017c836807f14d607f41b993990d2a180a03fc4c709a612c4525405f816e03e403f8605006628ec02f83731672292c303818280bf02dc07c807f0c0a0cec019805f147501fe3028a370c1618345278a4b095638c4991405f82323afc9128fe71319016e0198a3b0726082c02d805d806628ec8bc837b06f2161c51b811f0486263430592c1149d016e105805d00be01fc040808300b602dc51f8417083e10ac9cc8a4314d602a47628bb314c616cc0448a670d2a23343028c3f0d8e1ebc51b40a9885629ac9cc8417006628ec05480ab048e0c3c531903d1096389c3f9879d14be1bc4592430f8726453a105c05d00be01fc040808300b649ac1878a6b024a00cc51d80a5014e07f427d8a5b0416482a27dc0b7147e107c521808914ce232c20b803314760e4c5d98a63063213ec3ef8c03177e387a27dd3990b6600cc51d8319085211e494c879114962dcc27d85f90c1e293a0fec05d00be01fc040808300b649ac0198a3b072602dc51f851114ce1de40fe88cd14c5144605b8a3f024a18bc2888a628c5f00cc51d80a5014e4dac51b812d01ca2f4c52741fd80ba017c03f80810106016c935803314761de40038a6314860c64231846907ae46440e3888b0b6e1e740fe873a861f00cc51d80b7147e231452490ab250a34bc521808914cd082e085812b023228da05bc03314760e3c187862f006628ec09280a5014e28dc4158a370c5e0d0c09280a500fe029c02d820b149613ec096812b01da02dc482810e841728dc3178125014a029c273812d025602dc03f808100ba020c02d805f006628ec08591e31d8a0d0c4fb89b7021e2ee44868911045e249c7a08969182a1334006846f04161c2a27dc0a50156127427d482b94ae434c6e4480b871e1d8c9b1462f806628ec302862f146e182c3068a4f14961dd43d3801723ae4e64523462f806628ec304c38f1b251446288903c876b2fe43664125824a0e0c05480ab076a28dc1c48a3f148e1824317884914c518be3048033147623348e3874914d6299c31787e1919a0c644528417186e4e3423181c707ae3ebc44580bb0eef1d8460f462f919a00cc51d91c714d61d2453383190c12229420b938d08c616dc1eb8c2310e518260198a3b0c5e298c3f98dd914960cc43048a6b014a020c040807f00be016c055805d101613e424784c7272a3b144018a5f0e2649ac24e8a4f0c1e314404c4749919a0c6434e8401043a) (ReplayFast.packedGroup 6 0xcc763440d800e1032060c033000e0302484c033130d141601980070a0923ee019904e91ef001c8d548f38066001c7d048f18066001c4fa43bf8066001c1df43b78066001c1db48ef800e3dd2048c033000e0242471c033230d23860038ece91bf00cc7f148dd800e00cc4d948d9800e00cc4e248d5800e245245fc033172d22be0038f38906b001c76a47db80663d523c6c0071e811d1e00380331f151cc601980071d391c8e0198f708e3f001c46e46b5800e23522f2c00711b117860038b428afb001c0198b2c8aa3001c01988fa8a8b00cc00388f689f3001c01988e289ef001c01988f0811b001c019808c892b00cc4704441806623ca035c03300d510b601988ee874b00cc5a5428b806632d2130c0331d6d08ae54b8a9517062a6a108c211042b1ad44444211961a2bdc7cd912b0e1507d68ae8f3a83931d9428941838eba1bc462c417594a2089a042c1b10bfd006e2009171010a006a01fc61f007d02f6580865115e902ee010915a807f00fc93e408588d60b148b8403d8c42073c01e8f6a807f0cdc07f8550807b16e461f88af00731a5434c80168063073c9d14007807a00e41c18031030628bc507857d14460cc400389ff0716280c3ae8441012e091c27d8a1f013a13641eb81f519a6289a003c03d000e00c41d28a0e807b00e41c18031141e15f45118a07070e0e2450189ff0eba014c19e8441048e02c446f822a807300c4484803f140600f401c826105f2021450f8031030628bc507857d144602ec3d88a2b0eb2204c6d84085807e280c8188a070062060c5178007010a27fc6938210810b00fc5018039007a097c0fd80072062281c018861b141e15f4511812100aa136c9789142807f1cc4018403b94b21b3a018c57d144600c45078007007e281c1908a03010a28ac0c18a2f00760e0c1c589ff066245cc73b81fb0fd2365450f90e7144d00ee2be8a230062283c003803f140e0c84501803d0072097c0fd8007007e281c5098a0f007200ec1c69173106a4b1201fc183145e283c2be8a230bca00fc4ff8387010a28ac0188183145e283c003857d144600f401c80891416098481882f9092a1fa420f839523220724230403f94260214515857d144600f401f860d1ab207ec1038a1f1aa61ba43914085942602f45038215140602140ba89fe842b060c5178a0f0afa17845114175830628bc50780891da2282a05eca130062283c003857d14460c845018e3d010a27fc30e878c810b00cc01e8039010a00ec4d7803f0c1a0e2c7bd8d5904c213e409582ad0b4605d445f4031942600c42168a33000e060c517860f017a281c738857d144608543268d17192e287c51386e908b508560038039007e179c917848f13fe183427b40bd8516001c307857d144620fc05e8a1f0a8a1fcc45186850bfa17e427087470eea04742be8a230dd208548cc872114161d5c5f54545817a287c145857d144620fc00387db0d1a1a6400b871f267a15145f5825914151f6e003860f0afa288c2fc84e10eea1c7e00380bd143e15f451186e90516183c41f8017267a2fac9748a0a885b0a2c003860f107e283c2be8a23118a2ed434b92bb239222dc2168016817b060c5178a0f0afa288c05e85e59406178604485f3141500c60188a2a817b081c4884031941e00c446680070afa288c30780bd038e1a6436580b70bfa17e48ae8679022e06dc270831708ce12fc08d91ad1de217b205ec28b017a005a145c0070afa288c0cac695270902f62be8a23030628bc5098031141e398c3ad8a03000e183c01c803f2602167c2db80bd0d5e179c24784f4817b001c3078a1f030628bc01e8039007e17e43ed8f3d0bce1934444825f0e0a13d2018c57d14461d4c01880070dd21c7c2598ef303f612540c18a2f141e398c0e3828b00fa08540ca91ad2322281c05e8a0a842b07ec10a821b1225065607b815303290a2e50781c7013a23349cc8da28063001c2be8a230dd21d4c38f85e50bc200c42598ef303f612545098183145e283c01e890d14162e2c503923105160cdc8db8a031ab227fa486c0070afa288c24a8a0f232223344864031941e001c1c1854b140e0e1c1c48a03006227fa489ca07140624461c38f24921b15f451180071de607ec3a984950dd2060c5178a0f1cc645740e38317246211ac5a68a0707062e2c5054909800e15f451188f98dd21d548354183830628245074183800e283c50f8c810cee289c0c18a2b0f3e24220c1ca0f000e19dc465890d11322efc47c8a030afa060c511490d8f3a283c00386771902289c50f8909800e393c482c48f195523e6507803d007223e44ff838b120a281c200825f03f648b2482c38b206123e647c8a07070e40c247cc0070cee187450788cb039e1b4464091dd01fe38fc1cd916b1cc91c8e24787530e45237e37a90fc8e6315f4511875d048e001c5d184db11f22e72003ca0f000e237c50f4007942e001c501857d14461cc4509890389b61d741c98b2f166623e6673892e91bf001c501857d144623461c989848ef30c643ad93328e63181c01c803f1e8d00c62be8a230dd21d6c12380311d4a443c40f40078afa288c003838b070e27fc5038a0f02324e5c7b1809f09c60934502400784a6285c01e803904be07ec3988a07206223444ff8a0f1da2282c3bc8a330afa288c0038beb1f7628ba468c0390076)) (q (ReplayFast.packedGroup 6 0x3a9c6544caf80723f62654c089157932860548b0499330d0c1128acf063223346338b4d1c32005a635c29921553166422855313b92f260bd88fa96c71d8c99d483181ce0f32067c8bd21d210dc06788b5106242aa51bc1d514b11c7e38f8920946b1b842f246ad87ae07ec19886ac929304bc55e8929884a36ea474ca0916051ff657d812f161d1cce24a898d129222241f4463b903e45022e5d30b053d0dde1bb90fc8b43105c2148427114a1fcc8c745918dde16420c4c0790c1e06220dcc1b91e51160618c8463179242fc0d6881e84ff21fc196827e8a23465485544eb946e2d8a23ac4930e0d002e30f85108003002c0008a5288e315644c642d585aa195432889d707490b564ed8aed0cb20e920edc221071e372406b85db10f21cbc6c9822f2591009e576860b01ca176c24783890bb2196c32c834313b63fe41d2891d03b62fa41ab84eb10f62b3c4438491092e11bc2388adf15f60b54013902285ab221412982d524961d543748eb309b6339a16ac72d18da1fe48988c611469076e576860b01ca17644ed85db091e22140fd81db0922125c237847308ea2b7c57d83451bc2222c56791310f3a31843938b050eaa352c92541db81ca182c2ec865b0cb20e247fc842d12ba24a41d2891d0516076c1a888e903b217820edc60b01ca0e242ec865b0cb2176c1a2887f1f92076c16a84a289d70e240728be91af20d5c19385e107c60a2a16ac20d18d605466a68f7a817b276c57680e518b22bec1c4887910fa16fc2e08a251be20d4c1f18151160202f424c82d504061d8454942d583f6276c24784990e4e10b4035879d0f8e17944b98aff03ae1e043c2858120a5054657680e5071221f41a981fb144a0f8c6f885c10b7e21e44ed8c5915f6181c81a80bd04060e94216848f0b962a4c2f2888903aa1e74393875715fa1ccc39784eb02a21ff205ec38915da0394303888513b6176c2ef887910fa16fc2e08a250cb2196c1a9888707c618ec101842d152617940eb8c99017a2bb432c865b13b601ac4b983a5127e2a4c442863b01122af416a85a10a4e1e148988c61160a105442387f90be6492a64cc0e507120d4c0fd89db18b22bec273812100ae4e0262cc607093a176c6b4865b000d314634b8dd698930e2c77e42e3839e0e441f5841f08ca23341714c43870a02445544c3f811a250a61bc75f0972186c2dc8c350a36087c02a4c358c3645747af4c33873e3872618c38d0b6e16cc9cc938c8c87190c6ce4c29863237aa14ac8cd0ec20c6414a90be9847087c7b24c0b955e03945404c07853248020a1c1c5022a050a5ffc0170b661a5497f401f803e04422eec02d00521772529ca5309452ff671090aa97f728541e84bf5a05e260a5f7c06b25952f1e1f0873097831e2c7c44bb9a15e2a3a13fc87f0efe1e0419585250a3e09fc4d749398bca24e25d3c22f26f92e960af83ce938308fc4e04b9d91de1c2a5cbc427273e4e644138e52971712843854b738b4a2da6035897c8e2b1c544414b4b837630225a4c68911512d0e0f38250866b131c60b406d866a01b249bc9370af9039e0c281b081bf037c07389ae908335dc4208c94967b13746d94b3987260cf412392028a2312e42888d4296670e5c088837c965f13642d88518965b10b4470887e84f31e7c780427784ee0b0413c4b298dd635ba336c1190c421d9470a866d16520714592c4d7002d0e6e567839b159e4e4c01e8ace94d74a642d985b721ba005a533c07b062e0a4c8a892b294c71ffc2be4a5f86663eb252dd03917f637f252cc551174a08e23f6cc71097602620d7c1af03a21fb44674a579db2335a529c06b12c129460dd911c949f392c9774a4b81f20474854499f92da0a2a3e2c441133e1f12523c79f15a11ebe168891083fb1d8c7b381fd17b21eba521c6eb210129061098b8882e30cc40b84a3f812a17aa51dc401203128de2598340928f251c2be439d81fe0e7411083689467193479d4a2f8bfa469478b437181f20dc406a4a2d80ee45941608b7e8c27241c216454b81fe0e44309854a94571d841c793628b9f3c648a1443b8876173a4d8c60f1361289e11f8c98944708bc39e4a1f82021a04712807c9437151466a4a1781f2220a0b0c1610e49284e623881f223e005a507c75f1ec9282e07c837c940f1be43cc4005800a1fe46a388a2800b33bc5038bb3034e13e44b9857d0ff231b4938888b111205fc154854d0c4a0e940028526940f1fe442382d119b5280e3fc89ffa03a211a4fbc7f31d264b9a4fac09f07264e6461a49c58672271400b48bb84420e3c45d90908293084c0a449eda11a26924f2c2b313bb05fc39149c5886648220c5d26f03161e3a4e0c29b194126de08885fc9367377457849af8bc20a2a4cdc49d170e1c1c15a8912932b15141454355a2ba011c03e403380660d524c6c0331e55001e003803326f5261e019925485f7001c01982fa85ab00cc16a474580661d124c2c03320f9260e003803320ed1ff600380330ff9254e003803312a523b6019800711d925c6003803312e101c601980708207001c0198102814700cc05149698066266a101c033000e080a12ac007006609524b3c0070066310a4abc00700663d820b7c03302dd24be01980071a39245e0198ce0922b001c0198994922700cc99f431b80660c6a007c007001d24460198b48921b) (ReplayFast.packedGroup 6 0x1e433d88990faa389c57f43b59196105c5df84450cf60ed2146d0a5160a105c146939888a319ec2b58898889310846de442f9c4e232c224428d919616cc2d68b01177e158210dc03f15521144173844304360a34212842f157a005c2d98b010b420e14581428d960a086c3488b010d5a0b9c20b828c8d230b9c01f869115511ab610d859f08860b9c228803f15520b8c348c5b310d6219400b9129084632a458142e395f60be4580884b10921e743d887f920ba2c0c57e88990de21e5415c8d9c8437110c228803f04362c041718afb0b422c0c3d885cd883e1a422d0c897238222522b0ce27089302fc57f42e391d2086c580803f15520b8c212838515790b8e10d8b0105ce105c582828d97662bf4374828d17663a4c57e428d914a38b482e421b84360b9c855913f1609086e227844908a200fc55486cf0d9a1b0c58180890307107c55e41798f222c1201fc2e31602233401f91c7160904b636b8afb1976276c57f873b0e72334c2e690e6807f0b8c58088cd0ac230c401f83190d5a4a6443a87e10eb627441468afd082e07345cc8d9515fd00fe2b0803f071a04b45038afb1e0a168457e8aed030629ec54980330662276c10d8a4b15be390c854846d009605e40fd810b04be4c2461e812b0466036c0cd871f0381281e2b082e3140d16862b082e30b422bec503ca0704362b7a503c03f15da060c0968a7b1526276c24e81791352176c737804f01b627964ba897711de0e9464a82b50e1516860968a7b15260e3419882e316021d4c3748c7303f6168456f8ba71ab11686374838d0b4236bc9c649d186320e6423146ad87321ab247bc2b3055e39d23f0c3d7235a222c2db879d2531173664a89e4896b07346ca42e385c62cd455e42e38ac21734582803305c62bf441f84b5114a229c3f9905d0fc2086c56f88f723d210f4549803f14f6012c70581a491ef1bc4213939923e6429c674939f14091f862e68b050ac20b8c57e8bf5096b0e3419889db082e106c8f4925b179a00fc576831b0aea4902171c5610b9a2c145c18bb315f60cc41c682e3096a2af2171c56107d6371415582e3007e1ece08283c48f23231485189d1209620bc00b45cd8ac2318457f87a1118a0cc41c6842b25a237d22b0cb030d3a2c0c50482c1919625645c68a3b059231f210dc89f06620e341608afd0ac22cd410d8abd16022ecc25ac4190969158630a842727320b9601c913c843730c444f82c115fa0e341988379179a2cd49c6822f023e2af403d8f3305ca2bfc10d8b991a62300420d858311e50b9603c8faf0f9648ec94c853105ca005a25acbb30ff2105c20d88a306f20d56479822f224d0b061c683310c2a47d426d8b310bfe00e45cb925a843740bc4078b0123ea2bf20bcc183043605e42158b0482f3105c025803302f20694453421b871a0cc41bc8bcd045e042c6ac8f7b03f6035c2e68cb306d905e602585c10b7e21f401989db082e107c5f988a5157a0c6c7fb8f8d0aa223dc2f28e7503aa3122096d167272500fe1c683311cee2a4c01f8f7305560d9453d805501ae07ec09692970b9e01f404a8e5115f62024160821b02f22b7c25585e70c9a345c5808c3125324b8471b938c82f30e34019860d00963564873822f15fe1bdc0bc421b871a00cc302861b21ce2b7c57f804b1ab21bdc11781798252042c1bf93990a761e62096c60f0cea0e341988e77073607a410d8afb01662bfc33a807b06aa179c2b08a06807f0e3454983d707fa46b41f5915d157a00fc53d81f501ae183c2f384b515be18342a3860f0b8e00cc4ed804b025a06fc05b8b011ff622340bc8722807f0ff48ae91ad039e03fc30e8cb10bd212d471e4033870632d40198aed159e00fc549838b14f602b60e780ff0c3a43d48b9833119620aac16380ad1c7a46b48ae8d9b0b6a47e201fccb500662bb4567838313b60cc404c8547007e222444583d713ba0acc1b283df04422af457d8b850be62bf201fc03f160232d40198aed159e1ec43d08afb0fda2bfa01fccb500662bb45678383119a1a3c582803f14f60e2c549833118620c64515809915f61ab405988730f962bfa0edc331013219d461888cd134e1b1c0ed84450b0e0e6e5ed8a3e86c30d842f541db8662026418c84632732011c3c8403f839e187405b8cb1235a0a3401f8e3c8067171c65a838306622b3c0c1803315f60e6c090838b152608848cd8365193a2bf425b83d718362c0458287f91bc2076c57f848f18e10e6e5678cb5070629ec1cd8d9327250e6e65a9167159d0c6e81785450635060e303860b15be459c53d4033959e313c55e8cb507360e2c0c18b01119a30c48e38b0515260c644668c4f157a32d41a1838313b61ab46ec887510e62b7c3ad879d135200cc57e46ad8fe61f820c1ca930dfa0d0c4ed883f0f62345c32c865b1ff600cc8e88afd245647a448984290f663c3c0c18ade87372b3c65a8a7b19aa0e6c58087b111161ab4787916715bd335653d8cd71969313e65a8cd5189e2bec6e28ace989f32d466a83a306860e0c4ed8acf07d6107c2f98afd19b22c044668c4e99b31b541f387b11a2e27a4445865b056623ea66bc3831b253356549838b14f60b8c5674cbd8daa20344764cb5996a2aa21a5c7090696222a253c68521562c1445188a70fe6105c9b58b0120ba1fe42538afc996b0e2453d8acf0706)))) (q (q (ReplayFast.packedGroup 6 0x1a140448abd084611f4366864d111a0f5c1f283e30e66119c260854710ae0c5c64c8720804700fc554818300462c040608b03076a10bc14a82d515fe1f1c3758089157a13046178793142a017c1e7834116561c9216ac2d5086e2bf40c1802316020ed421782951526030458188cd007e2aa40448abd094e2c1445b938925f21af463344a7900e1b744068b991a6211660d38952886f060c0118b01076a10bc14a80c11606233401f8aa90ea6398c436886f0b6e0c5c03e8089157a05545fd8ef285ab0304581818300462c0446683b5085e1fa40e6846710ca0c443ce82d5111110be0608b0315f610bc56f8437025b04b457f4437807e2aa40608b030306008c5808afb085e022455e83b50066233421b8c2f08b20a6414985b30b6e168222ccc2f09822bec436887305f20c64549876b040e0974378822f0f26017c1e78341090e1d4221bc03f1552060c0118b0101822c0c2178adf076a315446689db0f3a36544458889039a119c18c8a93040e419478789dc885f0ed40118b0101822c0c01988cd030600fc55489db0b723764549820701124ac455e8aff0982419462a842f086e119c17c825d08b21e7471987091dd2222443d8fc913b9116611784c1185e0ce41e2805f0f261bdc5f88380886f008c5808dd90b7223340c181cd038e365400b88730efa4e1c22f807d04a214c4715888106f110be466831118ce12d494c43b581822c0c0118b01007e2aa41da85b7232232a21dac3d7076a1e740608de8876b0f5c0118b0101822c0c466887308b20c4444682d58c9a00e436640c18182282457d40c18306008c580821b119a0b541da80c10d7a219423343b585aa008c58088cd030600fc554864311321e743e48c0315fe073436b846706323efc54942d580462c04466803f15520f5c1f88bbf157a16dc3ef887306322edc549421b919a086c5df867b0b6e1f7c366845910e5086e46680370182300c4328dde818316dc4669129251a21ac76f4037919a190c44c86a51805008e01f8aa9107e008c58188cb05aa2bfc01b83a307e228248518afb160a1b5c3cf905d0e1233044518201041210bc8598b7705b225c201bc0c100462c0c4658037007e2aa41c1838707122a4c53d81cf051a453410d40c185aa2bfc0118b03007e2aa40608a9314122d7c57d40c1872600fc5548abd064a0b5457f80231606232c41f818313b6051c2a3867b076a417421b8afb0182293445183d707b20f6c2bc87310ac110de01188e881832bfc57d86d70f3e33041a88709091e03047ee8aec876b008c5818183028e19ec465803f15522c149c4889320320c342b783d706a211a47ee81cf12f50b5601189591605008e01f8aa913b60b540118b0518862af421b8ff9076910de01983e5111619c43ce87b115da2bec2758bca8047008c16a43b585aa060c01f89db18862af472683b50f3a1ec457d86eb0f261e5421b84a680bf0a6414984b1002e14c487d805e894f276c3db828b131225141d284a701161a2c17044a78afa10745f944518c2e29ea21bc2990526065c00b853121f6017c31f43b591120b8c3fc92a115f90b8e4ed88a3114a10dc4ff83b485ab20fc01f8aa913b62bfc3d082d520ba3fe46f08c971c4e33bc1f282e305b20ed421bc55310890ed61d288d510890b8e3c087830dc615342bf899f0a4d0b560c18b05118a22ca0acc127021617f201bc83f0b3e0b8c5818037160a114401f82e3160600dc58289db18862af41da85cd0d7620fc0c1843711160f5c0ac86f105aa129c04e8b310b750b562b58c2082b3167c01f8aa905c62c0c01b8b050306276c6218abd076a173421b884b05f2211440087ff11160f941eb88890de239347fc86bb107e01e416a85af0b12162c56f8a310c7e25340ac8a7b1d421a4605e802685ab01e42dd82d5002e0a6412782f685ab065c2be8b3f05a91736582859f15fa2e0c3fc8afb108a1e743d08aff0dd61e4c3ca85890abe0a4c8a991910b4301f400b815507890ed61718037160a2c0c2cf883f076a114657f905d0f4221121dac3b515fa00dc58282e3160600fc4ed8c43157a060c378843711160f5c22881cd038e129c2d6856b2569129e03e8a19052616242a0816907a111461718b0311160f5c2cf818308ce0be442544378de220fc3ce87b10f262bec2c4855f167633342dd43b5806e2c141718b03007e276c6218abd0b3e060c5c187f915f62114424879d0f420be457f86eb0f261e542af82932322377c03e403785c62c0c01f8aa9118a00dc21b8abc85c7232c2cf883f030600fc55483b515263434582916f07e20ce4504845115f60b8c5af846715fe07348d4807c876b0ed44658183007e0e4c0a385b500ae16849c484a7160916861c9814700f60c341218a09136a09c20a3c8cb177e280423181cd028d129e465859f107e060c03d85ad0ad6157c228801707e2071c8df846920ba3b721dac8cb107e060c01f8aa9072a073c606846514021a6c1f885ad160a2af45f5830d23790a36465867d1b3a19ec2018d868437073c25386cc830700fc554828d1606086c0c18b010b6611246544183a14a2c141468182843742941468b0504362c040c1cb03007e276c621818284370a34581821b007e4a643ce85cc851b4294582821b082e0a341da8b012532190c6018bf90d490ed614690a5160a105c1da842e8ac3) (q (ReplayFast.packedGroup 6 0x1be45ac440784a60e845b64371867235bc5ad86f50de61e3c08e91df070104e608c83391d7e180c2708da11d5a0e046d3813906e2057c73540a5880e12ec052455f993a09aa2a6c8791ffd149e0fd8d388a1b2c942fc44eb8dda3d1225ac3290bc900be3788247214e4e64058802f01f2047c8f88eea8967330c00344b185ba254a251c3eb06660dac1b38399044d11461c6833106f110de6728c6b1bad10be0c2801c8807248c00b43cf84421ba46a087570e4215bc8d342e9906a21fc19489571142176a171c33325490b4e3078f6c82f31ba46b741338c1a31a2096c60f0735041e2fa848a81cf123c4dc407fa5ea01fc85440c18ec6308a03fc0f3012a0e8203ac77b147d00fe14c86eb16a5008e0118ace804f0ce485b80e707a9008e01f8b050046372c013403f8d2e009e0608b0100ea2bf40138b0500461fcc01f8aa900fe2bec08380bd18c22bfa05ed07116be1e7c660877f108e38bc207850d20a501fe0138b05007e2aa45048b030112252203ac179004f00fc1718b03025a100c16980751da2009a019c3950672484a013c03f1552008c0608b0100661e8457f87b115f61bac20183cf0f6e1ee44ed8a7b017a01fc1eb9191111a04cc576904710fa009a099c5c709761c8c39281fb028102f657d86eb004600fc554864d0d82347c05e915d05264b8c1e885951676219a03ac03f1552008c0608b0105c62c0c09687a115fe1ec457d86eb08060f3c3db87b905a604cc32680751a3e02f48ae86790cea0a4c97183d121ae165459d8169194a3be404d81c7239a2d3205eca7b13b62bb44bd860b0bb216fc05e85df0ce2294a03ac1330c9a00fc01180c116020b8c581812d0f422bfc3d88afb08060f3c16981cf19661bac233846505d20e7c03a91cd25c6165459d8ef8826700fc01180c116020b8c581812d0f422bfc20183cf05a604cc03f81cf0d961b3423384650c42163c1cf85bb00f601d203fc03f1552008c0608b0100661e8457f87b115f6100c1e787b70f72276c53d807f15da25ec30580270d2219c42df8a2500d6221c4b084a30bbd01fe01f807f15510f3e20b84491766209c57e407f8dd6130421783cf0966435c1a0829300fd0f3e39285ef03f6035c7d3835306460f3a217c079097617bc3c58fa7019a0f3a099c03f00461fcc06082e316062c0409687b115f61e8457f86eb08060b4c554919107de229420b842f15be10dc2cf858f0abe159c42487991fae0be41e18017038e1b2c23481bd02663c5c53d85ef0d2110de1718b03007e0304580812d0f622bec3d08aff0dd6100c8c8842f15be2aa41eb888d0f6e1ee401982d313b61b340e78a7b0d22171c25d87230e4a07ec6fc442f8b6a31e2201cca915510b8e16988cb1126232c1698d9d08062252169c79d025a2c0c0608b0100461fcc01f8aa905c607343ea8bd915fe2bec5af8cef1c4e3cdc4238d47034e0b4c61f841485c71e740968b031196030458080230fe60b8c366859f10890b8e46580c1160219f46ce87d5124a2bfc16ac4171c4d04b60608b0100461fcc01f8aa911123fe444583e505c50306011803f1552276c46680c10f3a213c1468b03025a193416a86cd0d4a071c6ca87e9103e2bfc57d8d8311161c2457e8d231e6e26e44ee834520150b56011868505aa2c1441190aa85ab3114011428d909e214446687df18062efc33e81cd08ce1b340ddc2f50376166c00b412d993e0306146864d025a2c0c0608adf08f216e4466803f1552022455e842f05aa457418b83ed111221dc3af8a670e7510be0608adf0b72008c3f98c5d0c424e0c34288a316090b565768a93070e16e453d805512f6328c30585df10fa123c5f486150a36081c3af8afa851b04b4581803f1552022455e80c115be16e446680230fe618546e78ca0825b00fc55480c115be11e454985b9119a04b444c91f907ae0fc453d8bd3157a257c576412d81822b7c23c8a930b72233432686771b3a2bb4201831710ee1d7c57d803f1552081c1c3915519464dc453d40c1807e2aa40608afb025a2c0c21b8afd0daa0a34549820705aa19dc5c38aec85ab00fc55480c115f60a345498207025a2c0c22888cd11320f5c1f88d1b15790a36060812d1606114457d88cd007e2aa4146889907ae0fc455e82d5064a4dac1a880d7219e25ea146c03f1552193433b828d15da41a453d42d5818204b4581845115f62334011803f15524e6440b859b15fe10bc44c844505a91146466803f15520e1c1c48a9314f64dac0e7828d2732485416a4437804600fc554881f086e0e1c1c48a9314f610a49b544378046204c57f80c1025a2c0c57d88cd007e2aa42178899251a0f5c1f885b7157a46ec7768a92885f276c32686771b3a2bb41528607093a41e466783be85ab2334700928c825b2bec01187f305aa2c14451842f15fa204c096442f914a069c36a8a3d101a23ca16ac0231036205457e82d515fd030606088e8876b0c643bb40c181822bfc46680230fe600fc55489db05aa2bf440d87531cc62c140cb81c711461a140448ff3157a11f436686cf10ee193418c831711122234549915d0f5a0f9457683a5123a07040ad845085ab1b7401187f3007e2aa40448abd17c21cb42658ca11146229414ac1a703070b7447940c18dfa233441f80230fe600fc55489db0ee23c4c40a86eb1f5e2c0c58281c71146) (ReplayFast.packedGroup 6 0x118c0f8932c8d2343fc4d286909083026c348833a86d70fdc85d8be5020a0d9c1b5838f101120f64648e6890771a4c29f8016836b06d40b548398dea1bcc07948318dea4ba2402c8e10859041e197879d059a041c67b88049047036c3c04805a5461a5c5e14107865e0b344028107100a4a8c6308b9515a120163ce8cf688072b5c5238ad4820f42ac201832f059a0cc49518b0d163e2c54083809d100a2bdc36a8fb911061bdc08e860318b6131c57488410e5920167dc8776820f42ac21d80171172047c0834511917a14423eec01915e9100e16683310fba100c607843a8fbb1f7445588ad0876138c3efd39f0c051f76166833108072ff44f888b92292100a35ecb5d15091ade46086bc8a23144445a459f899a25944b586b5046e13e2166c59f15450a8e36e88051751087e3b08315107621bc151821f05990a8e17782a28017002c61b8c350fba283a2cfc7910d2e31843478d2f15661adc4628eff15621a6c44488450c9a19442cf8e45221118ee1a18389198a02245424507981218ea261c7590662206c1be837923060dcc0db86e90de6421400b8c4d06ce10c428384c30fbe499a40dc6f5049a4df23f7c8470aaa2122261c38f11ae130c283916b00fa1fbc20484fa8a1b185401c850c85e33d8c178843c8b772a8c2dd8e8307122b4c53a84871fb204646578ad50d0a1a5c90e8adb082e47fa20ac6630b190c1620a830480c7019403147e18fc220ca2fac6f70be91f4e1c687d280070c9c001445b8dd6116a061c87d018516063ad8580902b21ec7e44683a29626c221ac5bd2289017e2b0805e86e70dbc1b940058f420012067c435019d192603b929e8c47188c341401d8c4600720b4c62302d11506311854082d7188c0b540238c92008a322c64500451a7e994802282cb059401145398a72008a335c66b004519be33780228c7b18f4011415d82ba008a0b1c163004514ce29980228d271a4c011468d8d1a008a334c6690045199e33380228ccb199401146638cc6008a29ec53d004514fe34f80228a5f14bc01145378a7e008a038c5370045018e03180708fc31bd441c416f978a05ba276c4ed12dd161600685848fa70cc49684003800625a22c0c3990b011ee61ef8bc683b70e640ed41e3919a078a3d6c60b261115ee463857a827f186c09f43778ec24cc21b9c37306ed04ce1c5813281bf00a406f479781f22cca3c7c75f11751b0e1c88c84863b231418e46c18d821b0a101c02b04051e0e465912e8f0300b44ab477b8056244a007c02d001d1dde01c92c0829f109c0a7433f867e2702019d3990065033e82180ce8ea31bdc59e47438eb22cba399c75d16710a861c782a08e331bcc77546ff867242da371c38d0e311a8e1c78db88c971bbc3e9404191960102323c6f1214d19061c78d448c6f0e646df43978de240020ddc397037514b633f852c8c6322f4686461f8dea494a27ec48109f906b60d690588b770e0c7418aa3071206ec53a4503903e140a0ddc11903750a7e8bc8b4b053d1636320802286ff191c0114277867a1d748da827724c628720ddc247236a0dfc44080f909c23bac0dd8602863f192c0114277848e0cf47de8277063e36a22c5c7650ec6448a243c1191fb24ddc01c824323620a7c17682f5110203e4243879a8a071d6c6098881229d002e00584b90c3e38c43f4442f8b3243dc41e82f507010ae6301858b0a06139214fc119072e0df2135c6ed0dde04720fbc6a3163d07ce07385e6818718c431b81a1018506c604a8a3f184e17b20c5c8c1102a1bfa097cb1b161a2c7c57b912b1981027e19c93471139009e09a8435067204bc0c5809b004e0e0443482eb049e0f341ea8cdf030a05a2013c18b013e10d4097802705de31420c5c339025e10d40c581b10e6607dc44141ef9b061e0454c8b091f7e2aba0d8d209036220c20c5c135086a0ce409783810316091c11f92090152337466f85bb02d1041e58681071629062e19c84350702220c0f982510e8642ac6eb4135886a0ce486c8381026a07c467282eb03164a94128418ba1b20ce421a8381026a07c467282eb1bee0a7c03d80770572062c3718c1083170ce421a83810ea209ac99886ed0316005c4108dd70b1a21c209ac339086a43641c0813503de0bac1e19208826b02a419c843507aa43641c0842f026a1b8e1238cdd0dc6383400b442f8152436419c843507aa0e04097877b085e1ddc04f89f104a11dee19c8cdd12462d823bbc339086a0e0487b8c508ea3094440d93610ea6375c2cb8e03230106c6904829f00ee06c2399d24d085f0f3421783d48e3f0d045d241078fe6041a02fc79500be1e4a371d0ab1171059e14c843102cd1af640d86fe8d5b182c2eb85d901c6255a242c68526422b6a0f6c5ed06d612140f6811c8987091c19e86e926f90c266b78339098603540af801708620dec1c0921f049e0bac85b8309209a17f2184c0170c1e3cec18490ef0741130e19c81f309860e0234dc12f00451a460f4934a850724dc1414571951a31bc56a408585260f341e8888106824b8c5a084870109011e2b880468beb1e4c59585351c6201f22e6c5710ac61e5a2ddc077030a2d1a2d0d1eb2631166e19c8e471f6e04721dec3bd01a9147e292851f135d16563cc87950b2a42da166c3150599163e49a896d0506414c3c1458986620df452e90a88ac3))) (q (q (ReplayFast.packedGroup 6 0x12143fb8607066e389c67e82e3082e1e7485d827d24e22b4a242c075159911fe03a931315ae102619980751c4e105c1bcc43d06d50dbe5098bd8866f36744b78223268902966778e270fee351c0d380a485ef15cc0828eae85db0b5c49a828a85d703e45e5429f864e12d2124c52108fd08666b786f5043108b62fc85fd09c220c408842199ade0dc43798431086604748f3860283f301c401181d1959e058c7d740f383a21f540c78d1880eb0bdc307857b0cee433c30787750bce01d459386330232120400b80f901e609249a382ed045a403402e9249043207e2116c075023219dc30785e7164e120407c87750c66005c86780f304924d1c75f829f045a0cdc56d422d92a21dbc41c92ec80eb433c33b860f0bce1dd403a9147045a40347ac871501f21b245e5868500721a5417592bd15b50cee552860d14e10bae374824f133e0e841be83790bee164a116d0cf0c1e1dd48a380750cee179c17587a701f612ac00b833b0d0a2b6c19b8f17023a01dc11692bc86774bec2fc422d89b6187c37a822d19d10cde5d18cad0bf90bae867860f0eea451c33b85e70e2a1b24342803915b61f8c45187f31fd64af41758b5b0e3203e217bc8bd10b50a0e34682059fda16320e8cda5178102961418b7680eb01d4772867f245e01d40e880a483db07643bd41d19dca22f467b856b0d0506d63d58204814b278403a8ee50cfe0294204860f036a179c3ba848f0ace074494e86c90d0a1f8a03ac677140227642f7807503d90a260118ee30c8907b633b861b0bd501d608085ef0a5a01f4308867714ae3f6c03a84ab042e0cdc1b287e10eea1e9c00b8249051207e40f6889b058a0bdc1b784850bf90a3e1479103067600722f7c6770bdd280673d8a28840b081438447e39e12228a38ac5671d1517be198889b0e2a32aa184c539140106d61988a4f219d058619886111c8e4d94690811d09ae0c2406a81b50bf9029677283f70fc612ec05281610bdd12be1cd807c8397072c2fe41ed8c222e8c83781ec85cf0cc410982e682d701e41988a410bde12bc08e922101aa3a6c0b5443f866236a48da906f0eba0dca173c23f0b0e0df413881b705ce10fa592c1cf0c3a02da3fdc6d50ff62ea2582d35d16392c0e60585da960316f48024593a5d646ba14dc893112e0b2c2c6864516de35d20c0c5b300420d0471a8b79053606041f785931d921b3257fc0211c6a2de403c854095fb1d849a74afb839a113c8ed446b8cca22e48d683170f9a095c235427384e209cc3b2805695db0cdc8cf809495bf220437c86f721251fb61108f5b0fd92b3e0ae8abd1c6a059255ec5370dee1e4a554c7bd04121c2230cc6f51ab5078e3ad831926d644dc0f1881f11621a647ab40c196c603021e9c8810dee05941e940538c32014c8868dfe94bb232c52e91ed23f216d45df463d85264b8c224863d1f2127c63748d36936f185c01c89f1136d2a4e18983ed0526396a507c53d0c92283a53dc08b0d15299e12c86f10ac21e4c29e853700e2112400b91910e3d298e4008a6293831bc441389c094bb232c6f5889906263672529c793260a01c403e46219196199c44c401f8c42007a4dac7070e1a1b6c159877a880b0c6460188c908090c0640083008027232c3ea80131866320c18680388fd7073c3f388cb14a61fac2b589b492230abc48883051976126c49f86db25fa1c3200fc61900a637fc52e8145002e007c0c78dcc94bb045c6ff4a5386260b2c6f54a478a7a1632310c0530ec616bc3108e0f1cfa3792202c405186528fe3748c46943b01f4509c15d0c89283e45c8a078a7a280629f858c93ff0fb41f78f6c93e3185c7f449db90762716038858c803f29a400f49c18a7a1e4a4dac8cb1b3a1b424d8d36719dd26be58987a116290e1e1a1838722d1030647c80c0870b2c641c28ac28b23009c56341fd990e2c82060c6110b223c6c3b1906b0dda4bd42fe8685263207f42c88f1b0ec641ac37692f509723f6c32680c1176a3102060c4b91fb61e74060915c933f3a4c975804492f316942f289789313194c2eb497b8cce1632434c61510d125be3268ce30ccd25a692d924106f5257e110838f259121a63b188690bfe09ac6e3811c92af3f64005860f1e761dd47ac85f9228e13942d986c8929b1a54005860f1e76179c7ac89511f664c424a4c1650c8924e600b881f1f5524de0ef8d5f18012496822840c924701ec03b862292271ba43a98a1291d313944a884eb0bda088c3c54169801619e433a85cf0c1e17f480887751e2e05a47e648bb919a21dc70c86c5116922e6332866900f922d69cc8466876b23341da48b386220bcc43941698ea6398a065c169019522b633286692716233470c887708923b7a455c5b30a7e1b323c3c1630d2619120eec8790b8216fc2c6851d0f0e0b5c0ee89389143199c67e415f82be06f244ec5b91a7522563b088cd0632071c60f8b4c80ff03e403f488f9a1e4c347604563872242243614543863e19142b1854287ab0d0400b8c8b26160f521e8ca0d0d26284a1bbc24716d50bbe3b08877264a21bc17a82ef07a20f340ae8881191a0dda427c3391ade49bc42789a5138a20ec96a831f09ae024a438c26b21c521a63778d8c85070b6414143d582ca0f52432c4eb0129215e6bd888f1495214628e858c909f0594376888283e3107c1e687411996) (ReplayFast.packedGroup 6 0x1b430a82eb20aa2b6c9738e6d15a6060c45142eb81a6185400c8331254a2b5c56d92e715a6228c56a81838d0a3e8a008c06d0032034c03a87630022060c3e786eb05d63cd443483792132134c26b8d990a81060e37e837703062b6a1e1c68d1fb1060e2738ad315ae4b9c5d988a315aa069c34286dd1fb21cbc40683c303050dae30a875509b61ba47c2406d80322ca41b5801906724a940368adb06720f1c5698bb3082e0f64117854887b3336c56a43c7a5ce0ce458c8a9b1626295445284c7082e4ddc203406d86d60064069861507620ce495284e715b60fdc1a183a300ea4b9c1e38ad31766228c20b8685087a2f94082806d179e384c2fe43c7a5ce2c6457a8a9b162616f445186850d0e1a245cd8937100e295404684f911ea25ac4dd436b8032034c30a83b106724a9437e84e700ea0dac1e083c387862be458e8b1703fa2ad454385bd0dba40146518b9b0e5a193c193832908de003a1e1d2e715ae273c5668ad515a62a8c53a85bd0dba2ecc8028b9b11461efc0d3872d065211bc2cf43c1867245e42188cae87631a341c8cd6f04d617f21bcc89b265e1c82008c7631b92088484f818f11222f64008436b87ee427a183c29f1735018e545848714e5006656b80d30032185403a89cf159a2b6c568813115a60c1c36a8c191b56018c263836b156e40bc95e88a5101a1a1420d85fb11e6028c08c806714ea182c1fd436b87460f043df88a511460d6e0d384b0867b1a342fc42f79f720472098c13105ee20a401c42f7826218ac70841318de2136c7d5813085c7249414542c98de21d74123833d26f90aee3f7857a814715f42a283a50146127c4dc41df83be08e200cc0d300ea006405ec0bd15b5089e26d8226851f10344ba4227878e04c601c8b30817b2b445668f0915aa2b5c2018ab709ce389c817841b0575006656d840300ea034c09882270746139c56b828f04a64b9c6c18019017a2c245888aaf0e12122c100840f0e0e30647178497099a08e4499896a817b360c56892e715a62a8c05e85bd01490aee4228cc1180a127c50d4227844e100c147d2690ae22a8a113c4db0c2a187c3ae8fe9023a17fa098c0d30c2a01d419983f70262089c3ce8cfd11420a3c1fc422780ea034c09892e70576360c273807508122bcc5848b110e0e211460c8e2f093e2662098c3f706660b8c6d28227211e0d9417b813118a5089e1718da507ee0ccc34882c9108201f485e85b50ade0dbc6da801d0eba089a15dc3f70666034c30a82bb0f3a33f445083f905c60a3e358828f1ade17e424486fa85772c2c58c86d701a601d415d883325ce2c4c1ad843108661dfc52a8039002e147426385af0b390d6e19983788577034c15d82e399fa0fe43588b308577369415d8b0b0a4e2c6215dc3f7066601d4847836507220bda052cba11e6e02920eccced1d2a0764052401980322bca0f4c87f13562e1a09cc5a30ab6212a069cadb05c601d44e78acd1596181c0698139082e07a486a8ab70576228c1758bab06b61db42438a750abe2a8c1fd832507b2411a1adc417008a2fac6bd8aa285772adc37587f3060e3a4c5f58bcf154507a61718acb1652034a09cc6eb0f9e01d445287f3060e1e4c3ca92cf1f2e0aec0f48d9d06b63e72069c075159a2b5c30389cf15a212741d88139156e40bc20d836b1146034c2b585bd0d0e39bc2a284ab0e61034e55b841b205e23cc06987fb15a50dae20d8ad700ea2b348178417093a181c4e783070ffe1514069856b0b7a262439889850f6a2a8c8f48a8c82732b441d8841700ea2b3456b849d07460ce48d48d9d06d62a8c29088a307861a140d3895305ba12d46d585bd15a6401409c45218672105c03a8acd0fe60c1c378852116a616f414c9005007204e609c8a748957028c42382ad1e1d0ec603a8acd15ae127430389cf114a2fcc4538307100212ac55b80d30ad616f434490b11cde1514313828b014626143da8c951e1e26d443d82a7076112ae03a8acd15ae229c34288a510020c1c5f9849d0c0e273c25581390b7a1a2453a8f271cde15f42a280db0acd157e198838f0442157a175c36f0a6e0baa069c68d0cce0dbc3228fb916b614dc069436b86720fdc1b586ab1451159e051856686b74a944f8835b044915ee5b988488957199c378857b109a12aa2bdc829104e005c0b1837f00e21e248c6456b8b7a127c80f45678f1a3252290c84d067212ac349853f002e0a642188b52896b1a34255c66712f601c429b918b00fa25240ae8bdc8787228c60285831aed0f06346866706de1914038815d231628a2171cad515b60b8c1e083c315ad0dde37487571d26011417a837688ff14741b743c395961fdc03a89cf159a2adc30387a31c4e228c8178417034e0f0c5f58a8d15461e9421e833114ea0fec47992a505462b4a1fdc5bd0d0e1cc43298d2a8787069c20b8253008a2b4c36e937317c223cc52c85bd06562e6a1e0c07515ae2b2c5688cb915990dbe346897a85c72b541718ada851f226c6ce867d051d0b8e56b82e300ea33bc342836f19de1a1c71381a70fee0e8c0bc895315a60b745f0436f8cce0dbc44d858d0c8a462c1fd83c107864b3c0b1852f0a664a9400b89490dde192c3b69286866f131c93642e380ea4c4c03a83a315ae0b8c99b801980322bbc55386d70e12082410080a485c72b5c23f8adb1596)) (q (ReplayFast.packedGroup 6 0x29655f8aa115864a4c55d85c9014901d60078a0900e903ee0cc87db168901d6007895900e9023e5388a890ba62a9203ac0f3001e232c03a8af916422c3c58e86d7011e07f407d8ab5031a16f423f90b281f71e7c00785270d39023e03a8b0f163a1b5c0798af9001e232c07d8ab5031a16f494e868d166206ca03ac0f3011e2bbc5858f0b161203ec55580751b062c1c3968d010b0617c471382dd034e254c46988f280eb023c07d8aab16162c2478580f315de003c4658e2719de103420b868706f2040c03a8393016248840a3888109c23a1a081ccef1c4e069c4ef83a30be63b444a98a9514fa407416e87a518920aea07dc0fb001d023e079800f1196023c0ee8265055a360c48081030b7a0baa081d2e7001e09fc5578b111d12122c561822f083e0ce47688c8918162a0454c85d902063422156c00f03ba099415685bd06de199c34684071fb22cc44f38aaf15862a04572838909650ab600788cb04fe2abc156856b05822b945d083f7057a0d22160c49d1e4e2c0c06b81cf072a04640dd813a855b1a347ec8b31054f302c7938ae484ff1fdc6768cc125ca389c6778b771d2a075c16c82a7075e25c2132caf325ae09fc1568a4d25ca389c6778abb0af218b40d3841911e50776007843922661a741c680d703f633b457985bd12de3c9c20091dd15ca360c6d282651ca2459c2b9408f81e6003c46589eb15ea2c6436b848325ce12145588489058221f42de85bf20f2199c3468ccf1e6e20d493980df011e3e7c0ee448987120e1c54181cf229a32ba242c00f22661a7406b81fb0909120e58c86d715ea27ac442848915620b042de868d1fb22cc45418ae701ca333c79b8d6909062892244c00f08720e342de8bed10fd1216384896f0f3a4772241c17f12110dbe00782ad0b7a0dba156caf3154e2d3c92f41d9955e3d2c8318ced108e0ab40ec436f801e0fc4465866706de1a34310840716621e742b28ae51f1e3dbc6054401801e100443f832316ce0d9432681fb1caa4772237cb4f15210636590800f1d122d7c5648a9f0726063221cc00f0cce28ea160c00f15ea2ac458c82c10c9a3a545f6839519462a0a206cb0b1556199c00788cb1e162c244528cef082e1a1420680750726051c449856512f51036615800e880f33bc972868510a10fde0078e9510fe1b4c3998075153206346b1839518150d26007887b064a029456183f10be6226451c8a98814b1e7c052427f95e61f7413f8aa68583003c46586d71d2a2fb41928393158a2a6c1f882071caa226215fc79d0e0a3a5c44c427f8dae3a2405240fb85821a72079c00f1412032e0078c81119619dc867860f0bce123c06580f304fe03ec29687a7251a4e646d28f7d1e2e4c6c2fe427f8c1e179c0c487150d8e1b4434a81cf12a237ca079c60f219e19dc00791dd0d3a04040238bac8197183c3ba90cf0cee003c64081952732005c1278451244a032c2968ba3251a369478b40cb801e06549cc860f0eea005c127922508a219dc2f390cf119603cc449407597d639b455f911919d901960ca860f167e28ba00eca09001f0074007401184d6220a007c0cb001e004416685bb00ca1a6c03a8acd15a616f445e88250fca2adc1eb832510fe2e6c6828ad503f61f3c7cb8f311391032e065801083970de45c98348819f3aec51a887e805700ac396407381be15341a940658022003c16690e9019e01cc19280cb1b061a6c03a887f0b7a2b32007c00f003b181400888bd0d2e072a007c00f233a0042007c011117a003c52d867d2071003e0088cf70f3a278445e869b00ea430c00e80730c621fcc03289df16162bbc58485bd0196360c583827f10fe1dfc4228d1500ce39bc196832b0a4a13a400740cb8c621444417843a80cb1fcc34d8acd0b7a48ac2b58b9300ca211456a8e9519723304859832d092e148c4bc40658d362e4c2de922b16321b5c13f887f00ca194c19685d90d5a1c2406b8a8303f6434200eccf7117a1a6c1fb8333112e367415f9175217643fc21c801d01950f1e2c281ff170d0d260478f370dae41e441a887f06521e042ed834924c106d62e085bf051623744b18835170e161205fc6d70369023e66783c680572f7c4dc4019805a00a401590c5138d00460088019090a023c4f088c7017e410c4e78ad115a62adc55185bb0daa0c9442e90791d1208241038f030b7a20d41458a8d0cce3584243868d18fe425205fc011017e0062047c7c9118e023c20342e3893212441714409999e3cdc78188350515100e3ce8c030e0e05b43c040d3840e16f436b8e95064e0ca479b870b06f21e0200cc0110032410c46387d9080e01d456685bd01a62b4c56a86dd0805101e33388928807278480443fb8cda29fa1fcc8030b7a21fc83c8f3706f20fe41948cdb0a3e24d416b8b7087f30de42b583c79e6e0a2a1bcc5bd0ca640aa15ec64d1b3a25bc2eb82a5092e037a0c1c79d18061c24383816d11b10066008807520860ddc00c8182853b038c5b44183959a0a7456a408f93c21f2446390430dd62e7c449808f1b32060c6ce40bf8f92204c3788795011f231c04782bd017d0dde46382eb8cce1a3414d429d95a22adc0128aa283070b1c879879909061502069c7d9118e1d4c37487731a6901b657986d715dd00664f08011803201b400880d30dd62f3c14e8ada81a7034c00c836b0022) (ReplayFast.packedGroup 6 0x9a60008b0d15d244ac83c8154845b204c3ad83970c3226da0aac001153a31dc85c8ee9170e3c8485a8d050ab60adc06f4113802a09a40008ab3138e0054090883f00870bec1e14037800200540aa80370c0a181c7968ae915c24aac39d86d71f7e2a3c3ad81130086436c069403782aa0a3400a8121107e185c01b873b0536277c8098abf05f608b214dc01502aa0a3401b81bb05360a7201bc001163606ec01b40d38d1a17f201bc001161a27bc30b8a9d006e034c563822d8d1a08b2146c28d0b750a7639d920f260e341a14dc7390c9a00c456a92b115190a3600e838684d3181c7968aa484ab022455d423d8ca23f1a10dc00115ee1cec577806d1f7e2a448098cbf157508662c68537129105560008ab30e76055486d8aa503bb1a345984015800247d439f81dd002a275c5778af7125e02245798203a5422aea00ad1f50406235c9508001002a2afc0448b0c802b08640448a8b14e6005455c4219800249145424203800247d403a8b0d14fa1cec0729013086a2b4455f868d083e0dc203ac2030e7601d4540912d14ed01d639d838911160f8c1f2807517ae1ce4030800f801e0a2a101c00113de2c6c542838901ca00dc56384350d1a08620eec00123ea1cfc394883f15662aac5538a71154a12744d4815511ae1bc44098a89011e242c02784c70aee25d44e68fab19d2258c50284d108da04720aac00115562acc39d8f4f192901061f78438801f039413488350bb62054007401d919a0c641c984690a05004e18c875b1921003e43f87ad064e0ca43c04001803a00044f080128003003c0008bd300250006009800f12b200041bb40378dae41e42048e88800300dc007800102aa01043478a9e82ab0004007868f161d0106000815500822c120aac00f0d1e2be2020c15501a6182c020935d150d05561668ab4821b21fc10386d7017e1c2c68d835309360f6c309823c8003010400040c7872a00f2020c00f039e00dc1ca878300624e4a000c037001e000454a8a9915122a4436b85bd10fe48fc20f89bd006e29bc02a81551771000601b818d208600045848af3155e2b0c5408207064a2fa2000d043000229e45388a7d004a29ca000d043006e063402089df15562bbc55f832501ca182c2de8ca30ca6193c75e85db1db60d4c3ed8203123a031c000810d0382056a020c037031a015441f804103ba181430591f5166e2bc436b870b091e38e497041dd89ce1b5c00788cb017e00640ee8aa7154216f474a922b065a100c356864d1125077605f86d7040e034c385870915761ea41928cc31d7a3f442164041806e063439f80bf003201045538aa50b7a333c24e804b212e0a742ed4041817e1b5c10380d303ba1c2c56e8cc3093601020aac5b90c16039400783f11196328c326883d051a300c2ed821b039a05542478c6708ce005c43085970a2d07c6633803883bb02fc36b888501a6081c3858add0e12356473a849b09260b441818917053e25020d6c6dd1fde147c3bf41838dba2e6c2e285c31fde1cb440382a30d6a09543a38b488083110402589431f2900de009935d008200dc00788c90ec21f5c3ec938f0ef21212020c749001d00de007801300822f4c01b4041801e073c202839f0c2e1e0c4d3928c806f004c007804108fe4d7446483f7006e360c55a8b0f15f206cc5438483200a0e2407286670b82060c2878898806f004c00788c903ba00dc333829a806f0774007839308fe004c02083f71b06015c18c88c9006e2a9c5a78aef15e62bc41328abb064a295466d84c7045e17e413886c103f61c2c15f8b84806f003c4648319072611a4020873f093e0c8c0a781f1002e086c2d98643006e06b436641f1801e23241c9832303e2010414682a7055a3314192832d06562aac4e38aa5155a363c3d487ab0b7a295426485e10516194c67a41f1801e0fc40f842a78b7a003c1c98d8312020a9c5838b091556336c744822f0e822afa153c5bd001e010418c82a7091215ac2de800f20f23a2415e83f9107a2b0224fc5bd218d12265528aad170e336c0fd822f04e50ab61568aae890b003c18c88c9051a4c947da82f50b6e2efc76f928c89072ad457c81b316022a1a234c1c7085211a223fc013001e0c643ad8041081910e62248466881b0e4c0dd8057191d004e009906d001d100630d851a87ef256400743afa73225a21b7c64d26bd0d26375863d0a7a1922175c2f116863d8a160d09d14950ab61c48a8084cb29e41c48aa6828f08046854103a0de220a079c64d0c89032e41d80a5948e19140b1801680eb2c245728c0b1f1d006e049858c8027003c504800f12b2006c03a860501962be43058a870c0e2bac0098a9f001e459c55a8b0f16422d7c58e4013801e297400987ea8037003c504801a81032bd43038ae68037003c4ac800f119603cc081801b039e0e5467f81191c7a316c9cc8c0d1d52489200dc07501e6040c00788cb003647b433e8147014a107c19c8080828f003c899838d1c1642742b98a4a803701d40798103001e232c0a3800f119644cc34e838d0036477472881cd0ae5051e61580a59cf24974052860b17d629c2081c0750c0a07740818fd90e7d040e0ee800f0726232c08186c70cf6051c89e939883bb003c1c988cb0072109c0a78fe72442051c44085f71d0d040e00783930b5e16d4081418d9fa645a2081d399028d))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c7fc89df206a0e9448e937901122afc2f98ed1152a056c53e407581e6020c0898387005e06ec39f8074822703cc041811300a2022439f8ed10ab9044e000800720f204bc574912b005e181c0aa40f38106001c08980f300022c340ee81312546436a089c001070e17cc39982470dea1bcc3cb863a81e7001c07980010262240c95192691a0e17441d440f38106001c00081dd02624a8c86d81cb1635020e000800722462acc4e38aab156a2ac43d88083154a127468b86590cb63c3c44582b3136a23ec129895a810700045558ab3000e2ac468b865103b9014662a80510032044a028c87b00a101ce5a7825480a321e436d86d900a201ca012c8cd039e4754657401586323764466839308d209cc12182e521ed001e00a8007154e2bbc4d9802501062a9c079815d0e7d05be08c8fe7195d05760008af701122aec7688acc81e7000457b8aa701122aec07985bb169e0e1a079c001107e275c5538af715e22b740448abb125e2bcc51e880d18aa348c063844112760a1c079887d1ade3edc37b80b5023a00ac923820103ca185c2378e2281e721fc5d083290055031e0b68a6507ca3654346888d03a203ca015c06b051625f42f085a7092613242794025800e2a9c00a89b300562bbc578802501072be40c5821a804b000457b84e713ae02244978d2318aa2aec579808310fa37bc30a8d6f1f6e1bdc05a811d004a170c069408380022bdc40689d7125e2bcc0448abb0c2a020c19e80d31f6e23aa041c00115ee275c4978af318aa29944768689159a229c46681df033e473a015caa701060992012c06b051625842f084a126e9001e01280070d36062c00a849f059a0c940138abe804b001c012869b0ca200aa021ce8914e500ae0c58738804b0004003869b1182062c1668b1b014e0094563400f80021a6c0e5860b22962a12003c001002a20fc015800713be2c34587800f15c2181c063804314f9031e0008b0d15c2181c0448abf0ce22c1c4ef883f01ca10d4346808f018e328c026864d1b06191406fc15d1b2a0742063c00101ca0e2458689df10fa28945f483e3051620d40e981d519b62c244c688890c9a0862047c659093235f2026c3890c0e19c44c78ca3200a21fc248832706520a7c2f0842d07c605bc445400f8056001c007860b14fa031c568400f80022c344ef883f001e048417d822c801f0004586867113be20fc53e80e5210e002432688b911121ce42ef82a50ee211c2004c68d0c2a16e463f86c90c8a23346b54007907e0054015800f03d2013436a80891202001c047873f0c0e15747688aca800f19c40049079174214141c38389000e1cec2438a76809b278c5718607093a013443c86db0db23c9c4d48c5501bd07a6000883f13de2ba48958b150daa01363038b87040e080410481e910fa001c41a806711ca25d41df909702fe411c026400f802a00ac00781ed010608e458b86d513e6022483c83e718aa19c4564828b106a21fc194878107823b0c38542398106005483c890118aa19c414d82690daa348c51e8441051624c441a823910fe305426389ad247e3b44546426982420fec54b41ed80022c5436a81ed10fe16f4116c68d1fe107b60008325158e3b4456c40838b760e1c62e89ad010629449b54113a0f2023a007c02b002a00040898b2313e62a1c1c4860b001d044e08981ed0b7606341c4847907f61e7436a834a83db41e44808c550ce20a6c007860b14fe29bc36a8d23147a3d0c4988a75047233246ec4113800220fc0898a8483bf18542dc8c7f0da2268c01c41138002182c58a83890daa1854273880d02261dc40f680010c160e2483c86d501ca27bc43f93570bb60ca424b829f0d6a2674496896517be305416f81df1f7e33e415b87c2822700041dc8b1b098e072c19e400f98aa19c483c808f10f221ec36a80511f62003c53f408f98aa19c41f382e9051500ae0008015107e2acc4e38ab500562a94303808f0242010a047caad154a35749b98aab170e044c552849d13721e740fd808f0b7604940c6408f80022acc5528a3d093a26e43dd879d056a07ec41f808f154604964668319072611a41398faf0486049494c408f800229c45598aa50c0e12744e38a89011e07fc485804f12ce25d43468545033613b2015c0150055070e4668479063237643ce8d950fe63ebc0e1820a805700ac0638aa28057185455a8113005607b62de833d01a6134c17b402b80022ad453881130c2a16e45568d5d15562acc01582530b1607b41c185bb119a0c646ec84691f5d07b6305887f101a28f469187ad03da123c28d85130092131c60a91e514b20694101cf79114d07b638589b9056a07b2089c00115562ab45598a3d1a4635744e3873b22761ce45c2888b114a228c396865b056622fa015c00114e2182c6ae8ab310fe2ab44068aab1a46185427389c7031a2a243d68f87051623b44b1819703360f1c0158faf0226208c79f8780822726e42eb879d0ca22af417b80d2805700046ae8ab3155a2034555873b227600aa00ac001002a00de57b8aa70436022410140158002005401b8113051a09a43038f2d045a2ba457089d3151e0a6e103907918aa19c4832916105161e045ce426982260a3401b80151e5a08b4134808905364a8455f429b82260a3400a8f2d006e08b413480891e5a08b471e92a119fe2ae496185e32199) (q (ReplayFast.packedGroup 6 0x345c7a4865508820e94216894312ee25742d28dad1ea2212c103830083b30004586800300d22a745af8131163507564e092b483a302245624003800607420e9c66f0195074600381dd03971a3430786630409067e4448f4918aa222c546906513b9064e3638b7b0d9613842db81cd097e3c5c2f4417d94ce09646ea86930149000e001817d15a100662e3892e80070064001806902fa2b5c00385c70c1e064c4e7892f15a9064e3ad8fe91026315c1cb861923ce00e408d85fc82fb00640348003011200742f98ac481c31c7c00b4019800601d4000801d163d000e034800700062c3c00c8ad100022a545858b0d13be02244448abf0c9a195432b888b00620f5c1f18ae108820e944a1891d26f206540708a7d009604cc1a68f9481c323340e78c67237900660038ad100022c3439d86f10f3a2c2c4098089157e4c1412c8b0b22ba233430781950072449400b4003800201a400385c700322c8c4f98a9f040e299462a9065088210b44a1895d00063efc444870d1b5a3e5443d864d091e012c6b18049950e035c9b7400380022c8c54f92b1163a1bc459088130f3a1e4c28e906518aa27cc53284411286081c2e38f950006264c5754003a0ca31545328495123210b40448207216a012c14f80031ac60d3c470888720c1006603480070032012439485c7111219340448f49111624bc1eb808b15162a3454d8a9910262334018860f032a2bfc05c85f90bfa1b1c27092f50b6e12fc2f440b9919a318c01c408b9112195c7a4865518aa022a024c001003201a458f8a9d18ee36dc386887b1f361b5c36d86d9091e358c71980e10002035c54e80b900910386000849b13262ba205cc007054a45748394049800205ec4f78441051624ec4a585e107d202e402c83bb114a0b6c142401980d2001c2e3804902fa1ca400c87bd0f762994216895d0882250c49880e1151905f6000804915b104e63de8a650f76022e2208943085a257449880e080931e740348729000e171c00c804914ca1cec3de87bb01121104216893112862574070808b153503861038f1f0606097411d800d00061b6c73a8b8a8117233440986f115160ce420f805f04b21e4c1e2863f14d614c422a89688093000400c8c7700022a7458f879d011604345748e3d01c201241588e75201d038600080e106ae05dc099900e81c3000406b80e1150a187447f410d919a1d6401885b91ed24572045c001119a2a743ce87a90ab2155458d881301162ba471e890b201d01260008b1f0b8e2434220842d0dae250c3858f95091e012409c8ae9216a012c14f810d122d04e63ac85b9080104be0be817f06ad033e0e680408147183402580a280d3000455a8aab1566001c2e380cf0f62345c326888b00d204bc09c85e3080e4a84557413980022acc3d8888b000217cc550902f15660f7c129817f0f62271c0aa89870da6212c3998911154904be00089c71566024455085f3154501a655a80cf0002001c2e38ab3138e2aac544815d1a2e1ec4445817f107e05543698193154a1dbc09c80691f961ffc09741399a2e05fc3d889dd130e155c09c8f510e1a096c3f98dd109e9064e00085c71566271c0ee815d9a2e1ec4445817f0f7e024432a88fb025f0acc17f870d1096098c2788e66819f2a8c558801d156a00045448ab11556271c55980070b8e033c444888b0c9a05fc0188aa51c7a04bc0aa819314e20cec0ae870d1cea126c1578722832723341ca81cf0c3a47544558143002d05760bf82b30e06261c77b415582fe1c246b082b30e4504be0008aa502fe271c559865519fe29c419d804b11ee028a018c7590c3600c498a8055103e1d0c6d880f38622005a067c001156223345448ab3000e1e7439d86f11026022c71e80ce81db1a7c0de40cf954a183c0ca8cff0eea24e4538833b002e131c02588c32601028e1d2842d123a241c9bc80ec811716e43ac886c80e715f45318c051ea100de2de80ce801f039417d40078002001c0078aa715de2bdc57a87b1159a00dc4d98fbf00e62a4201bc001001e00da041cd630a52010e05c86890c71003e0078ad1000e003c02180510d3601d43288bae80a300049578ada8087003c0038043059a014403ac00115b1010e003800f008601d4028c0010b7601443038ad71a2e2b2c88b81dc80eb00040078ad880870004559800715621ec4007931d23a22a849508ab103b22ad2007c075001e0004586869b0ca22224630873a801f000403a869b0b7a231416680070106003c1c1838707123614013842b1b06010c0e78c0d229a119418990ab2712104c0c98836801f001c03a88c5059a003c34d86511a2e0b342de8ca322962a0a007c8c518c2003a041c79100e9003e000800f163501d60008007010601d407980a313be2c345708b0b161e2c1c8148d010ce202247fc9035114a01ac22081a71322255420e88a5034e181c045901d05ba21243978735196e133a051c00100ea020c00380a3070e0e240b7928081e7000400380750106139c07980a313be2c345858b0f160e02243388ff9206a40a45d983a51146069c4a7841d0227022c80e82ba81e70004003807501060e1c1c48c5f2501028e00080a300a2022430592a71da24a02051c0011202414458f8b23162a229433088a320e228f40d3858301463c0c4a940758002001c03a8b0f161a03cc0418ae10ce2) (ReplayFast.packedGroup 6 0x365433c81cd07de02e4431419f821a278c0cf887f028f051c470419f93c60a7c85a817d83f60492086c8cd021904e65cd8df1100904be3078339029e086a086cc29164a464200cc0670e76001c30780191112039e32681f28033000c5888aad13c6001c00c80668037198c346801b0105030e30785f90072268c8a6409f8b7211e40e4879d01cd020e307833c80cf00040018ab30076001c56c8001162a2c8c041860f00ce2c7c8288ddb1831019e000860f018e2ba40cf8001107e1dc458a86d5101a28f40338b850e1642d43ce8559013e065c344812f01e6229c137826708361d04563409f800227bc27c855113420a7c04f4067800220fc3b88b150daa27bc0fd8201025e13dc2a8810d12322384033849b1ac221fc74480c30a9e1c1a097c0010632233434488a7090e0e4c09284170f96446a086c0010412080458a86d513de13e42a889a111c21f0c43f8475053d031e46681df234211e204fd1850f85022e30d8dd9262a3eba041c00116464a6c1dc88a300d3131c3429010807705f4086803b0006001c0348adb162e2a7c10389e9164234243ce80891592233430780c50ed61dd40794069807605f4001810d00d2474c00385c7000600ec086877102fa2404034808317062a6c1038f77091e183c04586630bcd022e00080070c1e2e0c54d82071eee123c36a8fbf0f3a02249538c551202299465e81970d1216841148777132e45742f3408398aa2c4c54b87b11a2e081c832812f0e460a2c3df808303c901a60018901000e01a45698a8d0002183c6918a3d107e315404482071a123ddc3ce848f156e031c65e83a5032e24fc7d783030ac209743bb822f0862027c2f6406998aa24042e388cd01161b544068d2302723ebc034876b01e61e746ca8889170a222c0b6872304020d1459641398c1e31540cb81c70d3223b43658a650cc503ce4668faf10da21bc2d980f28117183c466883f120202242e38a97158203140cf81390115067e331828282fb000401d8ab500062ab45448f871a46448c0868aa3000e183c3ba8faf1512271c00185c7119a01a43b58e3d154a2f9c67f8a71014605b46ca8f1d00f901a64668068821b00ec00180070b8e043439d8d831f7e270c4978a98821b1cec0018ab5155a2abc544913b0916228c0f78235046626e4508888b16ea22941d38970818b077c8ae86750f9a0c5c0218257169a3eba034c1df2342010e2dc865f03bd00ee0008003162a1b545918a9d1566001c6db8a3d101a00ec0218b1f108641445d984591145010e0008ad900022acc54e8b1518ee3ddc2ac8771107e010c563848f0f3a183c76887751f5e15843bb886709a9010e00089ef00863b6c486403b80022c5436a8b23101a28f494d88a3114a069c02c89528063186c3ac85b9006204348ae82cb058a21d440f81c70075000e2d4800280930004744859080870f6c5db40038002001c034800300862c8c58787b115b602244458ac907ca012483280c480930004591808915923fe44f98d170c9a2b6c3d8828b009203162f98a9e809327cc1038ee91f7e123c43d88ef1ac635e40244043808605f40e58069011208b2021c00100860314378817d04a6072c001883f00d2001c2e387b11a2e38247fc888b02aa0f944ee89870a8e155c7a8884b0e1a1fcc40087ff05f20c140fd8a31127a14dc29e854511de065c05a801724ee092c21385e2818b001c2e380690006010c0e5817d018a277c41f8f0b000220fc9518889108a154c7fc89dd25590316000883f25460224704892f018a2b520bec0010396001c0218003107e01a42e3866303b21bc40be85370612163401186931baa005c3c9879b24f60a646f3417d80021bc47fc883f17d605f44ef8abf0f0e0d046ea81d50f3a22244458ad113ba151c11d417d80021bc47fc883f17d61ec468b8f49033e222c4ee85470aa641944228a8b0fe605f41a0823b94621fc429e8449098907660008ff9107e001c2e392a3255a1ce470483e513ba261c2ab88451a0e3c2a0e5c043000e076427381ca83d30004586883f1636495c6e992e519de389c16c857f08ee069c4a341d98002010c0ee8ae8808701a40f4808900860764116cabf0be62b420ecc04304a6000c0f4823900d23fe45328089000e171c3d88f49111624bc1d283d7127e0c1442387f314c6065c34488a7082e076455b8ad51c9a065437f82990eed076601780c58be62b0a021c1e9000620fc0ec8069000e1dbc0218003107e07643b781e900d2001c57080c5045908e63db90c8845b277c41f8b091e164ab46778e270f464784344901d11bd010e7fc87bf0b8e1ec468b81e51e92195449780c50085020e4b68f49040e3efc78f90b510f221ec47780830a89010e5328f49051625b454c8d07040e3efc2498f1f10f221ec477852924ea010c6b141e980022b640018205005e07a210dc0390bf108160008b0d16364b94677862d04fd07a600081d9161a000c41f8069000e1dbc54e8b5f16360316378860f032a34cc37887751baa03120ecc0070b8e01a400184e7040a07940ec875d0c3607a44d88b08840b00040ec875d000e186c00189b1163607a6378819509b634ca0ecc4e7000620fc03480070b8e2fac0ec81e51ff229943df84e7026207a20f6c05f0a6218fa0f4c9df107e2c247858cef1c4e044c344895283cb3fe453287bf0f62))) (q (q (ReplayFast.packedGroup 6 0x56a13ac1a9119a1a343b0831904ea073c30b839f0d964bcc45c427580ae067c13a81fb17d10cd645188a5101e106c47942f5803206a40cd82f5065702245608a8b094e2b0a17ac8cd00320c6417a879d0fd2073419542f5863200643b088cd217e4c9417a82f326d6015c98f41a9919a1a3463f83350cd21fa20cdc19300321f1c19a819b039606a41a2434b8d1a281c2c680930a6e180c08f8cf1023906a63e383350dd623340d488830c9a22e407c888d062e2af41eb8257102e22d20cdc0190f8e0cd40c9834b02ce05f40a38083101e0d3471e808b00b2260c67f819b02b6067a1a6c7c7119a1d8418c90bf064e1fcc0e388a5082e18d21a5c0190f8e0cd43b888cd0dfa20fc1a287611c7a09540448671177a2ae40d4864d11722224152898d011e33fc53941a98ec21f1c375868d140e163432292cf0e4a28543ca881910aa06a21a2c7c70dd6426c7e04335919a1a3463f889d062e22e2177c0891591010618c83b5119a464417787e9039a22ac020432ba02609b410543278f8e03ca191c6510b7a328c17d430381ca302c2538a6e84ab09540be401b8dd61f1c20f80e101be1fcc31f88a300e2006a070c0df089a1e543c98a53157a0a6429e83ef01c10c06337807c85ff2e64698835b19b50be642c86c88327183c331868d067a3f642c68009012504be097841f05d213742954067800e064c03342f7883e344a0c9c8cd000e183c331868d03ba0cf40c980d285d30ce4878814f24810006000892285cb00044d742df80021af216dc0010c450b66000863a83ef00040fb42d180024a9a0d7c001035d08460008210859700046e942c58002114a15fc00122d90af6000895a8577000482842b180021fd2153c00125010a760008e7e8537000496f428d80024aba143c00121c90a1600091168507000421a427f800244aa137c0011a5909a6000935884cf00047cd42638002397212ec0012345096e000928284b30004932424b8002493a124c001268508ee0009122845b000438742298002115a10dc001253508260009256840f000495142018002499a0fcc001259907ce0008ef483df00044f741e58002233a0ecc0011635072e0008ab2833f0004542417d80022bda0bbc001163d059e0008b1482b30004591414780022ba20a0c0010825043600084108187000458640a580021f9a045c0011539020e0008ac68033000400c8b0d1556020c0448abf0d52001a041c0191556000c041800715a200045838b0b161e40a45d98b0d1146069c34280051612105c0448abf1ff2183c045823914ca1efc93582dd1abe1cd2045c663082a029429b80710532022a041c01915a21a3c00c8ad10002020c00c8b0d161e000c0618eab1b062c2439d80c79146236c44440c38002006458680031556001c0448abf0396183c3ba8faf0ac2030a062c8cd02ed030e46680c50396183c3ba877701e6059c3b540838006001c033c663119a183c041868d0d961b1c5bd9025039a16cc4a884e50f1617a201dced1150d00ae33587cb03f1006e342831e8033000c00385c700320b3400d802b00761aa4033403b80022b64015800700060064166801b0b8e231401d8697250a019e044890101862b1201dc001003200ac0038003059a006c34b8c610c1e17e43fa8334805700649c88006803700042e38b1513c62b4c49788c51b0a2c4200cc0010006001c2e3803b00ce006489189010056030c590801b23a5030e36a8c550f62345c9b689e911163584100817f100a277200dc0010056171c480892f01124a9c5c18b190036198c05ac68d0196163414c84210a6e01c4045c34125ed006e0008089254e31544808a65003632f2015c0010b8e24044978089254e31541298b13162e2c443d88d1723a6222c0bf802b0e4605544c385470da63d4442587f3060a28c449e85370a7a23bc2248e4d016900ae0008b131a2e1ec4445817f162e474c04492a718aa2404129823908820e944a18305108e298c00dc1970d12168461d87768033019c01d8003000e006400d890115b6171c0158663154602244978ab715aa1e1c06f864500461a1429f8537114e005c1a08c0680571b5440688110b8e00d45518ab7125e299456a88ed032e1a247d791eb02ce1dda00dc01900062b4a00cc03b0006001c00c802b0cc6022c00d402b81862ad40cf80190076019c00389f30daa0224564810d150e183c06381cb15d632ec3068141155200aa0a0ca8702fa0502015c6d5107e10b40a38ba110fe0ca414f802b09261324124414790fa051a061c19f003200ec0338003000e070c480801b0daa204440681c30632233401a815914ca23b40cb819b0d123ebc45384170346030c0e58177a53229ac2db8299232230ba061c60f26d6233455c8a730c1a049c1c980c301ae488424085ec82b300d436a880d03862a84086833b14e2072c0ac81d911d905663078657111a0f5c0bd8177017205620ecc319119a065c7d7816714d500d60ea83e1006907564fc86d5101a348c476873106b1067e00c803b063223340338003000e2ab4044819f1582198c3c380df1f5e191401191210a7e01c496e419f80ce000c58b8aad003200ec00380891582043453f8a6518aa278c0e18ae30c1e072c0cf81d51112195414588ef02fa35e20eac7bb0e020a2c6bc88ee833f022456089e31976067c21641cb8c1e) (ReplayFast.packedGroup 6 0x4042007c04d00b2006c09b80290e7e003c53f8ee115e1003e39f8019001e02ec3758faf018a1f1c0f68792818b3ebc466801708920c4406787e9018902ee1d180bb0606421a014c8cd0c2e073c5ff831118ce217c1eb89d4801f20fc5a780ed0ca216f439f85d90052003a09bc8cd0032183c4ff81290cf245743f48317026e35cc35986c5253205a42cc9010826f23340e7920518ce119c00b8039089504a630789ff119a2d547ac85eb002e11242728311026e033c6f940fb8c1e233437587c701720c9c0748faf1a7a1b1c4358a6a809b006402c801b007b064c3af88cd009a03ec0b98055007a04a48c884550ad105ce026861500161d7c2dc88cd0a32444426b82db002e0c440674129919a31740e781f081f7013430a800b119a0ed418c8dd905b6073461680ce81770e8c5a7808e80b302ec03a80bb1546022405d8059003620fc0418aa10252067413640bb82e6016400d80190dfa20fc05d89c703962ab4550819d154e19440c98aa5175622240cd888d07be0f844c640bb80b2071c4668197013a006c00c86fd01f60c940ce808903de059c0be85bd0326051c3038b810da61b8436e869903b20de43e3821f033e185c08b86cb0bf6000404980bb09c9087e072900517d20d4424c82b3074a110448e892b0382056c1064193919a071c0c9419d8c1e1dd207dc1c7119a20fc04180fb04da064e2dc8699052103ee04181c7119a027400c800b0d32183c365864d0cf2457444687e9062e0f5c9b88c6511d217ea074c6790fd2457446686eb1f5e1df42d9932b002d016600d801901f6064c0748159039601d40a3864d00b209542de86071946176423d819e80b32334041860f0cf245743f4819d07ae087c3b08e3d0116016445288a719fe1fcc342877d202216cc474421f862e22ea0cec6790fd2183c192835101ae17b40ce87110ec2022c02c88a507661fcc7c9821a81d3064c07d864d0036006437e883f01d2271c55a8aad15422a94444888d03361e7455183df07c22abc4c688cd1f5e2eac2ac8555271e2a9c544915d12161df453886af1d8103a6177819301f6193400d80e90d4d06a633c8b7e81d30224074419d919a19e48ae85ed0fd20c5c43b8e190d5e25442fc40e9919a193400c883f04da19e48ae888d0fd20c5c1eb819d1f5e095c94c80e908cd067610f832a83270064005801b0326056455a8ac91efe2be20c9c0190036064c0e5808300ea002c0be85bd064a059c3af8327173607620c9c0fb0c9a006c0c98aad0d4e006455089c70ebe19341938aaf0337222444683e1101e1d120c9c0890325048e3af81228327006400580e10ebe0c9c1958c9f08f103ee07d8aa301f601d407d8193003620fc17a8019030725344ab40fb8326006c00c86fd107e233407d89c7156a072c5568aa1154a203c0c18aa71756436c84583df07c21d144c641838c1e179c5aa8951129a17e207dc19b0326006c00c819d03de059c0418147064a060c0be85bd0c0e2e0436e81d906f20c9c3b08e3d011633fc0cf80e5200a012c099849901f61cda0c1c167028e0c940f788cd0c1e3cec2f38f5916aa035c25d8541002e06a4188821b03b20c1c02b818301160d4c66d876124790c1e3078f59111d06760c9801b107e067417ac08904db272c55d855d0645067646680190c1e179c7ac8b550976005c2a082cf03520224532819c8353005c37587c71fad06764e58ac104da2b0c36e8745018d064e00c804d03262a8a0cdc2ef02b1064e00c804d003604a404480748253006400580e181064c5c55d404d8c2a16e44668f6b0d8e073401c87e90622227200dc0190036038402640ed919a0ed48c88c2881c31d4c374868d188e0f4407081630f0e150c33488130f8e294a070c7530dd2141c1ea404d8036038400c804d1545038600d80e100ea006c0ce80e1803201363a986e9188e1a34489939907a2071c08f8da701d90106444877f0c9a214200dc19b0326006400d8ab515b62c5c0268041153e013458e89f315f220fc0d482f515d61cfc54380e500963e6440382a302b604a40cc88f10afa154426488af060d006e00d819b15462ab41d18019009a2abc02084a71511006e00d8ad301c2006c0cd83a3066b0cd456a40e18032066c3e380df0dd61a34322831f0cd222e429b8a5305260d043f992588037066c0c98019009a010400d8a9702ce2bc40268b1113c606a417a8ae314fe19c45eb8ff30699023e54884a715e5013637587c7141e11240708faf0f0e19941a488b88037066c1d1819300321a340d4801b04ea0bd439f8041009a07640cf808b028e012c52a8c9b0e6d01363388061060601341a883e3068a129c5728a81011e0d360ad83a5123a4de21a2ca99066b1b7440682fe809b018443e85d90c9a16340498603021601342538ae51ef62a02026c87d10f62a3c0268a6e80830ed43b08041232219a43f488ac85eb1a3446681cf25fe185c36585b70b6622e48c884490dcd09d634680df0c7e1994322401b87462d3c54884a700362bca0cdc19b02e705cc0ac4261919a1d8418c8469064d066e0cd8aa3033601d40cec089156d066e00c819b035206745568aa1154a44ec55786dd0e5a132c19a419d803206a40cd819305ea07bc0b3817d028e020c10d81d90dba0c9474485bf0b821cbc9b9822f04ea38f4045826119fe106c0cf88a9033a)) (q (ReplayFast.packedGroup 6 0x1bac29580598a6e163418f88b90cd2379c8138a18807f0e8c167803f12a6312a00fc00f16262ac400f8387153600640e883a3067201745908bcb094e2c62029c60f0761007e0078ab1003e0e240298a82803f007c00789eb156200640448ac500b22a0c02d8b4f01ca0c8c053c393083e488417486ed0a720c2426e836f0919026e462885a80bb318409a405b801e2ac4044812f1589007e0078ab11626181400f83871536074400c83a300b22a0c73c860d15ce3d7c7e786630cea19e48ae878b1e2e2ed462d8b210a82129c3248b1880b3003c55880539da2074200fc00f1562007c1c48a8300b60164003401f8c0a003c00c809b039e007c02980c101562c82029c00f0032026c1cf81cf0c0a2ac400f805d011201ec03b8313158a4644230841707963bec549401f801e026c1cf81cf01021d8c00f8052813718145418e790c1a0304573405b80b63ff404040698c220302033c441085a24ac1068d790bc9006e3288b57006d00562398528801f003c2dd8015001e00748b48fd3001e005400e88cd0706006c0e7800723aa00c430e8b251c7a05140a180fd103e005c03e85b3062e1df4368905b24090056007801500d20b3200ac00f070616ec4668025031a0c6404d8ab503962ab4033876104c20ed400a8ecb00ae498c4c0932500fa1e740e6820a80cf2ad40e589c7001e0e0c012818d000e019c555812f006a331204dc00f00d30e0c2dd88cd004a063418c8469107e0e240cf89bf00d21d841da80490136099400a80570e7e498c4c08039002e01f417d85b30cd21a9200ac5b90c2a11e401e80150e3a072204dc761001603ac3bb4069801e16ec1c18025031a001c09782d880b30e1c7fe85ba809308fc810403d89a6135c9cc852a801f003c35b800f059a00f40c581d90d36059c36e8059009100f600788c1014e00f4166869b00b202240704059a722003a024c17d0b7a0122022c089158100f6347800e8067134c703401b803a23340e7839523aa006c04e8429022a11a4232813b062e063c019814080371d4c374881f002e1d2c9b085b3049a137c43681110fd203bc09d400f8032003c00d803d00b201a4022809b07421a643a98a0d068202862198d6c808b00640078059013610cc022409b8032003c00d803d00b201a43a986991662026c50683a1017602843ce860100e902ee08f8a0a8143026c1d0811f049a03e41bd8e9b021201e403b84bd044a1c9a04dcadb0dd2304c3f99369114901a634c809b0ea61ba47968617038a045c4db85fb22fe0c3c71e81e7027a4504534819105f21b2a02cc913003100f63a986e90c1e3fa401e86990bfa06ac08d805903d6220a02cc7530dd23bcc0d48862807b4a943a98a3f1916207c3078fe90dd2033406881f51e7617f43578a2c8037006c007801900b2064c01e86fd107e01a44e381cb154a2a9c32885bd0c0e1764446817b05f6175c4c7888911c60adc17189670dca2632034c01900b21a640e38753147e01a42248a0d023e369c0af4069803201643a980690fd21a640e38429023e28346d38153037901a600c8059032620fc3a9803d0142051c0be86070b7a020c1928069033e03942ed90eb17d1028637480a10c0a15747f4832507ba2d945be40a18112272c1918aba80d31d4c51f93990189016601e88cd0ea628fc374801725a6322c63a900309fa3aca01ec9130c1e23343a986e9038e1a6436585fd22ba06a40db8da2801f003c551803d00b2003c00d8075107e273c5668acb0c0e0c8a01ec19d0079016601e86150ee900f60078adb001e00f4551404d914601a452a403d801e2b4c01e800f00b2006c00c8075107e028402683a3066a183c3e38faf017615840fa8f6d0bea03da050c83f0242028456689cf1596181c17d40bb8dd63ebc98240a18c2e017405083391a1e3b0408c8183179610bc01c86af0d620c2a026c73f00c20c8c566403d801e2a8c00c800f003600f403a804d0ca216f46518a74809b002c566403d801e2b4c00c8059007a0ce408c8c5b002e10c41c0822f05e600fc12d403d8032006c007866d0016016456683a321b62a343ce84a715aa1bac0918faf0a1500a648a804b046a3fdc39a400f801e2ad40ac8059003600a421180b7018a2be411e8a868053003c00c801b00b200f455a815900522be432885bd194600ea014cb17119a183c09489ff0cf2457407487e9062e2c7436e8d730d661b143be87f301761cb2007c0590036003c0e589c70746006401e8aa50052108c05b80c5009900a60e58019007a2a944e383a3026e00a4026caa714e216f484590db17561eb4471400f809a016400d80190dfa003c0cb889508461a6405b80c5019e067c0f78147011605f407285bd1946401432984911f3203b40ad40cf8e7e006444a81c7119a0e8c37e883f14ca01841918af1011e1dc437587c701f6033c67940fb8e7e2b745488a79111a22241f1898d0ab2155477b40cf8b6e11f402f863e818b1a640e388cd0c2e045c97f86cb037a16dc0c382da816f1a640e388cd0c1e02dc36590ad1699003e02680590036006437e800f03de059c0a380c502fa16f430383791da2015c0cf80e5200a1244067808b02b6012c7cc8737033203b60e0821f053e247a067c76106320c9c0ec8cdb045e4c7a062c167119a183c4ff812901f645740ec83171ae61acc52a80bb898e) (ReplayFast.packedGroup 6 0x22e44e28a1c800f1a14020400380061e4400d4003802a072c0018383000e0e1a001c01b001e005401f81f902f2000a01fc01b11a2000a01dc41b06b10056007801b002a0e0c0038387031a2ad47688067057a2a82003c01b11a205bc12380070c1e06543ba939912d2005c910858711020c34270917b0bf245f44fa86bf08c5005600d800311a200fc0338015138e2ad4544803b012208e45508b29138e003c7a591f704c63f2c32b88fa8077271c53880030dfa0774032833b154a2a9c025801f034a405434588f31316200478f8231124e3f2c107401f85c2228c45387ff1ef20c6c4a940158036000c033803f11a2017400f8015047a2be44eb8a91007608e439f8add00963fe4532842d092a243c4909379026604ac06c810f0d12080a00ac9bf150e29e404487bf0b7a194411c888d11120f941f187a1007601ac24a873f12e6246484385d720c20d1c00a401f80ba006c0018067007e234447c860f032a1dd49cc8017059e093c0448ff914ca018c037860d00c2029c00f86890109029e5648a9f06722ca41c08b1d0216325c7308f7a810b08e41d2860d0c1e1ba400f88a3114e33bc05d87f31ef2035c3a5804b1e7607d42f6871715162a6433c83ed010901be0078aeb13a62ae400f8b290d124c0c4514063937e2a1c539801f16521a2474688a280bb006c0018067007e234400781dd01123fe403780650e7e018405380b501ca19c4055891d01822a2c54f841f017601740318e2715310306072815102b502ee48e93791146229c09381a314c502d6007801b000623440ee806700ca1cfc030803f15f2497420f805d15e64b5c3d08c9718b23782053cff915d62ae45478add083e0394338903500ba3e641458ae5260620d43d08cef022640146a3858e80cb1a34007866300ca3cea037c06702f229ca033c8d11e5a4e4a01fc01b00062344007817920a900ee7518dcb06e9007e3df82391329006e0338929003605640078167039600ec0cf83890576228c03383a30032007c47e82ff1652076200fc1590576229420b81a702ce017400f803e80cf006c033800f0396020c0fc8325014d00fe0ac83a302ee059c01f82ff03b1019e033800f003605dc0b381cb0076067c49482bb02b2228c4528685034e24a40ac88a5082e0e8c1c9833905d204bc1bd8c890aea05f4085822f12a6182c39b8735007a01bc277814680cf006c0e58083064a019c053c69b001e006c0b3869718c207641378b9b098e16f42fc860f02f9019e00d81cb0076067c1c4800f02ee059c0418cc300321bf415d81591146203c45281a70d0a094c01e81470c1a029c2a2808d123624f4498937900ce13b451040a783de30146a38583054613cc9a085590f8900f630a803d0bf100ee768800f003605bc18e81f8803f160c137401b803e006c5568387071205bc53f401f8076007c166800f04762ad40028aaf165200ec550803b003e0b3455a89c7012200ec166800f0476007c55a8005155e1bac7a6801b0786063468088a5101e105c20d852b11e614dc2ba8d470f3a1c6a022c615007a0cf201dc01b0712029c02289290075011600d80a7008a0e241c3801f113e001400d841f001e3b44174812f0a560a9c156869509ba14ec13286ed0bf212342de86510c0a34fa053c01b070e05bc16c4067a6820c14424404580360e241c3869b008a019c1e08a8680cf006c0228389003e003c002841f0d363b44540805d054d011600d868d1fb20b6200dc01f008a006c1668aad156a0014557805b9652006201fc6eb082e0e8c19c803f12a6280c3ce805a80bb0ce405a88b90cca41ec1a4405b941e1c6c00b807102c618fa02cc7f900c6228a00dc0450746006400f800f00ba3b4400d8b1714fe016411e8af1025e2ca454b92e71622228c17287bf0d12211c1e582fd12a501667688a7f00ba2c5c4f1805315e2182c07280a70ce202ac54b891d26f2056c0938ae302161854069401b808a3b4400c805d07461bf400f8ff900360164532823900b62a7c5438b2913e6003c0fe92c7163a3fbc0d683290271016e3fc8bb311fa228c3448953046e0b74397887b0dbe2eec145894500b6019c5374059803e011400d8ff91da2006402e800f0d1a014c02c89f3153e2a1c57c80e5206a19c47cc828b106a328c326858d0a3a02d49638c6d1639016676883a30ff22ecc451805900c602ec03080aa81770e8c594808e81573fe481a86710749018e0d3894f131629ec20e40598c0a0ec200dcff91da2107c19c80190a5632240a7812f05d211b41178039169e13742f890350ce217e43028061085a0a7c00d80a7141e302a022c019008a007c55682cd156a001455786eb001e3d3445189c7154202445d98419083623cc2ba8d470f3a1c6c29b8a16808b007c02280891ff22ef45608a8b00b2299411c828b126a0e944a7800f00b62b244628c6108561a5c45b83850fe61e842f882d724e1016e3fc8bb311461a2420e806f046a044c76b84ef0e69016600c800f0d1a1a6c0448ac906561bac441805901f1011602d801f008a094c007823901123fe45328bbd00c62b244628c6108561a5c45b83850fe647843d785f080c72ef47fc83a5127e022412980190dfa003c00287f917660c141c288a3082e2124031852b11aa11b411b806680b70114346869b0032007c0078089159200145d98385082e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bac067838d0c2a0a843ba805514963b9c25680330bf214543a885350d721aec9cc8fc4819f000c8b3816f27250306035801f0023000c25b8331071a00940088588817701ac00f80cd00060e341e18f0501760ffc84f88568177000c1e1838d1e0a02ac198868d0b9e199405d83cb082e0dec060811c819b01ac00f80c5800612dc346838d078630c42c48e431e0a292c11188b90d4a173c060d1130a660dfa05dcefb017501de001838d066201dc1ff8a6d213e45c205dc00300f61bac0388fd722b620ec010905f18f6163202dc00309723d9c02d8f1a80c7018c001409f80060e64110836902023bec3f64035803e01ac55d803521160f5c0018331071a427c155836501ae0bac843860b14e500d600f8ac1006a2b140028ac301131bac039cbcf000500d60018ac1096e233454584a715861f1c01a406b8006007c031c60f1ce23db403d85ce80b734a450f4043801e422c5e49086806b000c055838d00c5007e00f804302fa020c01a8074808b0f0c03580090cd2365201ac0030186059c0ac80350576122c452822f082e114201ac003071a059c06186d5101a203c0f78025033e182c01a8615032602ac77385bd007615ac04f857d00aa4b84247870b137239bc15a83a4806b067c305883f02ce030c36a880d03de051c13f824b192a07ec3ce803501163bdc1b181ff0aaa0a3c2d3403580060e340b38319024a09cc10d9250803f007c568801f15b6007c569801f0086348c4808045006a022439d828d006a2b3469180890f3a1b54408805b00d60d2c326888d151a2b2c1f081b5216101ae30a8775067a034c7d784d709a64c3c08e405b80060f0c36a838f14ea182c02d8acb069612745c3864d0bbe07ec27f888c80b718543b285b90eea470c2864045956e007e0018043003e2c1c5878abf13be2bbc4078045161640a40488bb31146105c20d835508a101160018b07008a2a5440789df071a20fc01288cd186229f4305805b1112436c445864d0cb2196c34680ab07be1b340358ae1037e25f409985d5009d016e583807f211623f42de803b0ca20f841ef85d70ab249aa022c003101e277c1988045161602445d98d01082e106c1aa8c88808b000c198814f13be0e34466831908d202d400b888921b6222c2ba864d0cb21ee45038e58803f010c02d8ac1162e2bc44f189f9008a2a5c05d8b131a2e024481790350cb60f0c05583a514fe3c3457180730096069400f40bb8006278c1c6883f004a29fc30580b1015601fc5718889009612744d4865b17dd02c630585bd0ca2421c91580db0d59011602287b116260c6405a4045801e094c44490db1116196432d8045192626d202dc003071a010c36a89011022016c57c8ac901621ec4590807f004a16f43288a87245621fc19686ac816b000c61888cd071a11a405340b18daa0f9c44486510111029e3ce873b1f5e21ca02dc9010daa010c5c18d2300b6029c01a83c3011201fc12e822d1cf20a9c0558287009612745c3909706c607fc14740ab800618543ba8ee7067901fe001873b071a233403f846b03bd029e00186d5071a0b4455d80250b12390c02a811f03f62e1c7bb8ab9091e185477392e080b7000c69189010daa0e3419880430c12053c01c805b006a011402b80890e7601fc1168767050e2e1c0fd827b062622e44e2914281131b544088889111626e41f089dd092e0a2c8e8892480ff000c466838d0f3a1cec031c46b0695016e00186d5101a0e341688abb05fe23346188319158611a40e18faf23fa2ae2021c0430186183c02d805900e9016e0ac81670576376c60b4059919a000c3078e710eea01649cc84270d2a2d5495c8d490cea085c8a14059800630c41c6860f1ce211449c6807b008e352445980388087016c3078059162e2c3c0328b2115b6000c587860f0eea0cc4738838d119a02cc0218b1c80b3017402c807f156d0166001805d0c1e1dd4198805b120239c41c68063012201645838b13016623340218b1080b3000c01d8901012201643078e71006a203c47e8a95161629f42a288cd186224f404484172732229434a87f324f22bec367408980062c2c1c68451271a08bc03d8ff5027e012c57040638006183c73882d115822a2c46684a71586010e6ca8faf01e6010c3b5405b80c6056403a80030662183c738808503b6053c033914302ee016c0f4408580060874109915d095d01fe4e78ad300df00d456840659a2e1ec407340638c1e018c02e80671202019456d406780060e3c30787750662053c04c8039002e19d40b585f90b5a137422e8aec80cb02440018065006a2b440ed8b0a80cb000c56981db1625018e00182d103b62ada02ec60f0cc617ac3468775252a191202dc66b13b5016600182eb22e5006600183311f72391c04a8f52801f0d0c001c06300b2000c2dd8089156e00640bc800f00060b3403a85bb01122adc02d8026801f003c0018ada801f003c02cc00300e9003e031800f00ba000c56987f911461a147ec8bb3000602244e78acd14ea02ac11e8058801f003c0018ad680c7000c551405d800616ec00c800f03ca183c3ba806700ba018c0c48f6d00f63a2c03240678c1e1dd400185bb0032003c0f2806903123db403d8e8b00ba019665687c080c7000c7b38f1b03221e2c778807e80bb003c0018cad1d8100fe21580b080370fb46fd40158d1a) (ReplayFast.packedGroup 6 0x36c009808b13ca013a066c17d028e181c13f8003119a0e34088846b0c9a199410885df235a3072018c8cd0061020600180e10ca216f484585dd07ae033415580d7210e0204048855c805300a4052c0ef003d00a600780bd0e7603c434d80fd02124ab4444817f15aa19540528253021e0f7c5688dc30dae1dec014922a814b029407e80f10d3602f439d88890cae1954704888b15aa043c1ef8acb15a22a3421690e71c9e07fc24988e101da1792087c0fd156d042600f86b701e103f60788791003d00a6314802881ef17ac2f380d7091e393c5708a95026629f2078c0bd0e76029407892ad111205fc70480f715b62b540848ad70fee33bc2e3824901ba2114312898681ef02f439d80f1111203dc07e865101c103f607880bd01ee029439d88890c9a000c989801f0d1a0cc41c680fd0ede206c07f811f023a406c2c640ff80060e34198837d179a180c2148e6a81fb000c8f484171896043a07bc0bd01e2029439d88890c9a4ab41eb801f01ee03fa078c0bd014a03c407e81098e762b545658ad1225a2b3207ec003003e02f439d88890c1e19342f58331020503c605e80a502121cec704801f01fa085441f93931c160454078803a822b007c05e82150c9a0442089c1b31cad0446001868d119a0cc41c68c310d9a071c40f810f12d24e342979056821f47cc3ef41098632007c3ad80a5081903f605280fd017a1cec44583d701fd03f600f80fd00060c841cc81e281ff000c0b8800306620e3491682ab03f6035c07f90e715c22a5461e8a7c81ff000c1988ae5150230f454c40fd814a015c009801e81c3275c07040fb9762382207cc0030de20e3440d874d179a25a408e8827081503de001860f1ce202140ca8399245e179c02b87152066005c122921a81e3003c05286510cae195456e8af915762bbc54889f9014503ae082863681cb2c8468b8b0e81b3000c21e8f63049a30240788e9a817b036400f40a5803e0dac052862f003d029603280a501d6039405e40f580060cc41c7875d1b52478c1b99085148a222a073c003071e0b22071c00306620e3c3ae843f1b522e248f18247059213ec87692eb036e09dc15f850906c1036632e8002814b007c3c8801f06d6019406c80a501ce1e7444486511c12038c07040ef9af6000a06cc065003e036407280eb1c16018407380e10b7a194439c85d7091e3332070caf901c22aea076c32d1d2900de3ae803681d7007c0018331240e220a074cabb222a436a073c1dd003d0396098801e81c7007c378873311f20062070c09115e90366796801e8183000c123838f098501968fa801e80b71d6440f8e631b6207cc188831700fa005c2b785aa8063000c018832108f100de27d8002803f00dc060801f00ea000c0b38c610562288c134403781ce030406c80e100b61cfc030801f0d362b5c11c806501ca19442de908b0bb20d7453a8ad31112038c06d82b7085a397c01b40e78182038403280030c121db42b140e18006007c34b861513f6007c06080d900ca1a6c07080e581b2016c56640e18ca22f2c1ae40d9803e016c069806580b6030400f869b00ca026e1428bf680cb007c06080d880b7030400f809b00ca038402d80030c1e2ed47388f6d00f63a2c072835d0c9a06e40d740e588b6000a02dc00300ca0e74060809b245e016c42940e180ca030404d84b91ece000c326915d0d420d72032c09b01c22b4c307806515a103860608ad680ef000c46280770b9e01ec09f409b8136007a06cc003118a0e342158d850fa64adc23140d380060e3407a873c81830cbc00f409f80060cc4110880b0c82372484f838f193a08040c78e9900fa10ec18a88210b624592046d235000501ae724800280770bec53c40358d360a144444033800603fc8b98171058e472a014c2810f09007e00f803300e9007e0198adb003e00d40198ab7139e024456b401f80662b6c0198ad3006a00cc01d801f156e273c56a82850335007e001801f145620fc0058028807720fc01a8033003e1bf43b8806b156e273c56682850b7a223444483df07c226344bf88fd0076203c0a683ad006e1542035c003003e30e43e386eb107e350c014c003006a00cc47e801f156e2a34565803b101e152c0468a751286183402580291fea131c395860f1b8101766b586cc806b00cc56d803315a6007c044803326422b5436e8cdb1732203414a40338006007c01a816702b2030415d817700d62ecc20b8331071a033c2288bcd1e0a08bc64e826903f6088401982de806b007c01a8ac900ba030404f8af921160f5c066c0030556035c843860b019e2a1a04fc0cd013e016e001860f1ce2290c069805b0ed9033658b8b21258e2c740fe8889111649c463686dd075618a443f405d819a00d45908ac91ff627cc00f805d15f23f5481a842d00062be41c6833113e62c5c05583c315d62a1c7828093153e390c525804b03f611b412f8c3d0466036c2f2409380060e341e18f050d1a02ac19882211b92053c4af9143193a0414502866501260dfa069c4bb00f61bac3e8813f0175034604e853f14c20dfa05dc0031a223a3a03cc003119a0e3403c81cd0cd24e344559398806b000c00f803500d602ec060838d019e3c1406883cb00e6215c20b887081a3000c1c680cf1e0a1bf43b880330e7e01840488ae715ea2eac7ea908b21b60f7c4c640338006)) (q (ReplayFast.packedGroup 6 0xe0c0104011800201ac00680010d3601d4008803301350046009800d002200cc566800103160b1403a90db0d350036001800100260e0c00f873d001a2314347879100321db4844825105e61da200cc07701a500360018001003e004c006842b00320e0c4628c610fa60b146fa4021800602bc445401f8006000400983830662306c0068021238a000c0008331007e1a3c39e822f08562924855801f23b2009406181670562122a012c00f000600042158107118a1f4c6b2933880430004033869a801b000c668800180260e0c006800120920084001833100c9008600680210003000c00680130706004456d8331004a00bc1108dc9213e0f3c100818f15a6043484e82c30002015c25e82710e2608bc1ec40018006004c0068011005e00941c182210662327456d800105421bac74c89f7171d00be001800d000201448f491e321da22c40418003001a000402891e923c643b44588226804b000c009800d00220e0c01282211b92202c84f822909d6040402b8095144e0432012c003001a000402891e923c6038c01240118c12000a006c003005e004c067803700220cc400683831e0a0064000804f06d6138c34a8603193a047404082230a7222e41bf810522260614155403995220e2c53c4037800600440098383005e033c0068f0514961bb40394011801a00bc00080130706033c03c8019002200e47058037000203a407090db13f22e4c3d880b105f500de001804f0d2a0cc40ee876f014a03fc40d8739023a1934184400d8006004c1c183311cee00342e7807b05a500360178013006e003400c403980324a2c1c5822a806f000c0178013070602b2017c003007200041e7803d006e00bc0be827f014a0822017c03d000200e401b800323d2105c198920b079e00bc02c8c4b022500de00191e9082e0f3c198814f012e091c07380370eba13642d78d9b088611143a780870fe6394c0fd86cd04b2193445280e4807b000c01c8195012d00e6001804700de427c1fe91ad07fe372411083310002004c1c186090126053c9648573213a327401c801f1e66488415c8a05007a111c22284c70b321b342e6808104de059a023c00300de427c8d683ff000201a4307804680df000416880cf00de000c116833104a6053c01c801f013a15d4286807f02ce05640618147057607dc125829b101e122c0d38a3680ff08b46b8857512020a1c042807f07920f2c95686590f71021632885bd012242c4585407f8006281c29e86690cca03ac18f406f8006004c00080cf06620e0c73b809900f619d409f876700ae1a8c0964059a3e64e7a023c0031b921a0425d8047017500760018241194d0006001801d06620004009838300b24124032cead05e243b46cb811917aa036202cc003018247a48f18025810643b4458401d8002004c1c180030662009402c801d009e027440e84e30d2a244c67480c901fd013e0018331075d0066045838b033d0036001801106620e0c05980190ce62a62000c00100260034824802980060bc4657400d800201d400180290662000400983830c1200343b0808d213e08846e48f0512be1bb413582010452063c1219221140a01f457e90ed1afe1404473400d80022b6c5698029001a24040274045959a182c53a400d95a6094c0328901008a2b2c0078ab715a22b3436a8b87135227e47ea9373197a266c398800d03ae229c0d083b6808b011430a8ad51c720cf2032c0030c12181439f833d008a131c52a8ad48053004c00083830051013e0378ab68053000c19882970c1e1dd4738808506ca043418a8273047e090c3bb40218006004c82486c305e210f401090ed1b2e0464252400180260e0c00080cf033e0e2c0458029000612dc0b38159028e01640be8319119a11a461880c3009e076466d822f04e607ec125404f919a3ebc439879d1b1d00a60008013019e067c1c5808b06320e0c466846900060cc40a7850c80232a541c58a7c8003000c01488cd00260e0c6188059019e01e4032801100021dac027879d058a02d44368311102e007a000c003019e015402c861503263b9c970807f000215b48d682db02ea47ea03fc0030c2a064c77380cf00aa4b844668c7f16aa00e49cc8fa9271a12a45254079953e0e2c543406580060164062807f01561dac34680791862233400983831112222c32683d70d9a01941888317089e007c03e84510a5e0344128406590ea07842314029800612dc18c88cd00260e0c1988059016a11a40a7850d00522c5c58781b3137100a60018059063212dc05a8029009f240444490db0cae2aec57781d515e100a60018331029e007c02c84b7063202d446680ab1112222c32683d7140e27446c18417114a455c7558c951d69007e00192410dc5004e00f85a9005201d40278029002605dc0328159003e000c1e7808903b20b54001838d06622f34228843d021608bc14e8cc705bd013e014807500520564009817700ca013c102801f014b000c19880f9005e1dba041c003071e091c8f181bb0e32015c173811c80cb007c077804f0052004c0ac8083003e01940be85bd0262030c0bb81d904ce0b2c9a48e2680cb007c014801302ee05644d8813103b1013e014801302ee056405e81e88027029401480750052007c02c817d00ca03340a3827f0c0e16f473782831756033c13f8147018620fc0f7819f00ae) (ReplayFast.packedGroup 6 0x1c39c864d00021d6c34680130f0e406c40f86191291006e5468ad100362b52001c0090e76222432680070002011c0018f3a8023001c01480010746004470580210e761ce44458e0902fe0074012802d0caa2bbc579801b1521009601480110042007402a80070e76222c39c817f0c9a382400083a30f0e007c32c807f055e0acc02d920f14fa2a5473a8ae0803b00a40038e0b0e76222c39c817f1c12000401e83a30eb600945a7801d005a196403f82a500f2058c0b2881f0de639042e5874b09be302405240218042001c40980290022382c0008275132600b456e803915f2275c53c8a91005e1e746ca888b111205b432a88f7014500be378803d00be0f12010c029000e00447058001169e00b413a40118012001c01888cd00221cec000803d0052183c05b8195002e2224633864d037e3cec07b80d715022a640998ae4803702fc03f4011800200f404388cd015d002600092a1000f001c00080270012001c34d8011013600040148047007a02542128105002b006c26080b08023000401080c5000d0026197800780020e8c008873b1b06001c03d92ad111205fc48088111ac201fa003c0070022360c39d80010746222c48087390caa195c03e400780221cec00a8029000e2224326888b1b061a34004801f192a2b9475a8040805700041d18af9011e2bc200ac0111b061cec4448901002a001e6c1873b160e2c3c5849279000e34c200ac88b0b8e0552008c02900220a9c00a802b045a182c016402b806a00560088001008e005434680e3007e0a4c44480e10c9a1654065801316a20862008c02b002200bc01d802d159900ee0148044805f000406f8015007e0a4c04540119202000401e8011005609d405c88cd005e010c0148047111222343ce82b70076064c2dc86151f5e005c05386cf0302316c22f808280770044015883f00521cfc3b5802d007603cc01c8af915de2bc45488add032e23f4025917711d900be00082750052193432886550cae275c53c803915f22bbc5788a91119a077c0178adc8057000401580358c1e02440008029008e3ee40688e47018100ae023802b01be01ac4d2808b01960a4c180402f9f0e028a00cc03d05ee202404c401180020064013801100321a6c0c5802f0ca200b40148e790c16345c53e402f802200640c5869b0002275c57a89fd15de26cc57882391a2e195c207888b102238bc1eb828b0a8a065c41684368033006439d8035002200a4000804700460284885801711160f5c39c8acd0c9a194441d858d0c8a14e40828165005e013a00cc02900320a9c008822d0c16000401680232216032c32680e31111006600c803500220004023802301662b34843908b01ae0f5c02440b38002008c8858047014200a4286873e80330064000402d8ca200b44444035800200445a780351b061cec00083a31112196c32c8901111601f603f881105522c1c5878b0924f249c201ac00100222d3c01a90db0002010c69380ca8087108414c80a4806b00040088b4f00521e7401a802d0c1601f49458a86805b16f43288001074622342eb82b7005a1564021407d88f21cfa01ac0010f3a005401e803506264b62008c07d002202cc013800081670004010c04711061bdc0598a331111004603e80210022360c067807b96162c1c58780051611008603e807b1b06008406380cf8c1e033a063cd83161e2c2493c80c6819f2224326814a804300046c1807d008e008c885883b00421ff45849279008101ee067807d04a6000403d888b15a2222432b86550c9a241406d40cf80fa000402380ab010a2224326860f017501f639d80118002011c01180111ade166c37b80cf06f602cc1de407b808e01ec01580df00d601f44d281d2801f003c54840e595e22be40028af281c7011c3ce8207002a0a4c01f859501c31be41e9400f801e0572051c00f0145000e081800281b7003c4da40d995fa000a069ca1f000503460b08002819f2b7c00140cda13e000a064c857000503160078106818306c400140bd9872000a05dc39b000502d64e8800281674d9400140b18946000a057c581000502b66c480028157052400140a594be000a04fc2ab000502763c78002813348b400140978d02000a04acbd10005024e8cb8002812339c4001408ba1fe000a043c3210005021604c80028107032400140819b92000a03fc00f11f501ee0ab800280f344e400140779722000a039d1e3000501c68f4800280df3c14001406d801e238a035d08d000501a664e800280cf0fd40014065a122000a02ccdc50005015e1c6800280a30d7c001404f86da000a024c3670005011e1998002807f0fcc001403d87d6000a01bc223000500d610e800280670884001402f8426000a012c3990005008e1c78002803f3824577806d02a90066001833302ae037c45c8023019601c44f640138d1a1632008c00304260cfa006c0fb13d50006001801307060004006801120920cc401280190442372484f8229031e0f5c08682c300922f2c56a801f005e378456b402f8006372484f818f213a080411082290ec22bf404f84bc803f21940014019804a00345688019005e2b5c3d8801e805f000c00680250032004c5688331070602cc5fb8ad50c9a01cc7238adf26ca08048af4025801a01d200fc00d006a000200cc0030002062c39d8013001a2b4456a86d70662))) (q (q (ReplayFast.packedGroup 4 0x460238d6f24de1bb4135816501aa024c3f48011019201444274011813a036463d82888017001c001800100162bc457c8e81251e228c3968685066d002e004800300520004005860f0122060c3f482d30cea00dc03b90a101a5003e000803d00521ecc04f40098002002400180590b8e00a402b806f01910036014806100020e8c32885bd21160bec4448fe10f5a156403640098006000402c800700c600aa003c089000700242d4800302ce000c004800d02ee001c03a80c30002011c01e8425079a09f413c8029000202540828425007a011c00a81d8801b00040548009800601d40048007000200f42f9801a8013001c00688cd0011003600180c302ce1b540ac8001074607dc15d829b0e5a069c2c18a3d12a50026000803d0036107c05a4007800601d4000860f0032011c05580850cea02ea001c00100060024013400380520044001800d002e002439c80070ca2003a003c0070006002439c8011255a0f5c00b864d0052077434680131e0e191400d81e500b9006e0148001078a0bdc02b81051012013a007c03915f22bbc0078af4802f001c0018001008e008c123807300e2442c0508417002e138c323939f0e761fcc45280f502250046008800900061ce414280090e76000c70487391116007c32c817f00020e8c008801b0012) (ReplayFast.packedGroup 3 0x11c0149049006601a404680bd1d3248dc56a400d8012000c0068383000600a40009049006602040668065012e0f5c25d8c24801b00041c18047007a012404b8d6e8017000401e802900ae019c04f806f10562f8a004c00301de0024001800b0b8e003456d80030b8e00340448004801b00a4000803d00b2015c033809f00de0b02005c0030112002400083a3001a002c4f98b17258e2c7459081fd111249c402985f10472037432b82ec801700240018089001600360728af480170024001808926321a14307800307220002002cad315aa001456b40098016002400180890b8e20fc00180010022171c01480450019)) (q (ReplayFast.packedGroup 1 0x140b38159000e076410d804c800b000c0148001008e00241c1800d000a02b40059048800b0034004800f15b62b4c00880070009004600183830002) (ReplayFast.packedGroup 0 0x40018007004d000e0028003001e01d2001c00301de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2431407 : (runProg 6 (evenMask 217) (s2431407,get4 s2431407 0) p2431407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h52 h58 h59 h60 h61 h64 h91 h105 h107 h112 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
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
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2431407 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2815,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z854,Z3944,Z854,Z854⟩,Z1520,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u7 Z286 7),(R u121 Z2943 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z4027,Z1022,Z1022⟩,(R u65 Z1670 65),Z2374⟩,⟨⟨Z466,Z3390,Z466,Z466⟩,⟨(R Z1184 u32 32),Z4136,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1829,Z2548⟩,⟨⟨(R u70 Z661 70),Z3743,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u91 Z1374 91) u123 123),(R u7 Z1974 7),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3966,Z886,Z886⟩,Z1562,(R u112 Z2267 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3231,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1055 u69 69),Z4049,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1715,(R u107 Z2420 107)⟩,⟨⟨Z527,Z3472,Z527,Z527⟩,⟨Z1215,Z4164,Z1215,Z1215⟩,Z1863,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3817,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1427 u124 124),Z2017,Z2755⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3984,Z928,Z928⟩,Z1614,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z383 1),(R u112 Z3298 112),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1095 70),Z4084,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1743,(R u112 Z2473 112)⟩,⟨⟨Z577,Z3547,Z577,Z577⟩,(R u121 Z1261 121),(R Z1900 u69 69),Z2630⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3904,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1460,(R u57 Z2074 57),Z2776⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2898,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z4006,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1634,(R Z2353 u48 48)⟩,⟨⟨Z433,Z3327,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4106,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1786 107),(R u57 Z2503 57)⟩,⟨⟨Z619,Z3641,Z619,Z619⟩,Z1312,(R u70 Z1938 70),Z2686⟩,⟨⟨(R u1 Z808 1),Z3926,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,Z2154,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3948,Z863,Z863⟩,Z1526,Z2238⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1031,Z4032,Z1031,Z1031⟩,(R u65 Z1682 65),Z2398⟩,⟨⟨Z473,Z3417,Z473,Z473⟩,⟨Z1191,Z4148,Z1191,Z1191⟩,Z1834,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3750,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u60 Z1391 60),(R u71 Z1988 71),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2845,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3970,Z895,Z895⟩,(R u91 Z1566 91),Z2281⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z4054,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,(R u107 Z2425 107)⟩,⟨⟨(R Z551 u140 140),Z3491,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1226 57),(R Z1875 u5 5),Z2594⟩,⟨⟨(R u71 Z714 71),Z3854,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1431,(R Z2036 u48 48),Z2759⟩⟩,⟨⟨⟨Z141,(R (R (R Z2884 u52 52) u64 64) u184 184),Z141,Z141⟩,⟨(R u91 Z935 91),(R Z3990 u32 32),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1618,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3305,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,(R u112 Z2483 112)⟩,⟨⟨Z590,Z3602,Z590,Z590⟩,Z1277,(R u6 Z1909 6),(R Z2641 u123 123)⟩,⟨⟨Z777,Z3908,Z777,Z777⟩,Z1468,Z2119,Z2781⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2903,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z984,Z4012,Z984,Z984⟩,Z1638,(R u112 Z2359 112)⟩,⟨⟨Z442,Z3353,Z442,Z442⟩,⟨(R u71 Z1146 71),Z4111,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,(R u121 Z2516 121)⟩,⟨⟨(R Z628 u69 69),Z3647,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1319 u122 122),(R u70 Z1946 70),(R Z2695 u124 124)⟩,⟨⟨(R u65 Z824 65),Z3930,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1505 u32 32),(R Z2165 u105 105),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,(R Z3954 u32 32),Z872,Z872⟩,Z1531,(R u107 Z2251 107)⟩,⟨⟨(R u71 Z302 71),Z3199,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z4037,Z1037,Z1037⟩,Z1695,(R u112 Z2411 112)⟩,⟨⟨(R u91 Z503 91),Z3427,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1198,Z4153,Z1198,Z1198⟩,Z1842,Z2570⟩,⟨⟨(R u70 Z677 70),Z3757,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1404 91),(R u71 Z1997 71),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2850,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z899,Z3976,Z899,Z899⟩,(R u91 Z1571 91),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z4059,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,(R u112 Z2464 112)⟩,⟨⟨Z556,Z3505,Z556,Z556⟩,(R u121 (R u91 Z1246 91) 121),Z1881,(R (R Z2617 u52 52) u179 179)⟩,⟨⟨(R u71 Z723 71),Z3896,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1449 u157 157),Z2043,Z2764⟩⟩,⟨⟨⟨Z164,Z2889,Z164,Z164⟩,⟨Z947,Z3994,Z947,Z947⟩,Z1622,Z2335⟩,⟨⟨(R u65 Z408 65),Z3317,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1116 7),(R Z4095 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1772 u43 43),(R u112 Z2487 112)⟩,⟨⟨(R Z602 u5 5),Z3609,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1918 6),(R Z2646 u123 123)⟩,⟨⟨Z786,(R Z3914 u32 32),Z786,Z786⟩,(R Z1478 u125 125),Z2128,Z2785⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2908,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z4016,Z998,Z998⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨Z450,Z3376,Z450,Z450⟩,⟨(R u71 Z1153 71),Z4117,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1812,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z641 6),Z3668,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1356 91),(R u70 Z1951 70),Z2700⟩,⟨⟨(R u65 Z832 65),Z3936,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1511,(R Z2169 u122 122),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2836,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3958,Z878,Z878⟩,Z1549,(R u107 Z2258 107)⟩,⟨⟨(R u71 Z310 71),(R Z3208 u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z4043,Z1045,Z1045⟩,Z1704,(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3446,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨Z1207,Z4158,Z1207,Z1207⟩,Z1850,Z2580⟩,⟨⟨(R u7 Z691 7),Z3810,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1412,(R u71 Z2003 71),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2856,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z919 u27 27),Z3980,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1576,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z373 1),(R (R Z3263 u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z4078,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1733,(R u112 Z2468 112)⟩,⟨⟨Z569,Z3521,Z569,Z569⟩,(R u121 (R u91 Z1255 91) 121),Z1889,Z2623⟩,⟨⟨(R u71 Z730 71),Z3900,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1453 u61 61) u157 157),(R u112 Z2054 112),Z2768⟩⟩,⟨⟨⟨Z190,Z2893,Z190,Z190⟩,⟨Z957,Z4002,Z957,Z957⟩,Z1627,Z2346⟩,⟨⟨Z424,Z3321,Z424,Z424⟩,⟨(R u7 Z1124 7),(R Z4100 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1778,(R u57 Z2496 57)⟩,⟨⟨Z612,Z3632,Z612,Z612⟩,Z1296,(R u6 Z1924 6),Z2679⟩,⟨⟨(R u1 Z800 1),Z3918,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,(R (R Z2140 u58 58) u170 170),Z2790⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2926 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z4021,Z1002,Z1002⟩,(R u1 Z1655 1),(R u112 Z2368 112)⟩,⟨⟨Z457,Z3384,Z457,Z457⟩,⟨Z1163,Z4122,Z1163,Z1163⟩,(R (R Z1824 u52 52) u164 164),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z648 6),Z3691,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u91 Z1370 91) u123 123),(R u7 Z1967 7),Z2706⟩,⟨⟨Z840,Z3940,Z840,Z840⟩,Z1516,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2817,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3945,Z856,Z856⟩,Z1522,(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨(R u7 Z287 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z4028,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2380⟩,⟨⟨Z468,Z3412,Z468,Z468⟩,⟨(R Z1187 u32 32),Z4138,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1830,Z2551⟩,⟨⟨(R u70 Z664 70),Z3746,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,(R u7 Z1976 7),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3967,Z889,Z889⟩,Z1563,Z2276⟩,⟨⟨Z315,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z315,Z315⟩,⟨(R Z1056 u69 69),(R Z4050 u32 32),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1716,(R u107 Z2421 107)⟩,⟨⟨Z537,Z3475,Z537,Z537⟩,⟨Z1216,Z4167,Z1216,Z1216⟩,Z1866,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3818,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,Z2023,Z2756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z929 91),Z3987,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1615,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z385 1),Z3299,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z4085,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,(R u112 Z2474 112)⟩,⟨⟨Z578,Z3550,Z578,Z578⟩,Z1269,(R Z1901 u69 69),Z2633⟩,⟨⟨Z768,Z3905,Z768,Z768⟩,Z1462,(R u57 Z2081 57),Z2777⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2899,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R Z977 u52 52) u148 148),Z4007,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1635,(R u112 Z2356 112)⟩,⟨⟨Z434,Z3328,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4107,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u107 Z1789 107),(R u57 Z2505 57)⟩,⟨⟨Z622,Z3642,Z622,Z622⟩,Z1316,(R u70 Z1940 70),Z2689⟩,⟨⟨(R u1 Z811 1),Z3927,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2158,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3951,Z866,Z866⟩,Z1528,(R u60 Z2239 60)⟩,⟨⟨(R u7 Z297 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,(R u65 Z1685 65),(R (R Z2404 u43 43) u48 48)⟩,⟨⟨Z474,Z3422,Z474,Z474⟩,⟨Z1193,Z4149,Z1193,Z1193⟩,Z1837,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z3752,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u60 Z1395 60),(R u71 Z1991 71),Z2732⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2846,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3971,Z896,Z896⟩,(R u91 Z1567 91),Z2283⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3246,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z4056,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,(R u107 Z2427 107)⟩,⟨⟨(R Z552 u140 140),Z3495,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1234 57),(R Z1876 u5 5),Z2613⟩,⟨⟨(R u71 Z717 71),Z3866,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1433,Z2038,Z2760⟩⟩,⟨⟨⟨Z161,(R (R (R Z2885 u52 52) u64 64) u184 184),Z161,Z161⟩,⟨Z937,Z3991,Z937,Z937⟩,Z1619,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),(R u112 Z3306 112),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),(R Z4090 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,(R u112 Z2484 112)⟩,⟨⟨Z596,Z3603,Z596,Z596⟩,Z1280,(R u6 Z1912 6),(R Z2642 u123 123)⟩,⟨⟨(R u112 Z778 112),Z3911,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1471,Z2122,Z2782⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2904,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,Z4013,Z986,Z986⟩,Z1639,Z2360⟩,⟨⟨Z443,Z3372,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4112,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1803,(R u121 Z2519 121)⟩,⟨⟨(R Z630 u69 69),Z3651,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1320 u122 122),(R u70 Z1947 70),(R Z2697 u124 124)⟩,⟨⟨(R u65 Z826 65),Z3931,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1508,(R (R Z2166 u105 105) u122 122),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3955,Z873,Z873⟩,Z1532,(R u107 Z2253 107)⟩,⟨⟨(R u71 Z303 71),(R (R Z3205 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,Z4039,Z1039,Z1039⟩,Z1696,(R u112 Z2412 112)⟩,⟨⟨(R u107 Z504 107),Z3441,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1200,Z4154,Z1200,Z1200⟩,Z1846,Z2571⟩,⟨⟨(R u70 Z679 70),Z3767,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1406 91),(R u71 Z1999 71),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2853,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3977,Z902,Z902⟩,(R u91 Z1572 91),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z4061,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,(R u112 Z2465 112)⟩,⟨⟨Z563,Z3506,Z563,Z563⟩,(R u121 Z1249 121),Z1883,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3897,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1450 u61 61) u157 157),(R u112 Z2045 112),Z2765⟩⟩,⟨⟨⟨Z187,Z2890,Z187,Z187⟩,⟨Z951,Z3997,Z951,Z951⟩,Z1623,Z2336⟩,⟨⟨(R u65 Z411 65),Z3318,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1118 7),(R Z4096 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u107 Z1774 107),Z2488⟩,⟨⟨Z607,Z3610,Z607,Z607⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1920 6),Z2674⟩,⟨⟨Z792,Z3915,Z792,Z792⟩,(R Z1479 u125 125),Z2130,Z2786⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2909,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,Z4018,Z999,Z999⟩,(R u1 Z1649 1),Z2365⟩,⟨⟨Z451,Z3378,Z451,Z451⟩,⟨(R u71 Z1155 71),Z4118,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1820 u52 52) u164 164),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z642 6),Z3670,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1360 91),Z1952,Z2701⟩,⟨⟨(R u65 Z834 65),Z3937,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,(R u107 Z2201 107),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3961,Z880,Z880⟩,Z1550,(R u112 Z2260 112)⟩,⟨⟨(R u71 Z311 71),(R (R Z3209 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z4044,Z1048,Z1048⟩,Z1705,(R u112 Z2416 112)⟩,⟨⟨(R u107 Z513 107),Z3469,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1210,Z4160,Z1210,Z1210⟩,Z1851,Z2583⟩,⟨⟨(R u7 Z694 7),Z3811,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1413,(R u71 Z2004 71),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2857,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z924 u27 27),Z3981,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1578 91),Z2304⟩,⟨⟨(R u1 Z376 1),Z3292,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,(R u112 Z2469 112)⟩,⟨⟨Z574,Z3524,Z574,Z574⟩,(R u121 (R u91 Z1257 91) 121),Z1890,Z2624⟩,⟨⟨(R u71 Z732 71),Z3901,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1454 u61 61) u157 157),Z2060,Z2770⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2895,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,Z4003,Z963,Z963⟩,Z1628,Z2348⟩,⟨⟨Z425,Z3322,Z425,Z425⟩,⟨(R u7 Z1126 7),(R Z4101 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 Z1780 107),(R u57 Z2497 57)⟩,⟨⟨Z613,Z3633,Z613,Z613⟩,Z1300,(R u6 Z1925 6),Z2680⟩,⟨⟨(R u1 Z802 1),Z3921,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R (R Z2141 u58 58) u170 170),Z2791⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2927 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z4023,Z1003,Z1003⟩,(R u1 Z1656 1),(R u112 Z2369 112)⟩,⟨⟨Z459,Z3385,Z459,Z459⟩,⟨Z1167,Z4133,Z1167,Z1167⟩,(R (R Z1825 u52 52) u164 164),Z2537⟩,⟨⟨(R u6 Z650 6),Z3694,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1371 91) u123 123),(R u7 Z1968 7),Z2707⟩,⟨⟨Z845,Z3941,Z845,Z845⟩,Z1517,(R u107 (R Z2218 u105 105) 107),Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3946,Z858,Z858⟩,Z1523,Z2223⟩,⟨⟨(R u7 Z292 7),Z3158,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),Z4030,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1676 65),Z2382⟩,⟨⟨Z469,Z3413,Z469,Z469⟩,⟨(R Z1189 u32 32),Z4139,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1831,Z2560⟩,⟨⟨(R u70 Z667 70),Z3747,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,(R u7 Z1977 7),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨Z35,Z2843,Z35,Z35⟩,⟨Z892,Z3968,Z892,Z892⟩,Z1564,Z2278⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z4051,Z1057,Z1057⟩,Z1717,Z2422⟩,⟨⟨(R Z548 u140 140),Z3488,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u57 Z1223 57),Z1869,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3823,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1429,(R Z2033 u48 48),Z2757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z3988,Z931,Z931⟩,Z1616,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),(R u112 Z3300 112),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z4086,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1745,(R u112 Z2476 112)⟩,⟨⟨Z579,Z3555,Z579,Z579⟩,Z1274,(R Z1902 u69 69),Z2636⟩,⟨⟨(R u112 Z772 112),Z3906,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1465,(R u57 Z2083 57),Z2778⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2901,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z4008,Z978,Z978⟩,Z1636,(R u112 Z2357 112)⟩,⟨⟨Z437,Z3351,Z437,Z437⟩,⟨(R u71 Z1142 71),Z4108,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1795,(R u57 Z2506 57)⟩,⟨⟨Z625,Z3644,Z625,Z625⟩,(R Z1317 u122 122),(R u70 Z1941 70),Z2692⟩,⟨⟨(R Z814 u145 145),Z3928,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1500,Z2161,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3952,Z868,Z868⟩,Z1529,(R u60 Z2243 60)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,(R Z4035 u32 32),Z1034,Z1034⟩,(R Z1687 u105 105),(R u112 (R u107 Z2409 107) 112)⟩,⟨⟨Z475,Z3424,Z475,Z475⟩,⟨Z1194,Z4151,Z1194,Z1194⟩,Z1839,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),Z3754,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1402 91),(R u71 Z1993 71),Z2733⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2847,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3972,Z897,Z897⟩,Z1569,Z2287⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3247,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z4057,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,(R u112 Z2462 112)⟩,⟨⟨(R Z553 u140 140),Z3500,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1235 57),(R Z1878 u5 5),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z720 71),Z3868,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1434,(R u112 Z2039 112),Z2761⟩⟩,⟨⟨⟨Z162,Z2887,Z162,Z162⟩,⟨(R u91 Z939 91),Z3992,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1620,Z2329⟩,⟨⟨(R u65 Z402 65),(R u112 Z3310 112),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1105,(R Z4091 u32 32),Z1105,Z1105⟩,(R Z1768 u43 43),(R u112 Z2485 112)⟩,⟨⟨Z599,Z3606,Z599,Z599⟩,Z1286,(R u6 Z1914 6),(R Z2644 u123 123)⟩,⟨⟨(R u112 Z781 112),Z3912,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1476 u125 125),Z2124,Z2783⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2906,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z4014,Z990,Z990⟩,Z1640,Z2361⟩,⟨⟨Z446,Z3373,Z446,Z446⟩,⟨(R u71 Z1150 71),Z4114,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1804,(R u121 Z2522 121)⟩,⟨⟨Z633,Z3661,Z633,Z633⟩,(R Z1321 u122 122),(R u70 Z1949 70),(R Z2698 u124 124)⟩,⟨⟨(R u65 Z828 65),Z3932,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1509,(R (R Z2167 u105 105) u122 122),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2834,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3956,Z875,Z875⟩,Z1533,(R u112 (R u107 Z2254 107) 112)⟩,⟨⟨(R u71 Z308 71),(R (R Z3206 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1698,(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨(R u91 Z506 91),Z3443,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1202,Z4156,Z1202,Z1202⟩,Z1847,Z2573⟩,⟨⟨Z682,Z3769,Z682,Z682⟩,(R u91 Z1407 91),(R u71 Z2000 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2854,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3978,Z905,Z905⟩,(R u91 Z1573 91),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z368,(R (R Z3260 u123 123) u125 125),Z368,Z368⟩,⟨(R u6 Z1076 6),Z4062,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,(R u112 Z2466 112)⟩,⟨⟨Z564,Z3517,Z564,Z564⟩,(R u121 Z1251 121),Z1884,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3898,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1451 u61 61) u157 157),(R u112 Z2048 112),Z2766⟩⟩,⟨⟨⟨Z188,Z2891,Z188,Z188⟩,⟨Z952,Z3998,Z952,Z952⟩,Z1624,Z2337⟩,⟨⟨(R Z417 u105 105),Z3319,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1120 7),(R Z4097 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1775,(R u57 Z2490 57)⟩,⟨⟨Z609,Z3611,Z609,Z609⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1921 6),Z2676⟩,⟨⟨(R u1 Z795 1),Z3916,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1480 u125 125),Z2135,Z2787⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2910,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,(R Z4019 u32 32),Z1000,Z1000⟩,(R u1 Z1650 1),(R u112 Z2366 112)⟩,⟨⟨Z453,Z3380,Z453,Z453⟩,⟨(R u71 Z1156 71),Z4119,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1822 u52 52) u164 164),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z644 6),Z3689,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1362 91),Z1958,Z2703⟩,⟨⟨(R u65 Z835 65),Z3938,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1513,(R u107 Z2203 107),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2838,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3962,Z882,Z882⟩,(R (R Z1555 u27 27) u32 32),(R u112 Z2262 112)⟩,⟨⟨(R u71 Z312 71),(R Z3210 u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z4046,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,(R u112 Z2418 112)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3470,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨Z1212,Z4161,Z1212,Z1212⟩,Z1852,Z2586⟩,⟨⟨(R u7 Z695 7),Z3813,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,Z2005,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3982,Z925,Z925⟩,(R u91 Z1579 91),Z2311⟩,⟨⟨(R u1 Z377 1),(R u112 Z3293 112),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z4081,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1741,(R u112 Z2470 112)⟩,⟨⟨Z575,Z3545,Z575,Z575⟩,(R u121 (R u91 Z1258 91) 121),Z1892,Z2626⟩,⟨⟨Z735,Z3902,Z735,Z735⟩,Z1457,(R u57 Z2070 57),Z2771⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2896,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4004,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1629,(R Z2351 u48 48)⟩,⟨⟨Z428,Z3323,Z428,Z428⟩,⟨(R u7 Z1127 7),Z4102,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u107 Z1783 107),(R u57 Z2499 57)⟩,⟨⟨Z616,Z3635,Z616,Z616⟩,Z1301,(R Z1926 u166 166),Z2683⟩,⟨⟨(R u1 Z804 1),Z3922,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R (R Z2142 u58 58) u170 170),Z2792⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2928 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z4025,Z1004,Z1004⟩,(R u1 Z1658 1),(R u112 Z2371 112)⟩,⟨⟨Z460,Z3386,Z460,Z460⟩,⟨Z1170,Z4134,Z1170,Z1170⟩,Z1826,Z2541⟩,⟨⟨(R u6 Z651 6),Z3696,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u91 Z1372 91) u123 123),(R u7 Z1971 7),Z2712⟩,⟨⟨Z847,Z3942,Z847,Z847⟩,Z1518,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2819,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3947,Z860,Z860⟩,Z1525,(R u60 Z2237 60)⟩,⟨⟨(R u7 Z294 7),Z3178,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1028 u5 5),Z4031,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1679 65),Z2396⟩,⟨⟨Z472,Z3415,Z472,Z472⟩,⟨Z1190,Z4147,Z1190,Z1190⟩,Z1832,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3749,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u60 Z1390 60),(R u7 Z1978 7),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2844,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3969,Z894,Z894⟩,(R u91 Z1565 91),Z2280⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z4052,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1718,Z2424⟩,⟨⟨(R Z550 u140 140),Z3489,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1225 57),(R Z1874 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3825,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,(R Z2035 u48 48),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z933 91),(R Z3989 u32 32),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1617,(R Z2326 u125 125)⟩,⟨⟨(R Z391 u137 137),(R u112 Z3304 112),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1100 70),Z4088,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,(R u112 Z2482 112)⟩,⟨⟨Z580,Z3560,Z580,Z580⟩,Z1275,Z1905,Z2639⟩,⟨⟨(R u112 Z775 112),Z3907,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1466,Z2117,Z2780⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2902,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z4011,Z981,Z981⟩,Z1637,(R u112 Z2358 112)⟩,⟨⟨Z440,Z3352,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4109,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,Z2511⟩,⟨⟨(R Z627 u69 69),Z3645,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1318 u122 122),(R u70 Z1944 70),(R Z2694 u124 124)⟩,⟨⟨(R u65 Z821 65),Z3929,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1502 u32 32),(R (R Z2164 u105 105) u122 122),Z2800⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z870,(R Z3953 u32 32),Z870,Z870⟩,Z1530,(R u112 (R u107 Z2250 107) 112)⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z4036,Z1035,Z1035⟩,Z1693,(R u112 Z2410 112)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3425,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨Z1196,Z4152,Z1196,Z1196⟩,Z1841,Z2568⟩,⟨⟨(R u70 Z676 70),Z3756,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1403 91),(R u71 Z1994 71),Z2738⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2849,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3975,Z898,Z898⟩,Z1570,Z2289⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3257,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z4058,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,(R u112 Z2463 112)⟩,⟨⟨Z554,Z3501,Z554,Z554⟩,(R Z1237 u27 27),Z1880,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z3895,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1439,(R u112 Z2042 112),Z2762⟩⟩,⟨⟨⟨Z163,Z2888,Z163,Z163⟩,⟨(R u91 Z942 91),Z3993,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1621,Z2334⟩,⟨⟨(R u65 Z405 65),(R Z3312 u124 124),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,(R Z4093 u32 32),Z1110,Z1110⟩,Z1769,(R u112 Z2486 112)⟩,⟨⟨(R Z601 u5 5),Z3608,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1915 6),(R Z2645 u123 123)⟩,⟨⟨(R u112 Z784 112),(R Z3913 u32 32),(R u112 Z784 112),(R u112 Z784 112)⟩,(R Z1477 u125 125),Z2126,Z2784⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2907,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z4015,Z992,Z992⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨Z448,Z3375,Z448,Z448⟩,⟨(R u71 Z1152 71),Z4116,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1806,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z638 6),Z3663,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1354 91),(R u70 Z1950 70),(R Z2699 u124 124)⟩,⟨⟨(R u65 Z830 65),Z3935,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,(R (R Z2168 u105 105) u122 122),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3957,Z876,Z876⟩,Z1534,(R u112 (R u107 Z2256 107) 112)⟩,⟨⟨(R u71 Z309 71),(R (R Z3207 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,Z4042,Z1043,Z1043⟩,Z1701,(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨(R u107 Z507 107),Z3445,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1204,Z4157,Z1204,Z1204⟩,Z1848,Z2579⟩,⟨⟨Z686,Z3773,Z686,Z686⟩,(R u91 Z1409 91),(R u71 Z2002 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z88,Z2855,Z88,Z88⟩,⟨Z911,Z3979,Z911,Z911⟩,Z1575,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z370 1),(R Z3261 u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),(R Z4077 u32 32),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,(R u112 Z2467 112)⟩,⟨⟨Z565,Z3519,Z565,Z565⟩,(R u121 Z1252 121),Z1886,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3899,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1452 u61 61) u157 157),(R u112 Z2051 112),Z2767⟩⟩,⟨⟨⟨Z189,Z2892,Z189,Z189⟩,⟨Z954,Z4001,Z954,Z954⟩,Z1626,Z2339⟩,⟨⟨Z421,Z3320,Z421,Z421⟩,⟨(R u7 Z1122 7),(R Z4098 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u107 Z1777 107),(R u57 Z2493 57)⟩,⟨⟨Z610,Z3613,Z610,Z610⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1923 6),Z2677⟩,⟨⟨(R u1 Z798 1),Z3917,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R (R Z2138 u58 58) u170 170),Z2788⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2911,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z4020,Z1001,Z1001⟩,(R u1 Z1653 1),(R u112 Z2367 112)⟩,⟨⟨Z454,Z3382,Z454,Z454⟩,⟨Z1158,Z4121,Z1158,Z1158⟩,(R (R Z1823 u52 52) u164 164),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z647 6),Z3690,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1365 91),(R u7 Z1965 7),Z2704⟩,⟨⟨(R u65 Z837 65),Z3939,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1514,(R u107 Z2214 107),Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3965,Z884,Z884⟩,(R u91 Z1561 91),Z2264⟩,⟨⟨(R u71 Z313 71),Z3211,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4047,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,(R u107 Z2419 107)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3471,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨Z1213,Z4163,Z1213,Z1213⟩,Z1860,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3816,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,Z2011,Z2754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z926 91),Z3983,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1584,Z2317⟩,⟨⟨(R u1 Z382 1),Z3294,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1742,(R u112 Z2471 112)⟩,⟨⟨Z576,Z3546,Z576,Z576⟩,(R u121 Z1260 121),Z1895,Z2627⟩,⟨⟨Z739,Z3903,Z739,Z739⟩,Z1459,(R u57 Z2072 57),Z2775⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2897,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z4005,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1630,(R Z2352 u48 48)⟩,⟨⟨Z431,Z3325,Z431,Z431⟩,⟨(R u7 Z1129 7),Z4104,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,(R u57 Z2502 57)⟩,⟨⟨Z618,Z3639,Z618,Z618⟩,Z1307,(R u70 Z1935 70),Z2685⟩,⟨⟨(R u1 Z806 1),Z3925,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R (R Z2143 u58 58) u170 170),Z2793⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z4026,Z1013,Z1013⟩,(R Z1661 u161 161),Z2372⟩,⟨⟨Z463,Z3388,Z463,Z463⟩,⟨Z1176,Z4135,Z1176,Z1176⟩,Z1828,Z2547⟩,⟨⟨(R u6 Z653 6),Z3742,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u91 Z1373 91) u123 123),(R u7 Z1973 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z849,Z3943,Z849,Z849⟩,Z1519,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2431407 ok2431407)
