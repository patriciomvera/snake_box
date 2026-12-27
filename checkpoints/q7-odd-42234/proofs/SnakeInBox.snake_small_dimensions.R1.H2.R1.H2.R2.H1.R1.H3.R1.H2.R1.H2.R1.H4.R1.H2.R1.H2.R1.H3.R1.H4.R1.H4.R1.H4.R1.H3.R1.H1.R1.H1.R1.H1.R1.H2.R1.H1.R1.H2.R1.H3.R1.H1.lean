import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (lf 10994520702001000833058) (lf 118211393151171) (lf 15504007363)) (node (node (lf 99516339626131) (lf 3539285) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 761933) (lf 1117024664621465768)) (node (node (lf 981886983818403986) (lf 3539325) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279021593) (lf 51132995510293) (lf 8855513644349823500462)) (node (node (lf 12013854883) (lf 131954818023496) (lf 12013854883) (lf 12013854883)) (lf 8523341855) (lf 121510733439131) (lf 2089087))) (node (node (node (lf 368669) (lf 3424553) (lf 368669) (lf 368669)) (lf 1053944579064422562) (lf 128106595147973) (lf 13208364209916567371814)) (node (node (lf 1252047977422446610) (lf 3514795) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 1532083) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 12684894365) (lf 126454038577176) (lf 12684894365) (lf 12684894365)) (lf 94905178124558541550665754) (lf 990910679573102740) (lf 1153054011731607728)) (node (node (lf 99517413499043) (lf 128657222615126) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 68725718556749) (lf 141304359002361))) (node (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 7969930299079227113608) (lf 1071983720075411622)) (node (node (lf 101715094462613) (lf 3162479) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447589) (lf 132505178595533) (lf 69826572574827)) (node (node (lf 6375858207) (lf 136350717116456) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 999917878962176150) (lf 25233924152)) (node (node (lf 127005338443943) (lf 2080894) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 1135028616360984732) (lf 3416479))) (node (node (node (lf 12013756563) (lf 3211591) (lf 12013756563) (lf 12013756563)) (lf 12819226795) (lf 129207314784459) (lf 8121032745)) (node (node (lf 50031738740763) (lf 3539315) (lf 50031738740763) (lf 50031738740763)) (lf 12819161239) (lf 6107586579) (lf 132507192090831)) (node (node (lf 1297054836638056472) (lf 116560715481146) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 68723570810909) (lf 1117012018962432152) (lf 8523833451)) (node (lf 97318121824393) (lf 1630279) (lf 140202699579599) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 963883583378350274) (lf 1053968771877191842)) (node (node (lf 117108525703317) (lf 3473751) (lf 117108525703317) (lf 117108525703317)) (lf 131953275011240) (lf 14027432133) (lf 1925227)) (node (node (lf 4093878299) (lf 3441023) (lf 4093878299) (lf 4093878299)) (lf 12416524441) (lf 12544200348022960848916) (lf 1974385)) (node (node (lf 8338730055520019054755) (lf 117661971955796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819325103) (lf 120410684874907) (lf 1720444884831944766))) (node (node (node (lf 1679517) (lf 3244331) (lf 1679517) (lf 1679517)) (lf 368683) (lf 128107668906183) (lf 128108608643271)) (node (node (lf 14429659287) (lf 3457381) (lf 14429659287) (lf 14429659287)) (lf 12550824083) (lf 13893198023) (lf 1024107)) (node (node (lf 14832607389) (lf 138548666662936) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 1540282755446358038) (lf 1007667)) (node (node (lf 98967590576290) (lf 139652339056726) (lf 98967590576290) (lf 98967590576290)) (lf 5570617411) (lf 12839492372788570325020) (lf 141304291885304))) (node (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (lf 3154468903) (lf 8560262142083443753096) (lf 7047274569)) (node (node (lf 119307280490633) (lf 3309935) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163571348) (lf 131955422773452) (lf 69826572574799)) (node (node (lf 12819112095) (lf 109963242962996) (lf 12819112095) (lf 12819112095)) (lf 4094124061) (lf 119311441764553) (lf 141303956185273)) (node (node (lf 15503515811) (lf 138553901154406) (lf 15503515811) (lf 15503515811)) (lf 5167980613) (lf 52232909938719) (lf 3547567))) (node (node (node (lf 29138736029715) (lf 3162443) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 129207314768067) (lf 62129453998121)) (node (node (lf 102815008792731) (lf 3424633) (lf 102815008792731) (lf 102815008792731)) (lf 104465954029718) (lf 14295916739) (lf 132507192058031)) (node (node (lf 1335331) (lf 126456320278586) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 51133398278171) (lf 8255266875)) (node (lf 128104447402121) (lf 56630151028807) (lf 1144036915530088606) (lf 3490067)))) (node (node (node (node (lf 1122313) (lf 3178789) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 1035945575865442498) (lf 6644342821)) (node (node (lf 954848893111279762) (lf 3391835) (lf 954848893111279762) (lf 954848893111279762)) (lf 3557187603) (lf 1695823) (lf 131407411962059)) (node (node (lf 6241394717) (lf 92369177608216) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 121510599237781) (lf 141303419363561)) (node (node (lf 3557072931) (lf 128657088397396) (lf 3557072931) (lf 3557072931)) (lf 140200551866527) (lf 990912328639266970) (lf 141304358887615))) (node (node (node (lf 647199) (lf 3195187) (lf 647199) (lf 647199)) (lf 11879686315) (lf 128107132035269) (lf 128108608413863)) (node (node (lf 14429708439) (lf 3424615) (lf 14429708439) (lf 14429708439)) (lf 33538661834773) (lf 16040714439) (lf 1024113)) (node (node (lf 2214846487) (lf 109962437656616) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 119311441748119) (lf 1666398938913718322)) (node (node (lf 56628003282983) (lf 131956025983066) (lf 56628003282983) (lf 56628003282983)) (lf 14161584323) (lf 139103053766861) (lf 3162371))) (node (node (node (lf 82814444134824463330082835) (lf 3522881) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 58829979607107) (lf 62129454243881)) (node (node (lf 7969822190145161576596) (lf 3441009) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416606375) (lf 5839167571) (lf 69826438324303)) (node (node (lf 14966579355) (lf 1474612) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 119311441666201) (lf 140754200363192)) (node (node (lf 89464347826477860678582308) (lf 138554169589866) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 112713432342723) (lf 69825364418591) (lf 3178765))) (node (node (node (lf 29139004497941) (lf 3178833) (lf 29139004497941) (lf 29139004497941)) (lf 7583703087) (lf 1679437) (lf 136904835915977)) (node (node (lf 120409073885339) (lf 3539321) (lf 120409073885339) (lf 120409073885339)) (lf 3825639449) (lf 14430134419) (lf 131407411994831)) (node (node (lf 2886000675) (lf 138550948364346) (lf 2886000675) (lf 2886000675)) (lf 851282596235411612) (lf 104576584825608357357961242) (lf 1711436586065559612)) (node (lf 128104447385737) (lf 12027664488512367419458) (lf 843875) (lf 3162391)))) (node (node (node (node (lf 110512261243017) (lf 3227943) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654370) (lf 12101532530700077023240) (lf 1892455)) (node (node (lf 1237015) (lf 3342685) (lf 1237015) (lf 1237015)) (lf 1482931) (lf 7449731147) (lf 130857656139978)) (node (node (lf 10537361557) (lf 116558433779736) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 8117540287063797563540) (lf 141303419314353)) (node (node (lf 3557138469) (lf 139652204838996) (lf 3557138469) (lf 3557138469)) (lf 1441185969646010416) (lf 68725718605909) (lf 140754603065534))) (node (node (node (lf 1695919) (lf 3473717) (lf 1695919) (lf 1695919)) (lf 12685025453) (lf 128107668971721) (lf 1071984270166999238)) (node (node (lf 10330428900450345598996) (lf 3178861) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363446580124630417428) (lf 62127843418185) (lf 1024045)) (node (node (lf 4228112411) (lf 1376296) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 122609976631447) (lf 15168323762)) (node (node (lf 96218610196643) (lf 1917034) (lf 96218610196643) (lf 96218610196643)) (lf 15235342531) (lf 1135028616763703500) (lf 3227907))) (node (node (node (lf 14161191059) (lf 3178821) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 120410416455883) (lf 8121098345)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (lf 12416508055) (lf 6107619411) (lf 110620845065368920025317422)) (node (node (lf 8191210140627843104918) (lf 136351522422836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074909) (lf 136903762026649) (lf 8523849851)) (node (node (lf 97318121824421) (lf 139654083887216) (lf 97318121824421) (lf 97318121824421)) (lf 112163609419970) (lf 140202699612375) (lf 3293453))) (node (node (node (lf 10182836931263069331474) (lf 3391829) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11216124826914795126824) (lf 6241787981) (lf 136905372803241)) (node (node (lf 120409073868947) (lf 3391869) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119897) (lf 1744981) (lf 140203773452495)) (node (node (lf 11208532131) (lf 119860189937736) (lf 11208532131) (lf 11208532131)) (lf 1135011022027194524) (lf 122610379350227) (lf 140754468700348)) (node (lf 8560118005452542083208) (lf 127007083520195) (lf 7181492323) (lf 3408153))))) (node (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (lf 10994736874783114616866) (lf 127007486173379) (lf 15504007331)) (node (node (lf 117108525670547) (lf 3359063) (lf 117108525670547) (lf 117108525670547)) (lf 97318457409704) (lf 14027432139) (lf 1080992019110232232)) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (lf 12416622761) (lf 1531274456545771588) (lf 9372026984762365821102)) (node (node (lf 15235080355) (lf 136352864600136) (lf 15235080355) (lf 15235080355)) (lf 69823216705583) (lf 121510733373595) (lf 69826438225983))) (node (node (node (lf 630813) (lf 3457321) (lf 630813) (lf 630813)) (lf 1417261) (lf 119311039013063) (lf 13208337187768711561254)) (node (node (lf 87421443301523) (lf 3375461) (lf 87421443301523) (lf 87421443301523)) (lf 1466531) (lf 14027448519) (lf 925803)) (node (node (lf 14832378013) (lf 128653061865496) (lf 14832378013) (lf 14832378013)) (lf 94905178124558541550600218) (lf 1761367) (lf 1153054011328954544)) (node (node (lf 99517413531813) (lf 131955757547606) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 68725718556701) (lf 141304359002353))) (node (node (node (lf 3422724115) (lf 3440955) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 119307280507029) (lf 3211631) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447573) (lf 132505178595529) (lf 69826572574823)) (node (node (lf 86441664369572614550798358) (lf 138549740404776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 972895731106496662) (lf 206716307046456)) (node (node (lf 15503532199) (lf 128658296356966) (lf 15503532199) (lf 15503532199)) (lf 4899512387) (lf 1826911) (lf 3449251))) (node (node (node (lf 14161240211) (lf 3227975) (lf 14161240211) (lf 14161240211)) (lf 16040452267) (lf 120410416439491) (lf 7047028777)) (node (node (lf 50031738707987) (lf 3252619) (lf 50031738707987) (lf 50031738707987)) (lf 104465954128038) (lf 102157552558725185994768402) (lf 132507192090799)) (node (node (lf 10805821596) (lf 117660227125306) (lf 10805821596) (lf 10805821596)) (lf 103916399665325) (lf 1117012018828214424) (lf 8523833435)) (node (lf 128104984289447) (lf 47833655337027) (lf 140202699579551) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3178785) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 1035941177416278210) (lf 7047241765)) (node (node (lf 117110136316053) (lf 3490135) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 14832771277) (lf 7449960523)) (node (node (lf 6241361947) (lf 3473791) (lf 6241361947) (lf 6241361947)) (lf 16711622825) (lf 1531274456545656852) (lf 7584211025)) (node (node (lf 1351717) (lf 119860995244116) (lf 1351717) (lf 1351717)) (lf 12819325087) (lf 999920078253867210) (lf 1720444884026638398))) (node (node (node (lf 1679533) (lf 3309867) (lf 1679533) (lf 1679533)) (lf 401453) (lf 119310502125705) (lf 128108608643239)) (node (node (lf 10671546515) (lf 3506533) (lf 10671546515) (lf 10671546515)) (lf 1482805) (lf 14966972619) (lf 876621)) (node (node (lf 8117414157133615939732) (lf 139648178307096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 1540278906820018198) (lf 811091)) (node (node (lf 98967590600869) (lf 1785946) (lf 98967590600869) (lf 98967590600869)) (lf 97322144410151951708749891) (lf 121510733455565) (lf 141304291885296))) (node (node (node (lf 5570224147) (lf 3375425) (lf 5570224147) (lf 5570224147)) (lf 4228243499) (lf 1663051) (lf 7047274537)) (node (node (lf 119309428007061) (lf 3342703) (lf 119309428007061) (lf 119309428007061)) (lf 828761849185206420) (lf 131955422773448) (lf 69826572574767)) (node (node (lf 14966595743) (lf 116560312827956) (lf 14966595743) (lf 14966595743)) (lf 8389107771) (lf 136903762043093) (lf 141303956054201)) (node (node (lf 15503581351) (lf 139653412798566) (lf 15503581351) (lf 15503581351)) (lf 5704851525) (lf 69825364451407) (lf 3383707))) (node (node (node (lf 46730922074131) (lf 3195211) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 981897982156300482) (lf 136905372803303)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (lf 104465551376534) (lf 14295916691) (lf 140203907735759)) (node (node (lf 2617548835) (lf 128655343566906) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 52232909905947) (lf 8255135803)) (node (lf 97318121808009) (lf 56630687899719) (lf 1144036915530023070) (lf 3522835)))) (node (node (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 1646665) (lf 860229)) (node (node (lf 954862087250813074) (lf 3440987) (lf 954862087250813074) (lf 954862087250813074)) (lf 3959840803) (lf 5436465223) (lf 131407411962027)) (node (node (lf 4093878293) (lf 98966247473176) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 119311307415701) (lf 141303419363537)) (node (node (lf 29140078370853) (lf 131955623329876) (lf 29140078370853) (lf 29140078370853)) (lf 17114325167) (lf 999919527894007962) (lf 141304358756543))) (node (node (node (lf 148439304618014) (lf 3375413) (lf 148439304618014) (lf 148439304618014)) (lf 11611234469) (lf 128107668906181) (lf 131407143526567)) (node (node (lf 963857191877664914) (lf 3457383) (lf 963857191877664914) (lf 963857191877664914)) (lf 29140480991253) (lf 16040845519) (lf 925773)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 122610110881991) (lf 1859795)) (node (node (lf 56628003266595) (lf 138553095848026) (lf 56628003266595) (lf 56628003266595)) (lf 15235326147) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 12175256455500821782594) (lf 66527500755017)) (node (node (lf 7969822186296669536392) (lf 3457393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416606359) (lf 6107603027) (lf 69826438324271)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 136903762043033) (lf 140754200232120)) (node (node (lf 89464347826474012186542088) (lf 139653681234026) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111478853827) (lf 12913148743045081579550) (lf 3195149))) (node (node (node (lf 46731190542357) (lf 3342673) (lf 46731190542357) (lf 46731190542357)) (lf 3288703017) (lf 6241755211) (lf 136904835915945)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 8120639541) (lf 14698569923) (lf 131407411994799)) (node (node (lf 3422871587) (lf 139650460008506) (lf 3422871587) (lf 3422871587)) (lf 1135011022429913260) (lf 104576584825608357357895706) (lf 141304224522429)) (node (lf 128105521225897) (lf 12027736546106405347394) (lf 876643) (lf 3227927)))) (node (node (node (node (lf 11275534473) (lf 3309863) (lf 11275534473) (lf 11275534473)) (lf 1053937981860438178) (lf 12101532530700077006856) (lf 61029808365639)) (node (node (lf 47830433718291) (lf 3211615) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 6375989319) (lf 130857656139946)) (node (node (lf 12684861595) (lf 117657945423896) (lf 12684861595) (lf 12684861595)) (lf 34638576115739) (lf 990910679573217428) (lf 1153054011731804368)) (node (node (lf 10773132750418941878306) (lf 119861129461846) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1441185969646010400) (lf 51133398294557) (lf 140754602934462))) (node (node (node (lf 13825851550) (lf 3506485) (lf 13825851550) (lf 13825851550)) (lf 12684992677) (lf 119311039013001) (lf 1071984270166999206)) (node (node (lf 10330428896601853558792) (lf 3195245) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464594523139899412) (lf 1513254010252525640) (lf 13429788193594112835628)) (node (node (lf 6375596059) (lf 126455112319016) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 118211661586583) (lf 2039929)) (node (node (lf 11342766243) (lf 1966192) (lf 11342766243) (lf 11342766243)) (lf 14161633475) (lf 995415378645057692) (lf 3252619))) (node (node (node (lf 10403111059) (lf 3195205) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 129206509478091) (lf 7584161865)) (node (node (lf 32437539397651) (lf 3424627) (lf 32437539397651) (lf 32437539397651)) (lf 12819259559) (lf 5839151171) (lf 110621361578709332567638062)) (node (node (lf 2214846493) (lf 138550545711156) (lf 2214846493) (lf 2214846493)) (lf 8389107765) (lf 136903761928345) (lf 8389615723)) (node (node (lf 92919941079177) (lf 138555109113976) (lf 92919941079177) (lf 92919941079177)) (lf 116561655931074) (lf 122610245099679) (lf 3326221))) (node (node (node (lf 10182981046451145187346) (lf 3424597) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 97318524526761) (lf 663629) (lf 132506789159081)) (node (node (lf 837756402579759250) (lf 3416479) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 51132995625029) (lf 140203773452463)) (node (node (lf 11476967587) (lf 1638472) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 122610379350219) (lf 140754468700348)) (node (lf 8560118009301034123400) (lf 118211393167559) (lf 6913024067) (lf 3424537))))) (node (node (node (node (node (lf 548899) (lf 3244315) (lf 548899) (lf 548899)) (lf 96218878664867) (lf 127008023044291) (lf 15772442819)) (node (node (lf 117110136283283) (lf 3408215) (lf 117110136283283) (lf 117110136283283)) (lf 131953275027628) (lf 13758980293) (lf 1117020816129196200)) (node (node (lf 2214830107) (lf 3383707) (lf 2214830107) (lf 2214830107)) (lf 12416622745) (lf 1531274456545771540) (lf 9372026984762097385646)) (node (node (lf 12013887651) (lf 138551887888456) (lf 12013887651) (lf 12013887651)) (lf 69823216705567) (lf 122610245066907) (lf 1720444884832075870))) (node (node (node (lf 147339658756124) (lf 3162411) (lf 147339658756124) (lf 147339658756124)) (lf 3288703019) (lf 128107132035271) (lf 13208364209366475784230)) (node (node (lf 10268893331) (lf 3391845) (lf 10268893331) (lf 10268893331)) (lf 1466515) (lf 14966989007) (lf 8389533803)) (node (node (lf 12684861589) (lf 131951596797976) (lf 12684861589) (lf 12684861589)) (lf 94905178115550791936065562) (lf 52232641470535) (lf 1007715)) (node (node (lf 94569275629730) (lf 136353804124246) (lf 94569275629730) (lf 94569275629730)) (lf 5033730115) (lf 12839352759550854397980) (lf 141304358969585))) (node (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 8560262138234951729288) (lf 7584161895)) (node (node (lf 101715094462601) (lf 3244399) (lf 101715094462601) (lf 101715094462601)) (lf 103915996881045) (lf 132505178579145) (lf 62129856897103)) (node (node (lf 10805829787) (lf 139649252048936) (lf 10805829787) (lf 10805829787)) (lf 4094124085) (lf 999917878962077846) (lf 206716307046456)) (node (node (lf 11745419427) (lf 131956831289446) (lf 11745419427) (lf 11745419427)) (lf 46734412128323) (lf 52232909938767) (lf 3482023))) (node (node (node (lf 7748434236364146507923) (lf 3342663) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 129206509461699) (lf 66528037642313)) (node (node (lf 10404224882845128286226) (lf 3375481) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954128022) (lf 14430150867) (lf 140203907735783)) (node (node (lf 10805821592) (lf 119859250413626) (lf 10805821592) (lf 10805821592)) (lf 103916399665309) (lf 1794139) (lf 8523833403)) (node (lf 101716168335497) (lf 56629748359235) (lf 1144036915530088654) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3211553) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 1035945575462789314) (lf 811077)) (node (node (lf 117110136348821) (lf 3539287) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 14832738501) (lf 7181459499)) (node (node (lf 2214830101) (lf 3506559) (lf 2214830101) (lf 2214830101)) (lf 16711622809) (lf 121510330785941) (lf 7584210993)) (node (node (lf 29139809902627) (lf 1736788) (lf 29139809902627) (lf 29139809902627)) (lf 17114325179) (lf 999920078253867162) (lf 14093884496544365527102))) (node (node (node (lf 13691617436) (lf 3522863) (lf 13691617436) (lf 13691617436)) (lf 368677) (lf 128106595147913) (lf 131407277777095)) (node (node (lf 118208171532435) (lf 3359079) (lf 118208171532435) (lf 118208171532435)) (lf 31339638579237) (lf 16040714443) (lf 876589)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 1540282755446259734) (lf 811059)) (node (node (lf 1368103) (lf 126458467762266) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 139103053766869) (lf 141304291852528))) (node (node (node (lf 3422773267) (lf 3408193) (lf 3422773267) (lf 3422773267)) (lf 7449468971) (lf 58829979623499) (lf 66528037642343)) (node (node (lf 6789122479188201341064) (lf 3375473) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 131955422757064) (lf 69826438324327)) (node (node (lf 10671579287) (lf 117659824472116) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 119311441764505) (lf 136904835801273)) (node (node (lf 1035923583082487970) (lf 131957099724906) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 5704884293) (lf 69825364451359) (lf 3178761))) (node (node (node (lf 46731190509587) (lf 3244363) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 1053955576194228418) (lf 132506789404873)) (node (node (lf 102814874558611) (lf 3473785) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 14698602707) (lf 140203907735727)) (node (node (lf 2885984291) (lf 131953878499386) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 104576584825608357357961290) (lf 2072701)) (node (lf 128104984289445) (lf 56630687883331) (lf 1144036915261587614) (lf 3227925)))) (node (node (node (node (lf 145140366901257) (lf 3309861) (lf 145140366901257) (lf 145140366901257)) (lf 129205167055019) (lf 12101532530700077023300) (lf 565285)) (node (node (lf 954862087519248530) (lf 3490139) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959840787) (lf 7449747535) (lf 131407411765419)) (node (node (lf 6241361941) (lf 102264782405656) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 121510330671253) (lf 141303419363505)) (node (node (lf 3020234789) (lf 136353669906516) (lf 3020234789) (lf 3020234789)) (lf 17114325151) (lf 1810525) (lf 140203773386943))) (node (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 119310502109321) (lf 127008828350631)) (node (node (lf 1253401) (lf 3506535) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 8781650092566125297862) (lf 925741)) (node (node (lf 6375612447) (lf 117659019165736) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 122610110881943) (lf 1859763)) (node (node (lf 1324083581899038754) (lf 139652607492186) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 13624729795) (lf 139103053717709) (lf 3195139))) (node (node (node (lf 10403094675) (lf 3457347) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122169894) (lf 12175328513094859710530) (lf 66527500754985)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819308711) (lf 5704933443) (lf 69826438291535)) (node (node (lf 14966579351) (lf 128654940913716) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 136903762026697) (lf 136904768684216)) (node (node (lf 89464347826477860678582280) (lf 136355548954736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111747289283) (lf 12913288357382577569822) (lf 3244301))) (node (node (node (lf 46732801155093) (lf 3227987) (lf 46732801155093) (lf 46732801155093)) (lf 7583703085) (lf 630859) (lf 128108608430249)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 31339638497305) (lf 14698569875) (lf 140203773485263)) (node (node (lf 3422904355) (lf 116561655005256) (lf 3422904355) (lf 3422904355)) (lf 1135011022429913244) (lf 104576584816600607743361050) (lf 17181941980)) (node (lf 6789194545579406164104) (lf 113812943986883) (lf 811075) (lf 3277079)))) (node (node (node (node (lf 13423018121) (lf 3326247) (lf 13423018121) (lf 13423018121)) (lf 1053944579064430763) (lf 114912455614661) (lf 61029808136231)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (lf 12148170915) (lf 7449731143) (lf 130857655943338)) (node (node (lf 14832345243) (lf 119856968712216) (lf 14832345243) (lf 14832345243)) (lf 94902964506261946789871642) (lf 972894631594852500) (lf 1153054011731804336)) (node (node (lf 95119098552483) (lf 1753174) (lf 95119098552483) (lf 95119098552483)) (lf 1441185969377509408) (lf 68725718605901) (lf 1153061708313116862))) (node (node (node (lf 1204243) (lf 3522869) (lf 1204243) (lf 1204243)) (lf 846773498580123812) (lf 128107668906121) (lf 1044962122311188646)) (node (node (lf 10330428900450345598984) (lf 3309933) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608667668) (lf 1513271052884099148) (lf 1957999)) (node (node (lf 4228112407) (lf 128654135607336) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 122609976533143) (lf 25233924200)) (node (node (lf 127004935774371) (lf 2031736) (lf 127004935774371) (lf 127004935774371)) (lf 15235375299) (lf 1135028616763703452) (lf 3326211))) (node (node (node (lf 12013723795) (lf 3227973) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 120410282221763) (lf 7584161833)) (node (node (lf 50031738724379) (lf 3473779) (lf 50031738724379) (lf 50031738724379)) (lf 12819259543) (lf 5839151123) (lf 132507192090855)) (node (node (lf 2214846489) (lf 139650057355316) (lf 2214846489) (lf 2214846489)) (lf 8389107757) (lf 977398781112287384) (lf 8389615707)) (node (node (lf 128104447402149) (lf 139654620758136) (lf 128104447402149) (lf 128104447402149)) (lf 116561924366530) (lf 140202699612367) (lf 3162383))) (node (node (node (lf 99516071190675) (lf 3473749) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 6241755205) (lf 136904835670185)) (node (node (lf 981871590655615122) (lf 3441021) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639529) (lf 51132995624981) (lf 9372026984762366017742)) (node (node (lf 15235063971) (lf 126457259802696) (lf 15235063971) (lf 15235063971)) (lf 8523341883) (lf 122610379350171) (lf 16980345020)) (node (lf 8560118009301034107016) (lf 127007486189767) (lf 6913024035) (lf 3490073))))) (node (node (node (node (node (lf 141841429446674) (lf 3277083) (lf 141841429446674) (lf 141841429446674)) (lf 102816082665643) (lf 127008023109831) (lf 15772442787)) (node (node (lf 99516339658901) (lf 3424599) (lf 99516339658901) (lf 99516339658901)) (lf 131953275027624) (lf 14832738507) (lf 1117024664621220008)) (node (node (lf 1946378261) (lf 3408255) (lf 1946378261) (lf 1946378261)) (lf 16711622837) (lf 1531270608053633044) (lf 9372022478413690945710)) (node (node (lf 15235113123) (lf 139651399532616) (lf 15235113123) (lf 15235113123)) (lf 11732696719070832476190) (lf 122610245001371) (lf 1720444884832075838))) (node (node (node (lf 1417373) (lf 3195179) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 114912455614601) (lf 131407277777123)) (node (node (lf 10671562903) (lf 3424613) (lf 10671562903) (lf 10671562903)) (lf 12550824099) (lf 16040730831) (lf 7584178253)) (node (node (lf 14832345237) (lf 136349643374616) (lf 14832345237) (lf 14832345237)) (lf 94905178124557991190806554) (lf 1540282755446358086) (lf 1007699)) (node (node (lf 98967322140834) (lf 138552827412566) (lf 98967322140834) (lf 98967322140834)) (lf 5033746499) (lf 12839492372788972978204) (lf 141304224751857))) (node (node (node (lf 1812127763) (lf 3309887) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 8560262142083443769480) (lf 8121032807)) (node (node (lf 119307280507017) (lf 3285391) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163571364) (lf 114912791199944) (lf 62129856897071)) (node (node (lf 10805829783) (lf 102266661453876) (lf 10805829783) (lf 10805829783)) (lf 4094124077) (lf 999917328870719638) (lf 141303956185305)) (node (node (lf 127005338427555) (lf 136354877866086) (lf 127005338427555) (lf 127005338427555)) (lf 5704818755) (lf 69825364451415) (lf 3514795))) (node (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 129207314800843) (lf 66528037642281)) (node (node (lf 10404368998033204142098) (lf 3408249) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167016493206) (lf 14698586323) (lf 132507192058063)) (node (node (lf 10805805208) (lf 1523770) (lf 10805805208) (lf 10805805208)) (lf 139100906021045) (lf 52233044189211) (lf 8255266907)) (node (lf 128105521160359) (lf 47834058006599) (lf 1004422578034032798) (lf 3326223)))) (node (node (node (node (lf 13020446866) (lf 3277089) (lf 13020446866) (lf 13020446866)) (lf 129205167038635) (lf 1035945575865450695) (lf 811045)) (node (node (lf 810733705035423890) (lf 3359067) (lf 810733705035423890) (lf 810733705035423890)) (lf 3557187619) (lf 990906280989769924) (lf 109412288176132714901618730)) (node (node (lf 4093911069) (lf 3539327) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 121510599237829) (lf 13577312605488242360368)) (node (node (lf 2751766563) (lf 126458065109076) (lf 2751766563) (lf 2751766563)) (lf 140200551866543) (lf 999920078253801626) (lf 141304358887647))) (node (node (node (lf 385055) (lf 3309873) (lf 385055) (lf 385055)) (lf 499757) (lf 119311039013061) (lf 131407277777063)) (node (node (lf 14429642899) (lf 3408231) (lf 14429642899) (lf 14429642899)) (lf 33538661834789) (lf 14966972615) (lf 8389484589)) (node (node (lf 2214846491) (lf 102265856147496) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 119311441748167) (lf 679987)) (node (node (lf 56627600613411) (lf 128657491050586) (lf 56627600613411) (lf 56627600613411)) (lf 13624713411) (lf 121510733455517) (lf 141304157634800))) (node (node (node (lf 5570256915) (lf 3440961) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 58829979639883) (lf 62129454243913)) (node (node (lf 7969714099905612644488) (lf 3408241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 1728595) (lf 61030076833839)) (node (node (lf 12819095707) (lf 119858847760436) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 136903762043081) (lf 140754200363224)) (node (node (lf 1384489) (lf 136355146301546) (lf 1384489) (lf 1384489)) (lf 11953868503918762827842) (lf 69825364418639) (lf 3227913))) (node (node (node (lf 46732801122323) (lf 3342667) (lf 46732801122323) (lf 46732801122323)) (lf 3288719401) (lf 1053962173398221003) (lf 132506789404841)) (node (node (lf 120407060603027) (lf 3506553) (lf 120407060603027) (lf 120407060603027)) (lf 3825639465) (lf 14430134467) (lf 140203773485287)) (node (node (lf 3422855203) (lf 136351925076026) (lf 3422855203) (lf 3422855203)) (lf 139100905971869) (lf 104575551798932480008470554) (lf 8389369917)) (node (lf 128105521160357) (lf 56630687948871) (lf 1859683) (lf 3277077)))) (node (node (node (node (lf 145140367032329) (lf 3211559) (lf 145140367032329) (lf 145140367032329)) (lf 129205167022243) (lf 12101532526851584983048) (lf 1603338648525766692)) (node (node (lf 954862087519273109) (lf 3277149) (lf 954862087519273109) (lf 954862087519273109)) (lf 11289668610479358230546) (lf 6375989323) (lf 129207851638955)) (node (node (lf 6241624093) (lf 109961363914776) (lf 6241624093) (lf 6241624093)) (lf 1116994424494424216) (lf 990910679573217476) (lf 141303419314385)) (node (node (lf 3557105701) (lf 138552693194836) (lf 3557105701) (lf 3557105701)) (lf 1144019321196232862) (lf 51133398294605) (lf 140754603065566))) (node (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (lf 11879686309) (lf 128106595131529) (lf 131407143297191)) (node (node (lf 18143619768329) (lf 3391851) (lf 18143619768329) (lf 18143619768329)) (lf 11363464596172608782356) (lf 1712209) (lf 1024077)) (node (node (lf 2080595991) (lf 119858042454056) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 122609976631495) (lf 1728691)) (node (node (lf 1324114368627269666) (lf 1884262) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14161600707) (lf 139103053717661) (lf 3219847))) (node (node (node (lf 12013707411) (lf 3490115) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 12175328519692063703115) (lf 57731273269289)) (node (node (lf 7969822190145161560200) (lf 3359091) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819308695) (lf 5704933395) (lf 69826438291503)) (node (node (lf 14966841503) (lf 131953475846196) (lf 14966841503) (lf 14966841503)) (lf 4094074925) (lf 119311307448473) (lf 1153058409375531192)) (node (node (lf 89464347826477860678565896) (lf 138554572243056) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747322053) (lf 122610245099727) (lf 3260685))) (node (node (node (lf 46732801187861) (lf 3375445) (lf 46732801187861) (lf 46732801187861)) (lf 7583703081) (lf 5436448837) (lf 136905372803273)) (node (node (lf 120409073901723) (lf 3375485) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119913) (lf 8043744303020015894674) (lf 140203773485231)) (node (node (lf 6644129827) (lf 117661166649416) (lf 6644129827) (lf 6644129827)) (lf 1135011022429847708) (lf 104576584825607806998102042) (lf 17181941948)) (node (lf 8560081976655523119240) (lf 118210990497987) (lf 811043) (lf 3375385)))) (node (node (node (node (lf 13423149193) (lf 3408169) (lf 13423149193) (lf 13423149193)) (lf 1053944578930204834) (lf 119310502125765) (lf 13208364209916567371846)) (node (node (lf 1252017190694215698) (lf 3342687) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12148170899) (lf 7449862223) (lf 129207784521898)) (node (node (lf 10805813397) (lf 1245208) (lf 10805813397) (lf 10805813397)) (lf 94905178124558541550665770) (lf 990909030104334484) (lf 1085498367650955440)) (node (node (lf 99517145063587) (lf 126458199326806) (lf 99517145063587) (lf 99517145063587)) (lf 1441184869865881632) (lf 68725718605853) (lf 140203706269886))) (node (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 10330428900450345582600) (lf 3342701) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103915996995733) (lf 114912858317001) (lf 62129856929895)) (node (node (lf 6375596055) (lf 131952670539816) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 999917878962176198) (lf 206716307046456)) (node (node (lf 11745435815) (lf 2064508) (lf 11745435815) (lf 11745435815)) (lf 8338874188302428700867) (lf 1135028616763637916) (lf 3350935))) (node (node (node (lf 14161207443) (lf 3342661) (lf 14161207443) (lf 14161207443)) (lf 11745452199) (lf 129206375243971) (lf 8121032777)) (node (node (lf 50029859659795) (lf 3506547) (lf 50029859659795) (lf 50029859659795)) (lf 12013854871) (lf 6107586627) (lf 140203907735787)) (node (node (lf 2214830105) (lf 109963645616186) (lf 2214830105) (lf 2214830105)) (lf 8389107741) (lf 1117012018962530456) (lf 8389615675)) (node (node (lf 101716705222823) (lf 139654889193596) (lf 101716705222823) (lf 101716705222823)) (lf 116561924391109) (lf 140202699612319) (lf 3211535))) (node (node (node (lf 117108257235091) (lf 3490133) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 630853) (lf 1117024664621465800)) (node (node (lf 981886983952629915) (lf 3506557) (lf 981886983952629915) (lf 981886983952629915)) (lf 8120639513) (lf 46734814781461) (lf 9372026984762366017710)) (node (node (lf 11476983971) (lf 128656283091016) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 121510733439179) (lf 140754468700348)) (node (lf 1400875) (lf 127008023060679) (lf 15772475619) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c527800f007a0d9c4a88329065a0d0c34a87290e4e1dec3cf87a10f46170c0aa89bd137629844f388e511ce1f2c3e08883106a14a415b82b500ee01d40cc80250fa21ecc3f8809e8adf29bc4df877d071a28bc5078a6f137e083c243802d023a16cc4d5810313ee165434a844b042a1c9c18c879906761e7c3d087a30536170c25589bd1376254401d85050a06279c096806f079a23943e5888f0ade039440087b3148b1f445224a6f941e28bc10a8217041e1d643ae89c1135611a42338461146e003c01d802d14de03e41548391149b04a419d49f7945e283c34a8215041e121c01685b313561d8c4e089f70f321e5c1c88a4c93ef21e43e088e713ee1e844de4a718676055c2c64a6f941e28bc10a82170eb21d744e089ab08d229940078a6d81f216323bdca2f141e1a5410a8a6d137e1dec1948a390f322702536c7590eba27044d58a650f2d2936255803a941f283c3998a4d0d3129ae3e288a894cf1c9c52cc3cb0a05295e52f8882949b28bc10b8a0f146e26ac3ae89bf0ec6270439b8a4d0e4a1af451a86df0dde1ddc1c889bb136e1e8419d89bd029a279c3268a56948b1ad40124a0f945e08541078a45141e27043ac8763137e26ac07b80f901e200ec50f802d0d3216c4259858a941f291450789bf0eba26ac07b80f9146a287c34c4a0f949a1df45178a45066e283c3498738941f28bc107811d005a0cd452c89bb091a122c19b8a4d042a085c39286990bfe287c3bb879f136e016c07987a10c8a00ec25785e1133a283c47282eb05ca1f2c0d681cd03ce0794456862308860fac4bd4a4594ce29142c989ab0ec62704534c38d0f3d299e5268a450b2626ac3b189c1146a0e44529c2a1067529165268a2f042a085c1078a4513561d8c3ae89c1137e294c34c878f0eed294e39a87770f260cea522c59114ca27043ac89bf148a16cc0164a4d945e085410b8331149a270452989bf0eba26ac51b859314cb177c52ac5dd0075294e52689c1145e0ca4198832d0686085410b820f06d60d9c016895114a629644dd8a5d136e29543d087390d261e6252ec5ff0e7129663d186df0f3129564de82f306861ca4326873f11ca239c3e587c1110620d415b80670e4e1ce43498a1f0f3e01942e1809902aa00ec2f085291339294e23889510e6627d434c899d0d7a28d436f86ef137626dc52987750f3616542da85c302aa26345308a5514b226f252dc7c110f2141252ac64512a21c9452d897b14ba29544194a6380de1412530c2ed05c9296e39383eb0796296c2818a5f8f9621da52ec729056a0adc03a891f0ab6065c3a983151271296e39388830a4d2966392864d05e61d0452bc8e514ab1f2c4568621035a0baa529c9f5133a1ca439287a1137a279c32682f311ca239c3e587c1115a20d4310861f056a0adc0d683ed02d6294c007805f05d5294e274898d00ee01bc50bc0070332285a526ca2f0662085c10787590ec626fc4d5836b005a29162d88591146f13d4279800e945f28bc52287330e6a0cfc5268a3713821d643b189bf13560dac1b4859114a316c40164a37949a28bc522873506820e4451b4a4d945e291439a833f068228e44e08391071e00ec22d84671499291652289c114a228d434d4a51948a27045178391067a0d0415382a9001e1a7c527c46908be29364d5875d137e292e1b58a4986d200b2522ca2f0ec626ac34f846914720cfc51fc2a7147b0aa40074a398eb226fc1b58a3c945f28fc08d8a2f01ee03e450f869b146a270451e8a38945f28bc51fca3f01f20aa44d583390ec60e344e04a3f943e2914510800f054e28fa522ca4501fa04744d5875d148f1df44df4a4593561d8c4e0839114870a8419c4a3f86721a6c0a78269007612b451c4a2f93561d744df8763138228e41a1832b02360cbc1b48367005a254422f848708b628bc0798151001e181c34d86bd0dbe1bbc4dd89b7147e26f4520c7a10f3528fe394872505e6193439f88e511ce1f2c3e088ad106a188415a81ad03160622517c9ab0eba26fc3b189c10e5200ec37b869b0bfe1dd43d187a1137627844de82f313d2239447387cb0f8222b441a82b5032e28bc49c4a3d8eb21d8c4df89ab06d228ee230802c94731a7c34e86050c0e003c07c80f313561d8c51a89c0945f26ac3b389b901fa016c51782ea946f1a7451ac6f714671bd401d4a2f835a28bc22d8a31837e00ea3e9c7df0f6f00943db87d2945f1c9434f869d0bfe1af4514c621136d289619880f701f228940078a21144528965128189145226e434d869f145b12b4515c267007528a60d683430cb21ca4392875b137e0d9c4a882f313d2239447387cb0f8222b441a82b5032e24e40de89b7144f1afc3104a258c0e288e35189b88f631ec40034a218c0a11a434f4a1f8c0a2876303800e943701dc50cc007142f00943d888f30fa128563ee88f310e1284e1b4877c9423119c2ee858a941f278c4de49ed8e6a27b2506c3ff0a7d282e1e5897a94130fd4503c463077d281600380330f6a23d43ef4a038fbe00ca500c6b1137527fe3e188fc93fb235c48288e493f70ecc1d7869893f30c2406a49f78f46279c4dd49f589de27ce278800e93e302a42a149ef8c9a1cfa4f6c1c30c7927ae31a82ea93d3196439f49e78cb21cf24f2c08b0a39278e326873c93c327844e3864513a9278632386591389) (ReplayFast.packedGroup 6 0x1cf25dcc3eb0c452ede321873c976b1b343104bb38cc21cf25d8c299058d2ebe2ca877c975b0a641664bab80ce2d825d4c66b0f4e1d4215fc2bf0ef92e9e3d08774974b16b43ba4ba382be01c405c4ba1800e205c3dac8f50f691f4e3e98032903301ac05d47bb80661f843dd881903692e7e347847508a522b64568b9d8f96239439e4b9b80e20ada577c07515dd2e66179828d068a0ad23e8c7d100492b8e1ad82f315c52e5e26880750a092e5617c87408f670a443d8c7b30f612e4e1f5852697231cf403a88ef157a14125c7c35b0ee12e3603a82b695d313b457446d980661b643f2889d119121a6479886886eb0ebc24283dc86e70dd40138372971705e416c82ca9713139c2c64b87838607ea5c2c1c70c792e0e37481c70c752e0653e846a96bf101c5af4b7f92f62df62a7899c96f712341ee4b7996f2196c32e893096f32604331893e96ef2ddc4be866312752dde324864b12612dd62a084230a8d29462d98a5096e70ff431c4ad18a9a2b425b8c6e50e352dbe336863a96db0bcc3a04b6b949e1cf25b4c1bb05cd2d9e39b82e496cb24243e1873c90cf23544334b6383462d8614c82ca96bf1b9c31c4b5d853629725adc1c905cd2d6655a88e68f8f21fc39f87c711dd2d5e186875296ab0c4c3a948a986261d423e2c87d0f8a22a430b4b538bfe18e25a8caa911ed2d3e2a98754969b1b7c4f34b4b9526149a5a4c8eb110d2d1e52b8526968b24144414b43859208ec1654b4184ee075a59fc36d0eed2cf62fc864d16770fac30f4b3989ce1ce23f3c89f0f7f00cc3df87e6966f0d441904b358e6a1a6a599c0f90b252cc63978506965f0eb42054b2d8daa1e12595c3070ea92ca61b3877c964f03e41a0482191d62082592c15704ca0e5a591c9030f96228c30b4b21957629fa4ffc9ff106d2c7e4ff887a963b1b0c58dc5f10c3d2c662f88622962f17c436186450c412c560e1863a94c30a845304b138bc22c4637c8796961f0ffc31c4b0d83862afa563c799158e1e6a585c2650075297e52f8902961319ac3a74b07860e1d4a582c83510992c0e0d68a86906b23ec41a48a591f622923fec8a10ff92ab64f786c315592c0633b874e8c4b1b3431248e987ae145a3e1c7c311d12006479880095ff23a4475884e95fb1e2424f878695f70a6c19d47df8066039c3ef880391ea200a57bcaf710652be6293849d0f092bde3e589030f112bd61b3833a95e70d0c3bb4af191da22cc3104aef89a2141a576c299060e0b92575c34b0ee1208e3e2882295d3175c233859295cf0f5428b4ae58dca1e62571cadb0e812b86202854695bf16d43ba4add8e862b6e3b88ad991ce23e647d88f895af2aa44194ad58a961d52569c54b0ea52b462728542959f176c2a34acd86ce1dda565cac305692b262348592907b1f2441e4ac78bc62b16376803a8f831f0443c4ac3906a1f063e08ac191ce1d0255fc29906060b9a55ec7c710fd2aee28388a911aa21f255cc87f156f228441d4ab591f621e2559c3110ea92ac630b8aaf94d620e2556c78715572394554c90512052a9e30f8aa595062392551c5d90a8d2a862f88616953f240c3e588e50e812a76471881895370c7c41fc7cb107d2a6633686e50c7d2a5e1ff8a8a952b0fbc293849f0c3d2a4e44388eb12112a461ff863c90c7238c4314a8f8bf21cc22e2c4d90b8a0fbc2934a8d87c2187a545c4e50a92150a544c743145f28bc41a4a8785320c1c1734a85851a0d4415a4a83920a22b2540c48d005929fe1e5861694fb121c3ba4a7b89ca152c2a04a6f896227da523c2170d4128960de86730c7927de134803a93cf1e943cb47798be61a3a2b7c56f13721d6c4df8a6f0efa279c3bc8a6f0ade26e43b089c10eb626fc3b389ab06d60da401689f70b1e1164539879e93ef15bc4dc89e70ef21d844e0832b0f3d279e4fb89e7065e291a4f3c56f137229bc3ad89bf0eea15bc4dc875b137e291c1b3895106861d9c4d589f70ec2270439487a10f4626f44dd89e711ce1f0441a82f3056a062c51249f78ade26e43b089c10ece26ac532838f13ee1cdc51b8a7984220d024fbc56f13721d6c4df876113821d9c4d58a6f14ca0e3c3ba87a313761e842ec899d137a279c47387c1106a23943e588830b861ca439385910efa0d0c1b5836706d2254401682f308ba0adc0338529013228fc1a080650422003a3bcca6f0ade26e43b089c10eb626fc3bc878f0ee91de6537856f13721d844e0875b137e1d9c4d589f70f2229cc256858f06561de253bc737065e16324fbc56f13721d844e0875b137e27dc3cd4a4794de15bc4dc875b148d29d6103833c94e70e441c7803a94df15bc4dc875b137e1d9c4d585b10b6600b41b48a6e94e31bac3d1879694df1d844e089f70eed293e4528a2f91f6239a507c91f00ea2542459c8d5116527de3d186a313751dee03385048adf1dec4e08a2f13ee26345078a4f0ade2672530c38d0675293e34a8697042a085c4fa8a39007612a423284ab0a8e003c02e873894730e442f1879e93ef29bc4df8a0f145e083c4fb84870b6e00b24fbca6f137e28bc5078697042e1df4527832d001e1fc627587388ef729bc4df8a0f145e085410b820f0ec628e44d5846908ce118451b800f007600b407c82a90b6629c22b7ca2f042a283c1078a6f137e15bc1b5802d08b600ec096848708e2)) (q (ReplayFast.packedGroup 6 0xb24167829d034923d647985bf0a2d23ce28e81270a2d1fc614f87f091d702bc17248e38eba1d7c4b248e184621a6a463c009053e231a46fc63b0c8210a434348dd805203ea46dc1971509235e322893a91ab15ec34c48c7810a22ee16582c904760692450c4e708d211842bd83d90a2d22762aa88958ce21d52448c28d05de065c15a488f88d20efa445c6451639212612b8cf0804b212401240079092001a40ec849103900ce44e80328faf231c3eb47bd918e1ef2271c8e309c51ee647187b89027238c40947f391c61fca3f6c8e30fd91f3e47187ce852f23d414b487591ea22ea435c8f510d5209e47a8826904b23cc41247eb91d61faa42bc8fb1915215647d8890908323ec42047e9920a1fa2429c905111d0956429825480a3214c028484590a621123ffc8530ffd1f8e45087e2828722840a147db91421f6a418c8a1112920b6450888a875723541d5473191c21cc2404c8df0e611fae46d87308fd3235c39847e591ba1cc2271c87509c50eae42a83aa8fc7215c1d5429790620a5a12ac82d04a9050e404814280a31fac02847db8fd20142019c7e500651f5e3f18032804b1f6c01247d58faa00923dec7d70049001e3de80068f731ee40034a478c0e291a647c74113792fde0308bf6978713d45e14ba38be2323a5c5c2f117452cf61518b8a8d7f1afc59e46258bf21892653c2a3194d2bd614d8af49707180c5c14b858c062e12512c603144933ce3ac8786999b08cc6664c63890a318a678c231050933be1508ca899db04a42e08ceb80560de2674c4670b152a3e203864091b323ec46c8a8e99cf119c34c4ce58e3a129c3914ce388ce17fc378869899c3119c25a483791d620da45bc8fb116d337e0a8833a99bb13644c44cdb841e0ce23eec7dd0065336622d869899af0d843b84cd5822a0ada3ecc025113a1f62669c5c709b2149a668c3b50d31333e35289968f6b1ed40034b35966a0ce242ec8e310b9216e47a885a999b05ec0d44ccb80320332664c18102fe0ce2663c23306713316354899099871b343c24a15942a00ca660c217067132fe1e08616987b0aa461e4cbd8bb21e7a65dc4ed0e7132e63518990996f19f45f84cb58cfa1d52659c9930d62265a658c465077d32be26c898a995b097c34d4bf780c62fda655c6b1132532a60e182e2994f07241754ca582a6055c53d4ca38ca60fac39e8bdd0a5932862e88788978b180c5e24c9f8e521cb46278786993b24e44dd89c112ce09dc1be8398993702ec49c801312f52f6e150873906720cfc1c58bda9933102425184b10e3d325e1c58a6e95971ca45654c958b6e16d40164c93805200ac1b84c9182ae0e5a647c647191b1cfc552862299130b2c1638125012131f61a5896a98db19e45e54ac798fa1e945638c8904b61bb43d28c7d160231b43904c8b91b21cc2644cc7d1909321e3768c85872a00ea641cb0b0c7d32063768c7f871e1e6263ec5e114e131ee2698a589603153c5804c79832e0f2c3e24c7784720dc263ac25b0e3931ce1c9803a98e3096c3904c6f89ca152c28d4c6d898e122c3ba4c6b80760e542f1879a98d3054c2a34c678b1a163c1dd846c98cb17c42f989c28fbb23cc3ee4c63875e11b25f1c73117c6149a5cec7af0f2d230647988c091072e744414c61851a0ad23e2c7c50a05317e3d0879698bb1e943a74c5b8afe1ce262cc2170d3d21ee475887a98af11a434c48a791d6229a3fdc8eb0ff5313e627890a98ab1a5c2c94c538be2192c5fa4c158a9230525e9c3e117a531463888698989f22cc30f4c4d85be1ce2625c3e10132151a624c7610f0d311e34b8340988b0a9407d4c438dde1e5a620c2a10e712f4e5e98698987f1af434d450b8796142a61ec05b067530ee3d186e50f2d30e6293861f186f22cc4444c3595561e12613cc270f1130ce3228b1d17da1e22618cbed0f0930be5758ad90e7d30b635e869898570dec1714c2987c22d2a443c8eb110e149a613caab0e7d30961e08c2091a723544694c2385361ce2610c73d183f2d642814ab789ca14fa43fc87f156e0ada60ec37d0f0d306e473874298331b0c1f58aa796961e1227bc009001a13da43cc73d11ce23ec43c8a588fc31f8401947f5954e1cf204fc0330fc6231c3fa809e982f0a6439c4c1589ca28325e1c00b01f22f0a609c6df0f3d304639b84690b260cdc5104c0f8e6a1a62606c4cf0e71302e274873895d71d7c5754c098ebe2e3a603c38d0f31240e3618784919b240c48288cc980b022c06b4c0396a21dc2600cb650f092ffe18680d497fb1afc2fc861e97f3019c5fc4bfb810a0b32568c0a915a12fe61e0851c97ef2f9439c4bf5832e185a5f9c55316a91f2e48187cb11ca2eea5e8c76117a12fc62a7875497df01d415c4bed921222c647588b08f831f042824beb8bfe1a625f4c0a901a92f9e17f874097cb0024005860897c7221447d88d894af13441f583cb0a4e295c2814be186861dc25a3cb4717912f7e0cb82bc83ab09dc0ea4bdd968a23925edc06301f92f6606782d701ad2f5e268850297ab05f439c4bd38d7a187a5e8c6c10f092f3e18582e696d7197c5b58a7e979b0d0c3be4bcb86221d425e4c4d10a0927f639889fd0e852f1e0e48640978b072431e4bc388da164a5e0c7a30eed21463d187748f931f244284bbf87d62ef6366861e97630c1c5d84bbb8c8e) (q (ReplayFast.packedGroup 6 0xc821e2c765137e26f4693898d12721d941e28d8f13552d9e0548b671ae90f1649c82f7131a1d942b28ded1aa20f144738595106a21041be878715fa2f346c8c28d056e0c8418f806f027636421e2c939131a35444738841106a2ad417b8da51b9637b43b2828d06fa0d145cc878715fa0c7c190818d049a04ec1e24cd58d7a37ba1a7c34f19a937e669587409bef12043db4df5904e080a6f9c345064137c60c682b897370a341a78b9a9bdf07fc34d4ded85ee1d045178d989b970bdc6e54a6394c625421a9c35304520c7a6f5c083025537a624184c69bcf280c579c6b70f6d298e4e0893905de24e4531828d15e60d4418c8cf713560df446d8833107a20fc554890106421e242b38c08910f0fac4434de589ca14726f1c12301ad37865a887889bbf1154012886e94c7298c4e04ddd826e011c0734ddb827a04cc05e4a9b8be2192c30b4a6394c6159418c8af319ee24e41be82ef0fbf0a341a88a9b11fa23dc41b883f15520adc19087870f122bf408380411ba204ec3ef4a9b851a0d4460484811536169408581150642376615b8837108516962d28dd78f7a225a561cac3056d2a6e1468a9a807f00fc26e85288d1b1a341014dd58e6a18ea6e9c4dd008e14a26e7c28d069a0adc3de8041100e039a6e5cac31b11298e4e08af3063233dc1be89391b96298c177828d06a2373c3c48909120e20dc5a488f910820adc604832100ea13f409b891f0a522d5c4ce4dcf851a0d4409d85d1064226744218837056e01d45ab891e94c724e42b28dcf05de0a341a88dd114c61e1a6e8c28d06a2093418f8843106e236a6e7c9390aca0bbc14683511b9a2bf4531c909120e20dc47c88411b320d3460483210b42298c40087d09b9b0a341a887d70fba201c6e68c090b42168c3e88a9b869a08a454d88329b9b0a3447e88f7106e20fc53183209b9724e41a889bd1b930bdc5444a63851a366415b806f01cd135e26b8a628fcb22cc3f24af98b9e2be26e3c49d0a4d37162e78b4b1659370e3588924878b1f741e28a0295e72bcc4a84dc18be625526dfc9550d82255a05fc073017d36f63368b0e878b1f441e287b49b7717dc2fa87b495e72bcc4df8dbb174a26326ddc9c112721594082c1051121227e36689b8820b0bbc1a2837d0eca0a34419883b106a20fc5548abd109a0c8418f87870f120e6c1cc813b049a127c08282730fba280c3df880b0fa2200c44f816101ce174c03a84dd179211f42834db993761b044dc44d589aa135c3da4db782fe08626dac4ed0aa635d2612c595184936ce26889a89b5b02a46d64db189da36ac2a38daf8bae00ea6d6c55107fe150a6d5c407007536a61e586630a061cac53f4da7848e09440e84da589ae01bc3e043c589aa0f142814da38f86210a6d0c54f0891367e303820d0d35367626885289b3713443f54d99851a0d3c6cbc077056d365623a868e9b03065c2f886d71b01355e3698d569b271a8c4ea4a89832e19845448c609b2309343ef4bf98956318a579c95117f22bcc4de8d391356263449c8d8f85ee134c14681970cc21cfc4738ab5106a215c6c482b90bea17dc03b806f0f621f446c6c5971a6134de36e863895e72fe44c689ab09a624e44df8d371b1a2d5c48f807515e620ec55e8d330a092bce1468af2908b21144874d8d85da0bd43a98553123d362e4db86c31375362617b834d851a0d326c3c2b909ff1cac27f86169b0b20dc4484d4389aa135c3d84b578aa62d5a5fccd371a7224e44d5895117f2353c4de4bf9851a24e44e0854b0ea635f45fc89b906fa22441a28af7106620fc5548321063e1e1c2b581ff0d7a1fa42f7869a97f3190c176854b051a24e40cb84e50be62fe4426890713820c641be83450f0e32743668d429b0713843dc4c2786fa0bf46134d818c2e280c23f87b6917f1aec01288be9aff1a8c49f4d7d8a961d3a6bdc6770d4627625fcc8a5106a185c5fc82b89af313946bbc54d1aeb02a42a04d7389be215a6b8c1b1035e28126b7c345056d2bce57982b69adb153428b4c35986a1cfa6b5c277073135a605482e4869b0d340c9c1930569359e64a87749acb04a42dd4d6395261e126b0cc1912f5357e3e4890e9abb09dc17783989ab712c42044d598aae10fa6abca030d561eda6aac38507061f4a6a9c73505c9354617b87409a9f22445178b6c9a9b26e42f988569a9719ac3a84d498ab22d5a6a3c0e3143135163f687d49a8719ac4db4d418ab62d5a69fc28d10ad34f635189d69a5f34bc0724d3b861a1d4269bcd391a6e254269cc7650ed626d269bc9391a462bdc4e04d35851a1cc441e88909a6716543ba4d31879a140a57bc37d15ee2242697c803140534b626c85289a570bf4179892c9a5323945548d2786fa1e22448c345112134963b2876312c9348e4e089ab0b8e2672690c2090d39347e2f08d1d8bc600ea68dc00f0772150a68cc42f08661c7a68bc26304ce062268ac1c70c81344e10b869a9a2312ac34c4d0f8cda18e2686c75f0eb625aa685c6a51249342625284ca9a0f12bc2084bb58bf22ed2682c15101f5340e35489d29a031ac435489cc99ff179425985eb006a0554382862d0a8533f6259870519f700d42f645e98c0e0a7439c45e58bd200dc2f24cf982aa150a67bc75f0eb225ca67ac4e919e3181439c4c8b82aa02ca58ec3d308812416300863891f7) (ReplayFast.packedGroup 6 0x2d64283466380ea198a783c0b105c927fe4ff8a849e0b17fc3798e969e071bbc3cc4f018f461e625e8c14d01652aee2e38bd0957319bc58a46638cc60f2c55d8ab886af0d5c0cc82bc9dff02641754efd813a17246ce427384e606540e84efb8b9a1e2277cc0b105d53bde2e78b2c9deb07341338cac9ddb13647764ab9832e2ae43968a7e9de71b3462443c3878617d430b4ef184da0e62777c6ed07121e7a776c5c70a513bae35b85a49dd30e043e94ee78ec6171c3c44ee58f461e6a725c6731c953b8e2c58ee189661a6276fc6f50bba1e7a76ec133026a1e2276dc25b05093b663cf87110f353b5e3e488809dab09940e64ed384ce0732768c29110ad3b3e0aa81cd05d5090e127824307313b3624984bc9d970d9c1664ec98b321d743b84ec789a61664282419386ae064a762c7a10eed3b0e36f87ae9bcb15346f24ec18cde18ea75fc21506813af624d861e9d7708543504eb9842a0e3c1a04de18eb216642e38de11d253ade1ad83989b2f0d646cb4aff8e822bfc1cd43e78b9e0f9c2934eb58d823122759c6730ea93ac63c48afd0ba53abe3da8e4c90ff01d443f8b969573065c3318ab89d5b13545014eab8da21f7200ac8590f9a005403a83ce9d5301040724bdd97ba14aa753c5ad1d4b139c28f4ea38a8e15242054ea18fd22392087c39d021e0e6274fc47708f22f5a74ece9b073604440868bc89d37045c0898bc8954f173c5534e9983320d5c15a4e97842a1a6a60ec76518393a5636e8dbc8c1b2ad442b860d0a053a4e3ac8b8e9023350c408819a9d2317d42fb87b095730f2c53f82b90e562ae2747c5531d1b0c543a94e8b84ee0742744c6b90bea17dc50c4bfd87d62ff2736c2f1068a39b20a3c0d701a6051c0b14e8785a218ea704c4451c12112216dc2db0c813a1633884089d07188c04e8d709d031bb41c987989cff0f341e38a189cfb12ac2c84e7b8296058a73cc3131cef022c1644e758a5630de61b86229ce70edc25184109ce30fb41f78a049cdf0db41b7802c95031ddc3ba836d06de2a026b3c3691acd39b6268807510fe141a735c3ad082139a619d82350681399e12481710401199e13b86670e1d399639682b49cc70c1c54382e300a60e2c0594e61871a0ce272fc56f0ed6259a72ec75f1cb715bc4b34e598bee0a3c3f54a178322285a615c1ad185534de2ff8d369caf17dc14788569cab0c1c1714e538bc21be43cf4e518c02393e301800e9c9b126c0a08a029c97070c18581f89c9301a414882b69c8f00642224a278bf2289a722c3d705bd390e2e58b2c9c831b7431d4e3f8a8612bc5974e3d955e2a6a71dc5cb0f0938e626985709c6f014c0474e3580ea2e54517ca2f056d089e0b6822704052a9e36483e7154d38ce268852917ba1d02718c06f0f71389655e8808971b0bc45c6484d85de224441a884d1c491f9e35189a08ba71f9c2e94e2f876a12a42044e2191622d247104ab99572141a716c3eb12e938ae3c28bd10d86270a714c02510e5389e2bb856d01c603742cb8a189c4b0df4711c3451ad538861f58e1b8c3e1cac2934e178cd61d526f7c2a31bdd240648089509beb17f40d786209bb3145c6e8c3af1b9f12141ec4dcd8b1a36166f6851e979b16545e64a638d622762480c1051381203e1f584148fbf134c281468d83fe036419243e387c6385a1e2c6a313a50b7e27285490a2d063627385ad0a3504161468a630eca0b7c49c818d137e0d441be82ef078a26343ef878915fa1e1c6e8868d020a23f447b8901106e20fc3e48d9906420e6c09d880f02c10416604859902091f7e1778351051a2424483890f106e23e442087c91b323024190839b0b3216840978dce878b0bbc1be83510eca13e41e287df0aca348c6ec8c091b0a23f2346c351051a0bd470d8833107a20fc4808321181204ec2cc8dcc82ef05dc3464dd9851a16542b38c6f0642019c6ec4c9d906e0ada425c9bb069b1ac44df418d92721d9414683190f4e26ec1be834505de3274427884d109620dc4208aa9069a3184190831f0f122bf43c3818d0276093450186c11be9387e358893e93ff27fc6044e1d8cee1d5270dc2f51719386627284e71a45313e36a83e9189e2cb270bc4db0a4d385606980d5023e058a709c4d10a4d384605582e4912b156c44a4e0f86860c825ffc0a90aa62ffa706c55b0ce2382e1868754941b153c5064d5d86fa0d146ae4e09894613226fecd050b21363e1d6842107b135466fe858a85bf298c16f876d0f510b7e16f89090f8624e46a889bc9b03198439f4af789ea2a261528738878b1d9457b42df878a26fc49c89bd1a4e170c16f891f151235e46914a899272139c2e189bf0b5a163406c8765051a354447388411b1d0b7e5448d230b862a244d585cd0b9626f416f8d81136d372e1518d898c0e1ce26c0c2f70caa1cfc473883517363624452876506fa36043c342df89ca26f417b8765172a372c473883517360b7c4dc837d1aae1e1a16fc5ff0e720a94151800f080a151c05882df0c82381e37886f300752a264de85ad05ee2a22693c7651a4d11ce2b884730aed38162ff84e70b5a1ce42c582a50546380e234800e9c0305440324d578da2355a6ffcded0b2137f60a88590901f1f5c4074dfb839619026f7c1c505c52a263be8343151137b608c8055011d363e1be8d8e869f0a341a74d8f979a)))) (q (q (ReplayFast.packedGroup 6 0x177c01d505f9cee0b2c82ec23b20b704a41bb50598ce2110c21f855b0035398e173863d1cc618ea82bc4ad20ab13b42c98aa30b16414e08e8ffa99bf055c66f5051854a0024543830700a622ea826c78b17da3e827d5c6c31f562c5a825c5ab0b2126d682589df0eba26d2825c7590ec626ca823d0470eea40fc3bb836d1cde0d9c2438d2512e6412c826904f0e6a18143cd8799001e12cc37b803b1c02055416182e4a09f1a7c34c82630431413682590470eee0d9c3ba903f1a4a25cc737848706da3254303869f0d32098c37a803b0f3617a42f184f6a097411c3bb83670eea40fc692897306da39bc2439043209309a437a8c84a08f1dd481f876b1355410e34c90430d39411636f86990d3a1e64821c6072083098410c503f8b6239bc3bb4e018e6a1ccc0aa8e0081b712a41da846a80db0034232821a80a31edc3da806d01b60142548c675152140f605782eaa077102481cc00b016540de37d879e9ff705347fd5035831608f2818c157206140ce32f83cb082940c60a7858ca05f03c419f502d841e1a6a815c25b0e3d40a61fd853ea01340244ab50278d9a2552812d01d12ad12e61ca8c72879312e41e484149d5315d42b6813b1d51408e0418064a0431bac3cb501f954a3e8280ec6a312a9406e0ff823ca03309f43905017835a3e8280ac15300c9404e38d9011894237a2807c0a3001d40361188282809b0134072500b839618ea804c6b112b505d60ba8202a00f2d446935005890e11b2801c197125d40062c9858b023a03ea7ffc0270b813ff6358896c9ff7016c07d4ff98c9219144c04ff7931a16644d54ff58942120c2644ff386ea164c2c5811d091a17027f8c1bf05c53fbe0b18165023e00640694fed824a0de27f5c30b068205fc0e64fe984c21a6a711c891160a388a7f2c3931fc93f9e2f086f50f2d3f9637b87989fc709a43804fe1888a111c24483dc9cc7054c5374e3581621502713c76b1c4d23ae17c8e34820b0aac08246ff854a23aa37ec119005916f637e80390dfd16e62dc80290b79389e2698e2686a71d7c1a941058f02041235fc6530d7d346e1508e6283270bbc0c94d11896634425dec5f917792ff63998d1a8c9f193c5fe4f2d8bfe3cb2721c7631c8534563018d1498b3181c62c4e618dde3c32114c2a11cc105de11481769b6f097c6db4f9589523e52789c17b1e253f7e35889c49a7b34f44e84b7396e600ea7eec6ef0d352f4602d8bd09b27364c4e74fdb860e0b2243ac87514053f6615387389faf139439c4fd5956a2f5a7e9c06905712b2e179835b15962e3a7e8c01305f6075a7e7c3bb08d53f36150838d05c53f2e14c80a9060a0b9a7e4c009011d3f1e14c8c891eea00247a04fc581163f0e18782ca9f8315647dfc3150ea93ef61da8c0e9f7705ec0d24a8d951a11027dcc5570a353ede03382ce954713b45514fb583760b8a122c39b073e091413c4fb3801205e46444fb180ce3a925d0cba103692dbe3728b6e9f5f1b5c679824f1f413eb6005808e9f572fb43c54fa98e960b920dbc817036d3e9e2ac8e169f4b0f346104fa3815e01927d0c5f10c413e7e14c8e549f3b05e40d24f9b854232ea7ccc909169236727cbc1fd03f605e40d44f95876a102a7c9c1110735388671089089f2313642e38b929f1f03e45c44f8d8f123e2e09e85289f1313446104f8786be09d62d1877084e309c413a4f8582fe0d027c1c4f30e713e06797839a9eff01d415e4dc7813a17442944b41893e371a57ccb4515522be2536c4f514d919a6334801305f62d027bec9090f092c7e58f8ec69ef71b0460e4f7988d2162a694c7651a513dde13b839e95572aac6244f758596014c6444b3185f238d403a8b309ee70ee42054f71877210427b7c22b0731079e17581e705c93db639e8a4f0c2d1afe45686be9ed703e419f47ed8fda01e2345c56d0d161e127b4c07f0ac13d9e458861e9ecb0d0c15e4f638ab6155404b4f6187660f727afc0f90b213d765f687869eb72d145c94f5987660f626f8c28f1be13d5e5a28aa907ce1b2439387849eab0cc43be4f53881218e27a8c8ef1e9f197c39e4f4d93f60f627a5c08b0a353d2630b872d05713d1e33c8f4586161d427a1c36705360ce26e7c9fb1b9d3d061738ed505c93cfe00580909e7b0a6c1638e8386c60d940164e1b871e1bdc3cf44db95062d1470d85270a5a1b5439584db09ba3a0a70dca83168a386a79dc3110626006a6c1c4e51b053ce627a85db01ea16326c1c54b0a2d137e26f8d829e6f0a6c73b4f3590aa1d8c2b68e390f12126409c8041020e094c3eb87e11406201c3dc8dbb01ca0a4c42b4f3386d21dda697c5770ada04e40858d2e9ccb229c41b8e650c2d3cc60e0863a9e5f1e1c57e8edd048e280a795c63b1e5618e2796c66d0dba34dc31d8f2b87f207240074f298c1e399273ec4e71cfa2e22793c05f19153c9639b82e305ce054c0594e73889239cc222409380b2024a791c125011d3c861658059191109d613a87d29e3f04a408e833c9e3b1d8c2e387849e37155c0474f19890a11aa78bc23905093c5608d80fa9e2708cc10c4f11823a03f2787c2c9059a0c440d24f0d8bfe1902785c5d107021e2a50bc3cd078e285a3f1ca9507da115c3f14da78be2063c0ca8d711406074411587b6832b06c46d38620831f06540c78a189e13064414782b896b3) (q (ReplayFast.packedGroup 6 0x19b433d802d0efa0dec3d48721046e340c8bc8f3d22ef45e4695914d11ca1f0c554917713a23bcc4e451778d5237dc4aa4f3d9e7a0bb48bb8744a2f3273c35489daa2ef239455489b922ab3bcc4db4a299a7a0034514867707b545366958744945334f401c800d0782190c1ee837507b600ac2448c590cda19ec8bc8733230628a4259914d03562ca48b9514d896600e48bb85c318ca0a9c1bd8329031206b48b98b291646453439e89cf22ea271a8a6c8e5155215bc3c44b23a2fa2572514c00d1a7a0dd48c1864307820f74014802b09120f6c336867b22f21ccc62c8c6506f645542c7914d066a0cac35e8a29031645fc8c0875b16461e1a8c2c8a70c2d28a663282a700120dec8608189035a340c8c288b314514616476890b230a276c5b6895aa30b1d6c3c34d039a06277a8c1c5dd0dd645328bcc5910b160cac2ee84b322f146067b689daa2ff3db44ee517d93ba25148bdc1971ed945e601c91778efa45ce141916f8f521c82860c2c7059a0c140484d3d9a7a39f4195877d218212ac8a750a9862242a28b4c311058d430615391691a7a139c73e832b01e20cd4006858b08b20f64016867d17aa00e4860516193b2271461889cc9a17342c491504d938a0fac4c04d3da2d20e34153800d06f6190c1ee837507b600ac2448c59086610dc21086710cfa16f48b785c322c21ccc6808d3d16521df40d58329031206b46bd9173209945d63b08c30a2e73eac8b8c6a3138541364e289cd0d9a41326bdcd7b07b51d6e3ac875b13a545be62c85bd096945a68b48e7d065645bc233915ea2df45a473e832b0efa453a8b6cb650f1145ae3018738a2d30e341ba8c5922cf452c8b2c7ad0ee9458e0dd8188a2c331642c8832b22bf1df48a5515d8be63db28adc9910d46264a8acc7e71345455e3518922a2ab455422c909aa2ab163c8a9c32b0ef94546006867f07b6180c59c514f98b2452a8a6c58b09ce0f741ed8489084212d28a5cd011a7945264ea86b113b5451e1b5802ca28b00b48a1c4610d3140be741902ea283054c0a68340a27f27242cc89ac83a7065c17781d2a26b191c89a8fa0a03f06b40e481bb1396251483d901f17653de62798f78a27b12bc7b946cf8d9e1882765c29b1d9535ee1ba83dd0d3212244e98d7b088d44ee2738e7d18c61642561c51f00ce2b0a89ccdcf0d3144de106869ea26b2a943a15133852a1fa2898c6ef0f3d44be39a82caa25b422c2a68f4a9bcb15346a3808b0a36123464a8e6f108f068c1674387908e0e1a6a3c08b1bc9037606e8d469ad70bf46b550d787fe435a895c11b01fd44a668f8c14a24f1e8c8565125814a0c5a88fc2a5223d448e0a882a10682337c11a821aa20b1a944b651038bc6178489081cb220a1cd41519102a20b072c17591050a7a3452890c2a50076072c81e511f8546003a88ec0f70075446e12f82ea9e031bb478050298a9240a288cc82f0489445e0df82eaa22b1474479808ea22706fc17451118a3e030c28b510f8cea0fe44f64cc5998a265a883d0f30bc6441a886c39501560baa837c6f920dd442e1ca80a705d13b063728ec0a13342644d15109880a003a868c0b121a1441e87985e10075441677c903d21a23944881d0f9001d3be61ca8ef8a203101c87fc38921fb0e2c01d50fb8c0643c432050f9880a190287bc0af1ca143d61e289d893ef12cc0ab89f6817f057c05f50f3815e13c42a350f18dce1ba401d50cf84da1c82409c8130fa927ce2f180b1072a00d46538637219e27cc2a350ef88d2413a876c299060632a2875c1cb21d336ac2a350e78f5e1e6a766c6ed218d106e20b8ecd0835439635889c8a1c707ec0fc82370509438637a879ea1bf0a641818ff0a1bb322404890db804e069286cc63b03962dca86bc6750c7d43562518408a1a7072c1c982e2a1a31be437d803aa19f347c2778546a19b1b8c13f871ea1971a7434c818704313aae3698eaa97bb13445ee873ca19332043cc90c78dd600ea862c1c305cd430e2cc8574a1830a1c11e50bf8e3208f275bceb70b1942f62738b891d6f162c0788a3a9bef0d6c3ac884f11fa242475b839b171e08ac79781111bed42ee399869896ab13d400748a991522d542ad8682960b0e6458282b4a1730c34185801aa16f152c55b4cdb86d2336a85ac67d0aaa42ce185875492cb1da43b38964a1633c940dd800ea15f155433b8c5ca15b1ddc3ba85b51cdd087611a821ca1570e4c81b4c318d9a30c45da50a9833e0b1a6adc63b1ab618f2853c15502ae329a109c2130075429639b81a106da0b32851c6fb0f31428619f814f01f9427e1c4803aa13b170c25787850c821b344cf509b94961df2226c44d0fa5426635889a6a12f1ccc34d50958f462144849c77706d23252848c6a9134d423e1c68fcd0f3e0bac1848c8aa11b1a8c4d1508b89ca2672844c6a91341421e39986f90f3e12bc3204f6f845e3dba842c0fd005a053c1b4908384160ce2840c335208141fe37086e3007541f603f8fb8a0f7191c330893aa0f319844a15077867e0ce4788c14f1e2141d62688ea10e8141ce15a82b90c2e044c23f87d4a0e319b4373906f87fa18fa836c9b31dce277a5f4c30917d141ae2d785ab005941a639b84e909d60b2c833c19f001d41960458121024639dc39b851a93df0a341798ea113dd417e182808b20bd418e1788e48a0c3) (ReplayFast.packedGroup 6 0x48c491b923d0cee19f43388bd8a47f2fdc07d4bd982c60a1c5ec911f0e7218245f28183030e05f4059823d150e0dca91ec595246648f45ce86f9095a2f948ef523d8c8619b437586090f2e061c0be8719047a0d0c8e6917924771cf447388f924731dc44df5237807648d601b814f18c6164a919d11f0e7148c6199922b0b5a16bc2738039006a09a4631859301f61e5c5fb86710cda1eba915c333091a0dd46fe8b7b1ec20f7c00584f30866373c9158592a45f17b4916c039072d48ae914815709e60e5c0ab80390bda32ec16e8542a453177425c5227915629ac55e88ed244b1cf44ca8bd7134948761ba921ca44719dc8a55221932e269c7c489daa43b2dec27991ef8016477e6e785928f2b055c3c987950bba47ba6e7c11d029e03ea514ce8305990cce8ef91bd1b9e4884911920b066628a490e83d3001d48766e8921ca4470e246e752219b9e0ccc514921f9ef229b400751dfa3be373a90ec9f72431486e33b86710e09486634c869d0e660cd42c84ce989ea33a401d5213829e003c27a858c9b9f373c5148333242646f41cb8a290666484c8de8dcf09ce485e508803aa42b139c2c5858d1ba2473c8cd4dcf94520ccc90991bd09ce00e4134921113f6373c00784330842146c8e7805317122a2c1c985eca4270dd479e9211007628dc2c58d1109663d840159042a42309a46909042a41f2fb4779520d94da47f42c5520b807612ac7af520985423e0a7afc4f51ebd2fee14f8bfa9b7f36fc4ae520792d21b0c4b6520592de27740828958a40725bc4ac828d06414806042808306e608f401651dd93ba273c4c189a5138e3bcc1f58bed177937ce1468df2a3672d948d648dd920225ca199c8dd236628a489d80f9066647728ffc7a90e4219fa8eec4e723b947f61d7800ea36723748de84e706f6190c8d9877d22761dd48e7811b031a03ec7fd84330e8e01846e8858b0b861e4c8ea839704ca0b9c17689c10f1224243e187451379400e8018946a04f409c4a94bbf8c862efa8d9d1b3229547ee21091f6a3f30c2c3a951b391ba46f48d9839704d2096c8fc803923d617b439087a918de473c89d51f991ba139c01c8c630b1547de1d68408a3eb016c05951f393a21b344e451f1a3d61c843a387a8a367237489d814f236617743ca879323d647be01d825b0e42452a8f6c30f059147ae2188489098d46ce46e913b029e473c273858b090a0ebc8d951e98e3219ec0d383730479479e0d3823ca3cb2aa45a28789230b1c9c3b0897f230a270a591c9d30be62c8a8f1cb550b22478607c800e91bb23748efc375145228dc2c880f90666477600783b30e71475e3ad8d030f1224243e1873f22f1237651488dd23ad476e48091d992d61a8c4b651d786ea3cf41cb83750076474e2ee8a370b15460648487c3230147465fb91cb9e2a1df246ec03506ea28a451b85912396162c8e888dd086600e46fe91d2a3ab47543b2876112d547564b9876913a5474e2f685431ff6046c3be51d18f261dd28e5c375145228dc2c8858b2396452a8e7c0552341473668689710ed227428e5c03511ba096c13491c30e4219dc8e551a59a0624048d28946a3971e4c3d451c98a8617b28e3c035007246ec29a85eca31b45e4695873f11ce229441a918d238b25c44ad8891128523761ed83df001623728e1c43109120f7a8dac02900560dda6fec421075a0f6a514d1b5145237f48de909ea36b28a46fe91bd236a00ea8e0c533081146fe4c289d11392269c35f89d6a37b055c0a78b88a3770b5c3d58752a3731aa44e151b784b609a48b751b5a36a181c7f451b5806a37f4273800d001244ec07d91a1005246ce8cd83d8a36308440c4517d872200ea6fecdfd14520dd48be8157213d467639e8d92a2fb163c07b909ea2e345c44e2475b8eb645f26fec00d0012467439983dd06ea00a46fe858aa35f33dc3b28970a35b362c3c351ab8d8626da8d3c96f12c223ac48a4fe984d23fa28ceca29233a10c400683dd06ea3cf40148009007603ec134858f0d32469c2c884ed0bd945f68be89dea353298c4ef51a7801203ec2c7803b04b609a43c987210eea452a8cec00d07b53cf60ab814f0b1d28a65148f3d233a10cc01b84e7001239f48d0851aa34b04144b886a912d5468e8cf89011ff9468608c80faa33f24044b8519d806e28a479e800d00120f6401480fb1cf92ee64d489cb1772261a8cdc4330a352cde1468b36a333254c4a689550c9e2522667c991199e264a5accb590e79035606980d5023e02528cbc5f90c4146564c984d11345464e276853ea3232644618898ea31f258c2688960a30f10cc210853ea30b2e4c4d04f3d945200e401b800d00120f741ba802901f60e5c69ec5dd0b1d2efe8c38d02945328a473e832b0efa139c69e800d06f60f043218f3d0cee19ac1ec802b090a122462c91830b16170c5df818b1a0645f48c78c6523092efe273858b0bae12cc2e18c591cfa0cac3be82a7177d463e4848788977f19ac63286790cee00e41bd864305061c843a482c71a0645f43c48909114e22c48c68985134e27445df89c8a31b31948c5c6170d5246264aa819712793cf65148e7d06561df41bd8643071a3cf42e184ab18b2340c8be9187a2da45e28c0c73d22f145f63ac876113a13cf669e8a291cfa0cac1c680f109ce0034321858b08b2119c25684a107b2))) (q (ReplayFast.packedGroup 6 0x1ce4303929122f60f5c28d802d239e164494d869723d14a6e042800ea2f70dd401d869d0b22097c8bd529180520f7428d8089011a020c18b9286a51f0ccc59e86df1ba20f6434c869d0b2200a401587351b6e45ee7fd82eaa113269c4e48b9313092cf619983c10c8645ec844873709ce13b427a8b7b07ba0f6c8e18375005219b433d8b3d0efa324c948858f13824a3c0d692958e6e0bac17183051e4d4a467fd82eb035a2704947c9bd0e7a23b445989b9176a26da59ec02b00524a3c59e8d02a50f0b8c00781c500752cf62e191d5001e469494382e505c606b459e528f8b1e03ec383c037006a1c1c8b95089a11249d4940928f0cda45ec33d864324ea4a4494a89bca53344ec0c6929782a2473a94ac5c323aa1cf44728aa925271e243c2921b0d9a26da948c97312021df4737836f090a16445fb8d04a51f422493a9281066637441ec859100521df46828ffb19260154030928da51a1a1418191c703ba0ba2946c7390c560baa945c2e919160174171528381660b928ebd1d523ad1e365f6878ca303072c1755089a30245ec1998643211210cc21084310cda19ec2e192831a064a1c945911f234a417c7a55287a50e45e2945d289223e4694463800f19160ba40bc82cb0a2a0234682913aa513175c2ed86ff007637bc0075287a3aa0bb48ebd1d70e7e23945549286a5072dec1ee83750b2200a40158ffb02a2150c8c8c5ed007212cc8b950898b8647543218dd107b20f6c6818029209634147fd8061211219bc94150898d0a0bac31587f123492cf68c88b3d00ce42244e78c31138d42265ac84d12112269a943c78524361b34942c6a913914a0e8bc873d11ca2aa43c2926d23e54a062c5927306e949fe4b590030be6185a8c0d27d1fe610c48bd87a923aa190c681911f22f249cc2ca9180a4fb37441ec848d0b15460628a906b0e7a460447388f90f2a49ee1be8970a4f31b3460e521b86fa25aa8bdc3330782190c90d84e709da3b645bd83db10a219b433d8a65146e319439b8def038a0bac9368f2713b6250c182917aa4ef065c4ad52758b5a2dea939c58b242a00dc631521b8666486c76c85df0bba48cc938c609030e00ec0c186ed0f321c64135517ba2f6256a936c6a91371486e33686e51ba20f641ed87990f3e00a4015904b0e32177c2ee80fb188a002401d9177843e09ac31587388f2b1dc43548c7c8d831e5436186c113851e564e286cd13990cce3ca920924da0ccc246917724d61e546c783dd07b2139c83584310ce2083c938924f0c0e486c23390fea4371a74134921b09662cce599800ea4e30e3c1c8926f99c200ea6d7cdaf216d49b6199848d22ee49ac93383dca4bb0a6c92e526b8cee0f62934c26104b608f2933c5ad229549968ad91591f12364a931c38f14a94946107869ea2ef1e548bb920987664822923c4b5007545de1999251248e12348bb92570f2a190c1ec86750b5a0dec4e091490e7a2394554856f2359495e33d83d8a2ef45dc19992510b5a495c3ca523582ae48d2930ca3f0e71497e153800ea4af139c15086810e7217fc8a55177866612341ec866d0862491c928906b0b5a14543ca86430f5231c492b9176a4bb0a9c0d3525b8e6a181c8f7517786f60e2c8bb820f24b300ec83f84670d3945de8bb8d02a4af41ac14d8e83145208cc0d09255a3c20cfa670c5dd0dea3382929c5d9232528a614d8a28a4a32dec199524f9fd2083c926c69b0d3e119c382524b866a164a924c15300753cce7998a50a48f0e343ca52458af61a642598704a48316548c991b7a36e0a6490287ad2481490e4b78c0912b12b6e56d873ca3bf13cc8ef5241a07e170291bc7390bd248ae14f800ea3bf002c23491dea453265c26889a6a44b21ec3e19224a43b26544b789cf134a271c4ac84d117ae17e41468e24a40b049c09482cca20b25ac8828970a38f0c0c5b05199a332255a327c9d1130a269c4e4864f13ad203e4bd880f136d46ee6228592a36f48148d9c90112c2463c610518d8312003a8bfc7c717ad2efe1828b608f2b1e541998bbf0af648440ab9229072d2efe3ca8333091a363c1e08bbf086610dc218921d09ce14542d6906b07a6471c8db923722fe46346cf83971fd2484400791bb245545fe8bf918d84d20e5a8bfc37b0c8633846cf918d1616096c7f49211001e3c342f787350b061a0403282d703ea062c8bf91af236645228dbc5ad09ce19dc8db92379b9648be0a9814f001e0a9403251c786661e545df8431091a363c8e3522b8e6a160c03251ef80ca003a8e3c395072628cc8c6cce100752efe24691ef07bd1e563ca918d02ae48bc5df918d02ae0ccc3ca922b0b5a143c273848d1b1e175c2a1803b238e0ccc2468d8f2456139c2878bbf0a8619dc7ac82dd16712efe8c685c30f2a0ccc91585ad239a0dec5df51b7a36e0e5a638c26918e146363ca8333245616b4287918d246e19dc33e91a5247b1eac583518d866648ac2d6914b245648dc21887950666190c1e085ad20d61454336867b1a060dec3d4918d0532460291bc333091a48ac8f7c4e71ba247bc1ec5231838619028c0d1cd23021c8411b823905020b348d251818d7a46043c34bd99ff6164a3cac333245616b45ec85dd23d61e525ecd22b09ce0ccc5ec800b075e477a5ecd22b09ce48d4199906b0b5a143c28a85af091a0f6421b84212326) (q (ReplayFast.packedGroup 6 0x4a8497682ea9dc7119c77152ef84264632976c1550b1d3b862338ee0a5d70df44b352e985e62572973c29906060b1a8c6c69b14564632972c58d0b22177463152e38272039a95bc03b256e003a970c79f203e163a7bbc9391eee26ea577c98d133a2544577891ea5ab0c94190824b04054b0e34a820d0b1e4b06075802ca577177c1998ed8a56f1cdc0e282eaa50326e451389b6a3531cdc68b8a36967b03bc00749f9967a46a493a87750f5a4a048d489f90e66139c1ba92b70d3e49d439b833325c1204e409819aa5732d6408a8c20a56f46a493a89f909ea139c940800f167a4adc8b24ea19d421cf295bc035006e0dd419985df0b1e1e7c0a68ca70e014a064fc84e707ba00ac014837509ea1ccc8d4927525021a6434f92c3209d4a068d492750eea2cf43d691a913f2139c1ba927509ea0f7401480fb0b1e170c3ba8dfd09da1cdc2678b3d066617743c791511b261a04321873d11ca2d148ac85290132079a8a8c03b1a2a003a4fcd1a924ea2cf43ba87ad235249d48a88d5106ea3744219818d006e318c230877d086e39bc6c78b3d0666177c95e858d0d0205140a689f91bd928be517873ea3f71ce40f3917b8c0e47c28a8d151235249d459e833323f619fc3408433084245ec3be83d7031a1dd490a8e6f239e04943d683711cfa1e3c11a91e90d361cd48f881e6a2f749d41ee83750052162c2c88c4525aa177401d86f722f547ee8a891a924ea2cf41998ce325724b0434392150866108495d92bd0bd945468d4927525022cf48a8867f08664a641ee8375005248fc2c851778ed2248a8a8d151235249d459e9164a2a346a493a9281167a0ccc2ee85d918c6164495391770efa06343ba811b086615843c78c4500760f6434391510e7207040158c93043e0c3c13581ed225d45de8fd83dd07b600ec014802b0cea1bec62282891a2a45da8d4cb3d06664adc8d4873309ce13d45bd83dd07b60dd4014802b0d321a7c95f904f02fe4b0c01b873725c61c14970c5df25c14b8e27687370dde19d48d1929525c34a842c752c381f6084c259858ea57f1a64131869ea3532cf432192c3257e170c8a489bf0e7a239455491a91a4e3ff296fd1af18694b565bd83dd06ea00a401585911aa23fec68280090a8633f42f692cb8d3a00e410c52bf967a4adc95f92c10cfe0ccc21992c3084210c467092532596177c96a92dda0d64b6e2bd803b25b31bdc69052d5967a4adc95f92c10cfe10cc210843119c2494c96185df06664b2c1eb851b25aa00b4199803b0dee09ec10492d7837e09aa96ac08300761bdc969d1e9001d4b2e2ef8b7b07ba0dd40148591188a4ad2961cb3d256e4afc96092c30cfe3fcc1eb84330c864a442ca851520d64b448a492cb137d4b460d191c6a59f06740c452918b16119c28d921525224b3601a8704a5971cf447392c991f21ac44b68c0912ad4b1e37b82090d354b1607a800ea5872cf419990e6a58319d467185ff257237441ec927d0d32412c379815100754afe95b8b3d06661a1c340842125724afc95ed2bd22614afe34085ff2346496c3f8800ea57b17fc6718f030bbe1e3c730869b04be00ea95dc5ff19c614fc2ed803b1c0e1a6c32082091b6d4ae62ff8ce316f60f741ba802b0d3e3544109904ea56f2cf48a552b5807647d60df82e305d60c248fa52b38df6070432052b18f3e407c2c5528d83460b1a8ebd1d722f149ce16481ef0599496e14e916aa46f49cc89d92970a35407e2568c629d9f08d41664b3d86662cf480f927523923b3c92b867b0052121493e8591254e35443be8d0500b631149468c92a3931ccc273877506ea3142767cb3d254a19b421084330666407c93a88510eea1df438891c907ae063473792a7252204941b884671b3e08d434d8735246e17b401a8ecea39349d41ee8375005200ac2c585911aa2432c682805b0072472280fcb3d0782190c80f87330e6e139c27a83dd07b60dd4015866d0cf61a6434f904f0dbe05ec5278029236a430291bc54323e3014c00751e98c0e084c34d501fa3d22cf41e08643203e12345bd851520d60f6492b84310cda47c492d86bd25621a4491b8a4ea56344dc00780f50b26170c0aa92b3053e019289bc607226d496e8f887a9255a367c390800f04621a6c055925aa3e31ea483f8721046209f434e84670075407e8f48b3d203e495c33d8029005612141ed927d0b224a9c6a88d05001241fc34e82190a3600e413f91f0a55b03ac07a92aaa543053407a82eb02fe003a892c2eb05c64494007501fa3d22cf4952866d08660ccc32192a107ae146c88f92a7255a1af434a86912562170c9598085203e003a959c90112de25c44b98d2b19ee30d280fc08d203e00b2958d11f07ae190c2c686fd00aa003c80f92af9202259a80fc1a1031206b480f896f138e27747d08bed1839407e0d6873d11da23944598aa9203e3e844b4501f983a407a956c3c10c864ab4527c90112de24bc80189691a561cfc5278a9aa55b023404292aba51e00b2954c5430e7202bc50e52a78b164a5c2c852a59ba21a14951c6dd17d54a861ee8375005200ac2c5859102a231147fd907f0d3a4a7e6db82eaa3d32cf48f4848d1b1e0f642188ce106662dec835929d8dbe3b642ef857b1a4200ea948c58d0dfa0154947cd9f001d47a688f8333167a3b642ef86df0f324a3c219867b1422) (ReplayFast.packedGroup 6 0x6ac8b385dd198e1cd453c4cc7801e180c8d8862f22a129e692f8738858327e427384f506ea341427383dd03c60b041ed8437086600a41ba84f509da1cdc1998cc70eea1d2453c809502c6035c9414cc789ce0b0491183da94f34bc417242c189ea139c39b89f903c60ccc32183dd07b6470c1ba8dfd0056331c3ba8a7910a2472433d87110356003c16080f7068205fc95042c1858226f27bec19705de1b343b08e651ef90b06276873d11ca1cdc2678733210e12d42c2834102fe3bfc16050878e6e1ccc9484a7993f2139c1ba84f51a0a331c53c91649a7b07741354a798e6e13d453c89f9198e003c340877d09ce0dd439983331a7a421c0c481ef1f99421e0dd8680998f139c1ba84f513f2341453c8cc709ce078c1ed867b20cf0f043218f9d98ca3e749368cc9a4ee250a663c4e7198d29e627383db0cda33248b284e707ba00ac0f183db0cea06ac6fe837509ea27e419992bd14f2003a664c4e707b619b4663c37509ea453c4fc4a798e6e1ccc53c8cc71992421c8d84cc78e6e1ccc69e834103121614317879e8583170c5548b450a5226844d48761213907ce10b834083c727e4199829b0582078c246851520d63a0c6638a2883c70b0427389f90536078c0f984330a261d346e882cb0e723d7c0be800e83e70b04273851b010a27e40f1829b066607cc6e8927d20ce175c943506783c627e416084e71e960ccc28d81f31ba2021491e8aec83e7021404690ba83c727e459482c109ce078c21985131ba20f6493e8f5f091207cc00784e7053645aa7e1c19f1f8507ce14d86851a0a419c34285c30c860b2c7e182ed03e615842ec91ff1a061d6c35e8c3522f1078e4fc82c109ce146c04281e32307393c62050bb853646420f1c2c109ce146c042800f13f20b04273833316523d2c28d808d010a42ec242858b07ae00743428d51091249c414d819f2576460c2eb84b3247a078c16381f323fd078e34282c323fe078c17450bb853642ea95dc29b033e00ec10881b904fe0ce416181f4a4e30a6c33f919187ae42ee741802d0672082c00742c196f60b0268bc8ed11662ef2552c9db13be27244d389d1130a1cf42fc8aa4858327e41ba8f5f16520f6c1608677229d29e607b85df25c10b061ed89f906ea3d7c59482c10cda453a160c9f91652470c1ed833306ea3d7c32192cb0cf6003c62c8a790eb60b04276858b0b86340c4dc86a90e0f276c4a189c90d9a42ea160cf5f07ba003c01580290582316459487071a2e1ccc8c8858a9a2f2ca462c87070f523d7c14d8d1724e2430268bc03b2362345c12c8720a4e3316401c91730d7a12cc2c78331031206b493689db1286272417e913494f30ccc4fc83751ebe4b2c0078c590536460c95d8a7924e2308a7cecf6d13790b0614d81a51f3a05ec19c82c105c54b2e4fc837516523d7c8a7d14f001d34f6198821125c234f4830528795da0c1c9789286a36346c401d5291807608440e28188a1770bf461a4a79946e3b642ee858514f200ea6bdc6df2289341662c800e99fb1a6495f870493f30ccc4fc8ab11a0a49d43ba877d0e8e1d243d38d7b19260f741ec84e7031a48dc33e8671254e049494884ab005a4a2467e85ed1b3e447c0aa8f409af727e468292750eea1d1c3be8e6f090a35ec27392a7031935ee682927513f21df41b78e6f090a0db43ba87a70e921d1c55883330c860f6c6fe84370cfa19c49868aed1caa3fec0d68f9d0b1e164498085c319fa1ccc85d91d522c235ec715890911624a02682cab113f24c54682866b0ce6468c3388dd107b200a4246930d0ce6139c99185130e9a45ac45d523da5e202ca682c9f9262a139c558923d0cee49ac6e8802900561234991854b0b1616446a88d050bda00245fb80390dc24c9267dc03919f548f64fc9315156248f46e883d9005200ac24684e72646152c2c585911aa233f468285ed00124b2c5fb532584321a72991c4e7254e146a91ec9f90cfa2ac48d18ab113f210cc91e532183960b8a98ed1f11e814c5e27392a72276318c825c037239d3ff618382c6956327e4199904b156219c46e883d907b600a424684e7261a4a9c39c851b0c4e3ff2825c9f90f422e945bd877495630ccc4fc93151562139c6e883d924fa00a4246904b0bbe17749538d050076146c5fb86f71ffb1d1c3cc4ab1866627e498a931d262e0f04321867d1ffa25c455889c89ffb27e41998ffd26294c7e49d889112a53ff633e931d262e0f047fe8fdf0d6224fc4ab8e3d832e38f4448531d8f4a3b6498dc7990bbe1774562531789ce4c5c6e883d90d0600a424691b506224c3495382c8a62f19f427393170a2a4c6614c830716c21ce40be88baa62f10cc27392370a3617a48f88aeca62b27e41ed867710954c4e0cb931189a21f12558c94312b617c40cb8ab111214c3e16682c706260242986c7370b2235446225007a00e2baa985c53f07c22ef2984ccf70ee14c1e5758b5118394c1667b8771069625cc7498946a6071dc41a58b8f128d31f69298cbd0962102a327d1cd0c9e1dc463e86a515d625b26afcd5f183949e64db927912cd4c0614c8d691f8d030617180c105d52a963668aa516754bfe1be895ea5fb150497dc4af08154be617682cea5ef016c0074acf89da2b3a97ac37d12d14bc60aa92f0a5e705342a352f1829a163a6d9cdb313314bb660e8966a543))))) (q (q (q (ReplayFast.packedGroup 6 0x16b47708bf50bb636bc95f8c4126321d6c8c88d029dc31e9498d4bf58096293c246867707be16b428a86791eb215e45fa8c41263246925fac04b149e123433b83df20d6145433c926b0cd615e42e1864313f6288435e820f26322fd2710c9bf198f401c4b34bf591ba2404976895f12c638844b44a4f9dc2420c2ec8333009615f45278a51241a477453a8bf507660eb43218d9323aa331c2e1873d11ca2aa487a87850d7a37ea663c5c3198e46728ebca231375331e4728aa9198e43d28d8c26304be1902860c5dd0bbe428c01d5083809649745fa8ee10b2a0f043219264a033097c8414bf59dc24064199804b0afa293c528920d2182477453a91d524ba0ecc2e1848d0782190c1ef866d0cf62fd44ee9191053232ea5fad1d50b86270463283c117ea4a4c48488a70f86185c39f818b236129d61b48a74a18340640258a4f0b66294492e8ee1241a15f424685950666430280cc04b149e29442ee85df0f4647ac01d86ed2031430600585c30782190c1ef866d18ca46dc8ea91d7132a269490e93111cde062c14c90c0a3af475439e88e515524a4c4d48f891331293e770914b0096123492e85c10252049c0138ee1241a00342be85c306660f0432192870bb20f7c681866d0cf606945298a4f25f2475a943c04b24ba3b842ca83c10c8649b49105283a50e45e292ecee1009616b492e920d076615e42ca86430e720a649415287a39a1cf447388f90f2a26fa941d179239a1cf447388f9260626fa92ec333009648962be906b236f0a847344ee1a41a0ecc006804b0af612341e0864313f6288477092bf0d7a477401d85df24ba48948278f13004e08d42e0927719fa0f7c33a848d0b2a0f048db527798a21dda912c5df0b8616541078a51138248843ac8785244a242292ed20d009615ec1d992bf1dc200ec2ef89fb0d7a28842e185950c8641ac2d6820f19ea0a6492e89db12b6277c17992dea4bb33dc98288fd11ee1f0c554873d0f0a2772906c04b066627e424683dd0afa41ac51ed209147a39a2904c2a704160d028f2c30d247947762eb85db0075472e2ed8daea39312cc3815191a526240448488a724fd287618b82e48097012c1d784f3001628748c885911aa2472a8d8c2ed2601464602583af07660b048c6d26d137d461613f92d6a2df1bec6fd4a498efa0f545244ee39dc625fa8b3d2b30d0d3df67be90bea107096411e50679d060ce27bed25d06713b8e4c889c313422c8e2688b929487081c69e823c943b48240254421894a12cc39042c189e6354477192bf0075012e02582c113f2108450e8a430b164644242836924d6452a521ca1d0842012c16089f906662fe47af8591065e2c8c3ba87490e72290c0074bb98f4a3202591c421229610844fc81e30582012c50e8bf90b2203c4675926a9487060c1714a1d88420b044fc8333143a48348c882a7210528768d882a70672061c6204421858227e42108a1d14da162c2c68eb714ee03dc11d8467001e181c9774a1d866627e483391e3066627e483382c1188e28f439c4421858227e419984211d6e083c5214421866627e46188bb923c50cde34f83370e71012e02582c113f20ccc210906722ce3df459184851439459e19989f90096108483391e300960ccc4fc84211772419e62c858703e53df68f18c478e6a161c6234cc18e6a0baa618c2a719812ee62c38a3d06752876591858703e628f41a0820f042a00b4092800f143a482a591c59114f30cc434f41f3854e07ca50ec15500c921d62ef82a901f23ae4905442180960b044fc833314da162c2c68eb708ce083c210925f0671108610780f714da29dc11d8a1d231906e614187208097459c3848a79084247240b48c65058227e40f183330782190c8b785c317f216446a890670eda2c8c0e7867b24ae0f6c238877d1ace0d0c19887110e3206e401d84910bae012c43a89cf138e47743b0837f07021eec618487598ca1cf44728aa9168a47947b6822d10ea46143c2487584a626dc36686bb070221d2025c9dd25d2012a0dcc1b904d5012e39f88f10f9223945a288ed1166261c4e585c313522ee465183e31726090c0258ba09647419c8b78a790842078c321877d0b860f041a18b2317ea25644e789411efa271a5facc65229a239c45292770ec225545fa893ca4ef453447388a518ca460c8138617032e24ec366893ca0cf0b044fc916f17f235448b38a790842472415383330c86419c33d92770672084401d85d7154b49b45525277a2ce419c92b802b03c627e4160916f17f21644938c0f106f1419e0f18a7920cd45be8b3842113f2472415382c1066649f42c591910862407c105833906d208e48b751678842459a911c1bb05c607bc0c44cc78d821e12210c42113f20b048e481e30666331c42892e501e20a9c53286ed04220ce41bc827d04d6060c39c4cc785820ccc958442193f20b0497280f723920a9c53c83330d0219fc219842124a6331c2ee92b4998f0a9c6639190a39327e4160920d23632fe48f151918b16163424280f10059460e6958c34a29f03dc1a050bb8cda19bc952509d85521ce253cc2c114f227e4843c5ff188129e616089f914f219b46e88f5f230529e616089f914f244ec07c91829bfb12bc25986409a0b180c7ec4cc784160ce41b4914a94f30b044fc81e307ba0f6c1ba8dfd005619d47af8d510b16) (ReplayFast.packedGroup 6 0x12f64218909063e33543c3447782fe3bd220cc351051a0c7a20bc417083211dc25e508382be1f4a813d06b171140669058a6c8b7b16f48e94fff8bba40827efc33b0afa3b627becf330ee93dae3b08c009ec30a9c1a0826b22393b861548f6a9d2f0a8419f4e6d98b2085c0c484670d36099c3824e1ba0d6147a6d7c3f7077d2a96279858d0b1603c422e802c950303e45368e690676164c8358129090e1702527c4e720d6147c78d8516941328240074a438e6e0d02520c6e31d2d28f67ca854693f3119c37086988d5f1abc50c49a58a2e147c0458560924f39a483545bd88c6003a2bcc463007510c60158ffe819f34ac8a688e50f862aa4067433395f60cfc130821a819f1e1c81380cf1de637dc4e440cf9bee2742025c095019e012c2468a4f0b5a19ac42540cf812a15e4025848d0b2a0ccc1e08643019e44c476c84310b5a49d41ef84f3230e4992218c3330af2033c3cd8ed90f5d0f7627980d1807603dc2c940cf812a012c06785ad091a0f7c33a866d086603444fc83ad0b6613cc2bc83af0b263fec00580fb159e29442ca83c10c86499451082332481034602580cf0b5a294404a8579091a165419983c10c86274c6c783751ec20f7c92884330cda14fc93240cf812a15e4025848d0b2a0ccc3218d8f019e27e400584f3075e164c08e8ffb01f62b3c8c689fb21761af406883d30d0e43b477040d18782190c91086b10861033e02585790666386c273906b019e160c6d740cf9c36139c04a8579009641ac2c980f9019e420c1d98e4e819f386c2738095009612343368f59188102562bc83331fbe02545208fdf012a15e4068804b091a0f7c1ee84f30cfa28f41ba85930b66002c7b08333019e3fec07d803719fa2bb48ed40cf81a2012c24683dd09e63d84620409581a20dd4025848d07ba13cc2bc8fdf0b2629442d9800b07be10dc2198f611b1e165419983c10c8616f49298a431ff603ec0a28ed90d024994510823504661ce414592e7012a033c540899512b226944938e6d12dd2a0639e88e7156a2bba521c64306d249445e092648b7b03441ba804b091a0f7427985791fbe164c2d9800b07be10cc7b08d8f0b2a0f0432185bd0a7e03ec01b8a4319fa4992521c0d106ea012c24683dd09e615e47ef8593001616cc2de80fb006a363c1ef84330a7e29447b085951486288411a927694870f7c33d83dd001a0f043218c650442489c5218a811cde42fc0c58616948747548d9921c8b7b03441ba804b091a0f7427985791fbe164c52891c31ec2363c199836924a203dc55286810b7a12d401d827b14852a960688375009612341ee84f30af23f7c2c980f714a20da41ef91c31b1e0ccc33d87770e222a947be4fdf81a2386e025848d07ba13cc2bc8ff297eb40640e64b51846a1dda555c73d0d9a2aaa558c7010f3d274e39b85811cd110c64ea8993232a308219bce8305364c3a0f1c9d31d262552068c57900961654199864309ce143c2d7851520d616b40f18b510f363b643cf87490d7a0cdc558800b075e0f4c2c986831ff603ec01b8035028a1c040688a21003a08d41188233059e07d40d689bf1fbe3e8496488ae866f15e4025848d1b1e2d441998ed90b5a41ac2738337086246dc8a580f71c3649ba19bcdd11eb2164c19b914a96a315e40258b510b5a16bc2738bf513f2002c1d783b30b2603ec01b8cfd22952fd60258b510b5a0ccc8a5906b17ea083c5104b5183c615e4025848d0cee19e47ac8dd10b5a16bc27383330b262d446208ffb15da4692833ca29053608cc8334b5183c619dc6e8804b091a19e47ac926b0b5a41ac287859513f6494462886bd160e2d427cec5f116752d468cf88dd19ee4c0c5a892ec83c7012c2bc833303c63e7486050e78dbe27ea860c5ad21cd3e7619981e30af23b620f1c04b0b5a0ccc0f1867f07a627e45fa914a83c7012c2878579091a078c6c79192954b081c92341e3809616b483585150b2a190c0f183d30d0a2a941d983af13f6288492886bd0466471c770c9bd0e7a239c47288f915524c1497689de83c7012c2d6848d06660f0432189f903c6495c5fa8f9c9b5f164c9048e69055247f25fad06b041e2fd439a860723c239a25fad06b0d3e160c8db4a4f8ce20f7a51ec67707bd15e6527804b0afa15ec246833317ea15e42ec85d70bb628f46d7867d0ce23d8401d8cfd1dc232ec14c91da9dc3452c53a8a509b5f28f4025848d07bd28f6025857d066641ac6d783d3147936be02585ad149e15e45fa857b091a363c7ac8daf239527fe49f89d712da255c492819705ea27fa2bccbf5149e012c2bc848d0b2a0ccc1e086431dc2464452885ad0f422a043bb8369046a2ac451083b321821ce414583df0cfa4564632919d19722f5c268887710fa29ac93f91890ed21fa28cec93f13264c4c4ab51919dc2177c2ee8bf5009615ec24691911ec236bc01d519197ea3b84025906b0bbe17742bd803b25b2452a841d25122953b865fa8a4f009615f42bc848d0666420c52885ad1dc233ec1d983df0cfa19c492291b7182e476a8c4d1890f89420e5fa8a4f0096123467d90831ec20f7c33892452295420e5fa914b009641ac77085c30b2a28841078e2113813b86025857d066628f26d7d2bf229528f651e89f897eb293c025857b0af2170c24683330782190c33b86790cd6363c7ac83df0a2a)) (q (ReplayFast.packedGroup 6 0x1e241bd907325e9309e0678021035e1a147b586431272396c613914d1a56460c47388e50daa1b5c55487890702280c4df883511f21adc35c87b706be25443b88197022a0af2613ce5b0e7a2394554878906f641cc6138966a19f16548358771041e0d0c59a507385363a0c71841af8d0a033c0108f6b035e26da7b5c461098a0f5c2d5848e835f06bc3ac89be835f24e43218b650c861cf402580cf004206bc7b5878325d93dae17e87c30f0e1af47b58901233e37dc4a34f6b8b863e3c2ca8f6a9f1f2e247bc91b31d4a4ab48d04f6b91ce26fc383c8f90d772bac4b341af85fa190c47688b31da217c447388a511f2239434280cf004213e420981af06f61e0c0a0861f09361f8443183f10fd20a2c7188e83137e1adc3838a9b032e25420d7c0cf0042170c3c386bd0d761654835820f0d361cd40d7834324711aee7bc8f8f251e42f20d7cf6b20d500864db81af019e1a1435d89390096190c72d80209ed7083c839869c8043223c0108f6aa0e7160c19f4f6b9766309c472896115521e241bd8f6a80432ecc4728aa90041223e23084c50b62123a010c7890be21db434487090042223a7c9c461098a123a7b5c2a11ecb38c466d91469dd339bc3be46bb8d7624e2212c6b9084a1e220c9c95b19923a6454d83c7032530c602a82cc8d7706bc06786850c86263472d87a917660bf43848c350d761af40158461098a45cc39082570d391aee2f888e515521a243c48c310d721aea718c33b067203c47184c3191da22cc76885f111ce23945548689165a1e2421286bb986200844ad442591f21aea0d7c0cf0d0a06bc4db89390c860bf439f842513193a6e1bd837d12c20a8466d892c884b190c38484250be223c43e4876d0d1200847b7888f9d362542212c7090c86396c47688b31da217c44728aa90eda1a2401089511d361e1c57e888f0d7a0f3421284811f12267272dc7651cb5223e74d88e515522bf44474e9b86f60df44b3829b1652336c528488f8c8623b44598ed111ce23c43e488e515522ad43c386bd084a3a6c4ce44258532170c2b2852309da32ec2e985e90c0a04b40078425085243ca0d7c9b71272190c39e868505fa06ba21cc605111d109627691930a820fec1fb80af25a506be3d489bf11ce1ae435b87590c8623b44598ed111ca2aa447c8ab50b8615944c68d711dd22bf42128439035e464c4ce4ee991ce1ae435b875911da22cc76888f10f92239455488f90aca3e1c3db8d7119e62bf435e8a03026a433c1ce4ed183621b5c7d04c3186f649ec14d8e83067230c419d820f034a1bf41664e9b8ba23a743e94e67932e0f3424092209c63083c0164df191e21f2447388f906be3e4c3b84d718be2239c35b88e5155223b44598faf11f22ad43c181410c3e126c3ac81af0ba524b65288eb6917b1b5c45cc37f0f0d206e230848e84eb0d8413a47b384663eea35dc6b70a4b3e1c77440cf819e26e20d7c5d114061edc2d18e9b0ee1033e4db80cf0d0a190c0d7893888a71b343b0873f226a239c47688e511662aa45de8ef309360dfc0a080330fc2206c43181b507e205cc42b41af98ca104c17e81ae852f1b347b541af8d9a1d8415585650e7e44d461a88e711da23944598aa9177a3bcc0a0849b116e06bc0d886cd0ec239343f08863183a0fc442b86ab052d0fc624d852507520fc214bc86b104e0a5a067cc650e12190c067876d08a6270c4aa893d032e0bdc39f804b11ce20d449680211321064e17b86bb117222f43ec80771be21ecc15c4021832e0bdc39f88e7114a185c1e3847f11da22cc411819511e21f244728aa9106a064c36a802107023dbc6b886bb0e5222f46cb87d880430bdc3ee88b90d76008474c82911b4d35c67b786bb117222f43ee87d91dba0d641cd4193832e0bdc39f88e7114a185c1e388ed1166208c0ca88351bea35c4394819320e638c415c4d7185ee1cfc47688b31bea187c31088e51552239c61a8787093605047268d7109aa3b42229c453136d24b62d68ea50efa019c7b2485b86b20af2229c6cd0ec2033c34286432306170c22984e70b5a163402585170d1f3a942ab8dec88a7453447688b3176a23945548ef3049e1b343b09183177a126c47388b7106a22946958c650aca216c496894b1c9a37d41be86ab104e21ac26a8857052f0a5c00184530d1e1ab4733485b849e050424d86ad10b624cc3ee80330d561f4440d80771e1206d242dc6ad049e126c3b0837d032e462a383c73f11ca2aa447688b3186a187c6798e4d0746216c1e741e3893605042e940cf8eb631943218565019e453447388ed114a22dc45981e31392274493d870723e62ed45de8cc906320dfc356849b2317393430b86ab104e21ac1d18e6708a61de20f1c643229a239455488ed1166239c41a88f9114a1d6c0678d2b18ca1a148e584e70d52270c4aa893d03c6462c7d783810d721adc1ad81970b2a0f0415e8067022a14643db854914063bdc4d051cb8c86453447388f91a56229441a86a918ca255449e899103c6462c1ad81970a020af28e1c0af07ee003a8dbc2fd05fe24428d9c0851d4946763d68776a3231df42308e6ea30f1ddc11d8a5093cb155c4f250c1814a003a85dc5fb0c3d279627389e49c373bd423b81c5249936162a384290a8112f63e1835109793356813906b1b09210e273808d1c35105e3df8873082d) (q (ReplayFast.packedGroup 6 0x12c0f189b71cb617c4321873d11ce19ec5a88c010e66133c3ba877d10ae1c44628869b08c208d4774802d06d635c64b3828d12a1300639e88ed116635c44bd8f9d13392d4633d864314a23004399857f18a22d4434f4c018b2a30044bd898d07963e220ceca51239606720f1c5c309da078c2d68b890b16145c75284610a9a3ba46f641e3936e170c39e88e7156a13b4344876d0e1217c40ce81e30e4e1d944af896107962dac53392b9090208b445f41e389da17c439e88ed1166239455485230aca30046b887870c3e078c7d04d718b86162c2308ee90b1a036439e819d11ce21043c189671be62542600c73d12f6170c2f8819d11da22cc4728aa90b2a30043c3861f1f420504127849b1d360f2c5b58c2102d63ab2600ca51050216542f885650f06127c36b873d11ce21044b3898d0ba60f2c5b5813b1842062c3978321064e0d0c80d4b6581b237ca212ce6f09790676905892d06d20a04107819d1dc2003a0cdc425033645e23adc1110489066e212819b0c861d6c60091b90c861d6c5b2889f0f0930068f98c00884b10944de4bd385463ed2192c1ff064910963218b6517a646bc0cd842500421c24321873d0f120dec27c81cf0aca4bd493d80951d7635c427382991d4a33d48fd4ebb8b2a38826b8c8e70d6e2cb447887c911f21e143c482532046349c4a34bd38c862d945e989be98e3131c6384bd3a3d635c4212819b0042073c321873d11ce23b447888b30f92025475d89b70eb21e1435e878906f623e48678d1304a613e438485650be22cb435b8bd320471ae4179911897a70dec2738bd3129a03e41548f5f194639a42308099204600b275dc7590f0a1af43c4837b11f2433c6899183001e18142348f791d7647725e9c4e717a6003a8f5c42500420a6c8d091eb20d6118462c8f5f241b33d400751eba34247aa904c2f3129144663ac835b223147ae01680951085109621289bca3b7241c6934495893a12548195119971e0e042d28033022244627c7c2b30a0d10964df89b7033635c44c686430eb217c4627873d11ce23b447288b315523ebc2124d71804219ec4bd4a819022003a40acfa1049e1e1a0cdc9bd03361d6c63280210cf6073c3218565102a27244e8898523e61cf451dc8e711da239445b88b315522ed45de8ef3049e126c72683e502821f844358a9d173e05c40da4815833649b234ac4e70a2d12f60d192e683c7093c0f1419b8d2a012c2e184bd033626fa25ec4e720d6409c2c584610dfa3a920cdc6430e7a2a0434a90ef235e170c010867b039e190c47388f9102a47fc2ca89671476003c30388e70aca26dc4c6819b051a1ae46b884bc902b1a5454085c30042476c40a8a3b89ea16342c580ef14752056321867b0556239c87781cf0335204630389f91f1e00ea0cdc8a5136e25ec4c6800f0be21adc1e5816914fe1ae40cd8811102a4ae43ec51db80422a048d7869511ce23e487785c30b2a476c3b8829f068647ac230802d03df049c0f79204a3d70a7c27a859300aa49ca0f7c1ef05913ede0c58fb6a1df003430290eea3b72a048d788e711f216543b88643004219ec4b383550d6e08bc4bd898d001e0f2c3e881691a8630827c7c6e323d11a5634a89be99e702148e34bd38c0a11a45e983be8d2b170c54091db0096008433d864323d62e2434a8cf300aa3a92679cf790502003c1b9819c8d2b139c2c5828100563e3c0d189a50d7a1a547528d470e7a08f4161801d11da23940fa88b3155233ca8f5ca81235e0084321859523d61cf447388f923ff259c6048950a3d7190c39e88e711f2068c2ca8be125cd476e2e180210cf610c47bc8281005647ac8ed800ea3d7181c106911f23d5476e27a858d0b1603d4233907f23fd06760ce820d047933ce0d68cf31f424bd28b1caeb12d1405e575895e98630a7c6184b5588c23162599c0f723b52a06010867b1666170c0d7820f22c6170c0d782810056139c905800f01f20aa4540859308ce1ea42638721071641fa599c6430042170c39e88ed1166405c4728aa924162ccc5368eb7137e483439b87330d361a7c35e858919e60dec1a04b338b86482c9048217042a2d5490e85c108c22cca90ec12701e2164c233800f202b0aa45409015007548262e1921d2412170290ec0f102523a5a906c217001d40be81784610d3d482e302846913f229041ee51ff898e47fa904c4610d3a1a7c37086e3223a1ccc2c9502f853640bc016501788623de453689b7041e003c30382a71b3e4b3c35e9016a3d706ec96751638c0e06741539162a3b7181c520803aa3971ccc2bf9250a3430d8c140820f034608f28cfc03b01ee39a4813519b8c0a315a8c5d24b0d39460e27680f905522a04574834122e7176c8a3c2150075344e3038d12a17b0aa4540452586fe1492818c6d507de187a7d8c5e9001d008601089bc9b5f06b4171417590821ae43ec87b71056280c09d832302ea0c820d7d06b2179033e30284691b5d008634280cf00423dac27381af0b5a012c3be8ee90a2e0b7c75285571bda0c5c791858d1cfa002402985ed19f640c40e682e8984f41ac2738843011a466a0d7c1af0d0a033c0108f6b0c86012c613893b13921d648a3890112a625a40cb82f70e7e30d447388e50d7a23e441a8aa90f120dec867835b1f620af28a3c9c90eb2012c32189e512420c0439f88e51552) (ReplayFast.packedGroup 6 0x6c8c15081804e0694822c087177d30c61b281b900960084618802d08c2206c38b90449863008461881b90dbe367c86787330c0a461c50890811db2177c86f803aa19f1b7c6cf90cea30f1a1400d80210dbe367c0dc804b0e661814508918396a242068408c7296a3008476c8799197a341c38b8b50a103177c9094c3186ca06e40108e2b210230c46bd802d06ee1ccc39a8461254e47b2618c6df1b3e068c8c189f90d361a6496382351861460e187860519fa44ba840c0210dbe012c0dc86851f2600b46cf9081219f27e434d8699258e08d41198c3188d2003c27a8c310076177c2c650818e6a1814007807d060a22ea27dc4d1136e259c72e84fa86cb0084840836501e22982840c1b90042405c10783630451405e02586df005a118440d92190e2e1e620dcc021037238ae3d191b89a7f32043cc8a179ffe45f20f7cedf20c106e6218802103721a1450b90ef1a7e04a4715829d03dd3e8e80b89849c5704a4007829f03dd34fe21886df1af61704303846120861a7486f8218942f0a6c50b812903dd285e21886df1af61704399860708c21a7410a8a170722248c47dcfff007506e621880210dbe19ec47d81b91a7e38ac4fc86990af63e0625c8ed89a7f10c401085c11a7e3cce2309044837319ec21880211d5a06e469f811d0252298269fc7170cf6006c218804b00421b7c6bd85c10e66181c30284610d3a248c76c8cbd1a0e2d462af844091f719ec0108b51086234fc0938129060a23ea715c7350c0e06949024d3f886243bc6bd83770e6a181c0d282cd19fb01f40074b51804219ec2188ead16a206e614d920508621b7c2e084c5190206e25a8c67b08623ab414d80210dbe48146bd85c10e66181c230869d042a248c50bcedf20c23b62491c7932102164a430c0891f7110f635987d11e120ae41f8cd430c2a141a010c021138109260378a1682e34a9c7524021804209244ea89c723ba433c34081cf02e10ea66f6851a8493433c0109165004210f4632824923ba433c33f84130d02190c2ca85ad22e2073c81283a91776239c41a88ed11ca22cc554888b12460be41f8918313210fc617c807517223c2439384d51c5621841f8492392460bcc8c1443d936e008486791650492477486780210c8610f42f8873d11ca2aa447385b10b5a1eb47998f810d8625445a8828b0eee0d0c60e91a696a334fc4c64a8d841e3b8221ed0cf0b5a4774010867f0c861eb47998f81151a10f4214873d11da23944598aa9162e06b467e85c316a133f686780210f5a19fc02584ed019e2944340877723f643cc6c282d31b12003a546c02123ba433c2d6867f009613b406782490b66025c5288a8d0bae15f42bd913719fa1cd47d1800e951b008433f8a8d085a464a546c0210d0219fc02584ed019e190c8ee90cf0b5a1eb47998f812406461c52885b10eee08e40fa82ed151a1cfa901c4ed037636148cec0af001d34fe72d899d12a246b4268837b17423d944b34a8d89da23b4459888b151a0f8426484a50a7d2e863b28d3e915b1a8c4b544538aae145a1d4c6c1138a255c4e682f308a509268ee90cf00421a040e788ad138e27540b8d19d06861eb490e86c30be225644b7876506fa0a3460e8909120e22c43f58841162e222c1d49203063e013c0b882491741487652585b10ee93ee62738fb8915b00843d688ad0eea433a8fdc23b047207d27c0c9571f020d144b64a8d8c8617c43618095151922b68ee90cf004219fc34086430b5a29448c3919d06860da411c83091f0200640fa81ad115a242445887c3162e1cfc8f9c2f312a522b67c091f3115a30744b448ad835a22b458b51f3a3563e064e28957132625b42f882f30e7a1d941be828d11ce2394478819d10ae2aa43e4819109aa3e0437e519d8042467486751878042433c3d69186a3d713b485851dda19e008434087ad084a1dd2229c76108a630d28e5c4ed053235d47e58d690bae176c58551b9a07e1dd28c1c45303c544ce1598616a233170c6ba4899804a22642d350b189e613d485850e5842e0622867c021109542763038188a05f43944e24f4b823e04841644a85851a0d4454282b70322089c02292d525c61062010c021138137a63908de90d391f8e2ab8f4a89f717c442b8293052a1adc2d187d110d213ec3d886a90fc5408e6a191330f613ed61f08b189d5b06940be817b205d13ee1e384fb10ae0a5414987b09b0f0a9c19f4d2184ae1c82661c261067528ee14687e88d9b081c19c42978dc634820cec8a5106a361c42b419b97ca4272010c9bd136e190c0cd8021052e26e2010c0210336319433d81cf0c8615944bd873d13721d840ce432d9372078e3b08cc2833b1b3451d419b937a078c0cd832d03393a6e528857b0afa3a6a196c32d0c863ab2196c6431f6a1cf44728aa91cb6012c3c287890d7a0dec1968f6508c2123c38b8774865b1cd434d832d0ef91dfe525877e9f6b29442bd857d0e7a23945548b511d370da410792510e6a0cfa0cec1e3033600843218e5b033a3a6a75dc2b316b13a6e39e88e515521e1435e8e9b1d5b1cf44728aa916a13a6e7bc8a6d1803344c007419d8e7a2394554819d16a3349c4b341e3937a066c0f180208dfb0d141798398884b29442d8842483c7170c0f1804b09ce16b45c4858b0efa3de43ba8ea508c21c4437e92ad06d2473a0f1c6430cf6)))) (q (q (ReplayFast.packedGroup 6 0x42f2618c11b06ed309e243859288331d7c20c4c138532417a5c4cb891d4a053c8e74b3d85522072542cf6711f928ee130869d0af61dd22c1c7a30b0505ae0b589bc942f158428e4927834622ea491c7691475236e17b88da91970e3486448758d7a29a240ec57d124d10e675288bb05960684835416b804205ac21c85dd0bbe00ec401c3931e0113ee4aa8891127910e6010843909f5138e27684e289f73ffc27d45198d7a1e5a27dc797190e3b62271c5d9167a3ffc76c86ed0076064e2ec8153029e064c2c9443980421e8c0b5c16b231910a64b8895b03730d14179828d1585064e6c28a3c82e3139c2c691cf0a3d05ae0c9816b174a13ec0108171032605ac2148a170bbe17740dc86df0096138c33d803b1022069c1b982c109ce003c40185190871200e1b986df24d21e62271c685098e1c8413f803a885300842c1816b8326012c0b880210dbe1e8c38b887506e610a4342816b0bba177c3c98811142e0b0440d803b001e138c01680831d49138e38c8a85041234f20b5c8750e2e064c273804b00421b7c0b58f790b1a206c491416b8c8621d4214817100421a140e787a30e2e064c36f859520d6367c60988030e7a23b445988e711f2239427c86890e121e042b2803b092233844fc83e10772003c2f7840d007a148c4db861f0c46094436d88cb118a20740da800502e605ac27187e9137e1d7c6bd4c1380422a261c98c12885300843d1817110ea0dcc0c9804b0cf610a42ee85df1022069c50b82c100763dac273800f150a00b428cc0ef01061464095855702c92a1610490be942f177c2ee92dc8853064c7b5887509ce012c01086df08523de42c68923a55a473c752442980423b640c9906b00421e8c0b8887506e619ec36f8d9f034e42fc104871723be003c64284e70096338423384290b26015428e48758042064c36f888f0bbe1e4c408892310ea0b040074923a0d615f41078e30911f0e3460944fb8326139c0108c2720d63adc43a82c10bbe2a020dcc029005610e20c9c0210dbe13ec0dc81930cf6160c2ee85df007609fc3908de9098e082479945838dbe1e5a27dc1b9032619ec0b880210c8615943d1873d11ce23b447288ef11f222cc5a2897b0b063b642e185d9133a230c44786b909f62632461c9c91646265a447d16326061c9c5c942c18c0a11a416045838042160c1ca88108b0700843c981b90f46160c1c98cf28f3b29fc4cb45838dbe10c462d91df001e410c82084f508c2160c34d802d0e6a049c49141b980421b7c0dc87a3111e1e7474d8850911f1e8c44741b982e2008436f81b91a7d223e1c78a1683731b7c0dc888f150a405c07888c31c612a1636f8ced166a230e10a8a651db1223e1c783910f262044905888f2032003a447cced001e13d415487390eff1ccc07c8c551dc1064e0b880211c5a064c52888508327008436f8c310c8600840b886850efe223c716804b1f2600b487786df0e121c640c9800f1022177c401c3951db1064e0818781007a13d40778a110b2216342ef85d90f2600ec0c986971511064e695914d11ce267411f88ed116620d445286890aca1a6c13585ef035a259c98f86210c46127436d83ed1186200c41387b505262a144cb89431cce064a542c967108220d43af885720ea1ae4542894a9af72b2c4a3488f82e21dfc71680210dbe316c4478f81023a049c6bd879898b7181c34d8699030a316a7c0c02102e21dfc71690ef0dbe223c08e81271af63b7c76c85df0af600ec628869d04be1cd48924d7ba1de003c27a86df20821a6c39a892380ca054c1c99258911f05c4716877f21de008436f8d7b005a1cd423090430d3a36dc892477f82e238b4342804b0042248c3d1888f14a21dfa491c1711c5a008436f8923202e03c460380211f02177c2ee86df0f26451c718c69b0e6a0d02491c0210dbe33b460380210dbe38c4014846116aa35ec34e87330e6a248c7ef4e3180423e043c9857b1c621cd46284f8180420e3476c4e2d80421b7c6138e2d0f463ffc3cb87990bbe3e042bd88509f03484401d4e2d8042309c36f8d9f034e0dcc7168fff0f2e1e642ef9269007538b60108431184e0dcc36f8d9f034e42fc1048a6519e73de476c800f242633a2613c02103731b7c107869b0d3a0e346238ed882e306e40258c2702e2210e013884282e3012c273802119e600ac23085ab202e05c2679c02d03461b7c6cf84bd046a2884679800e984f06e43428f6b1c5a309c0164e2d804206e4342804b1ed61b7c6cf8e2d1f863e043cb8fff1f753f0e273851f2366380c9534f818e2e008436f8d9f00963e0476f929c9f77177c96d4f818d0a139c01087931daa477c00780850a3a0a7c8868393085249ba716c38d20e530c63cc8b519ffe12e259ec5d90f2d10e6799802c86cb13cc21c41b98372008432183651862009c8778b510cf61cf44728b451c5a2cf4004829d033e0c0c6444b3d801e020459e4e2d804e43bc0438b3d053a3f0a59ecb3d001e28dc14f858d00ca170c2ec8099133a36742968e2d131d2d4601086df21021a6c4fc83651862009c877804b1f762d4440885df1f012d4600d8685004e41045a84fbb9862009c01086df21021a6c7dd9044a1030d94618802721de06e402580210dbe1ccc3038a11210219ec00780ef0b1a16442ef8697007609fc6f4879321bd420601086852102) (q (ReplayFast.packedGroup 6 0x4bb477b8d271f0e1ae436b85d11bcd05d63bd802119121d544df898d136e270472e899d09a217c43bd855b12f619249368c9f1ef205d42c6811b06ee17a4007829f00fa249c1654175936e26fc72e898d133a13442ad897b0c92259c27a817483cf2cec16482cb236a079a618c0210eaa154c2768c30991331e4618c2990b1a1ce459d912f05924c640d18c3098f30a6427a84f31e4a22d46444b3b80aa0464048477b8862416c2ca8565136e26fc4c689671382397471086bb0be20d2c1be9307093e23f447b86d710f620fc2858d71060e0872285c3210fd604ec26885d288ef154c7df421d85161cbc3bd82c8832717c41e58e248043008423b819309ce2e942d6874720a5064e2858193004211dc3d08775004211dc3d0879b072a19e462f82690b6229448ee8fe323f612b46e785930e661cdc10e8a36915b267443f891e8327142c23b802118be1e8472a86830f360e546a08a6f00362cec7f184ad094e2e9c2d891fb1b9e164c279927503261d3422041938a1611dc01087a11caa317c59d89bb115a11dc010850b18be1af43d08c791caa1a0c6a08b3b0f3626ec7f184ad174e16c48fd8c650326190c4db8cb91b9e164c79281ad099e165431088af156a45dc80e51fb97ee2f628bbc28d0a0a215c03a9176a3bb09a4519503f96f613cc2314e5588ee008428587a10f3629c425c4bd9801613d45ec859298f311dc010850b14bf1e8481f8ba6903702bc7a0450b804231e433e8e55103611dc8ee8db5208a1d1c3ba8595138226dc361898d12ce25ec4a8891f00ea307452f850aa3bb008463c867d1caa26dc23b876d0c8615944e091af8d8626348d3c97b2036267272ac02118f219e44dd4e259c4a140a69ac5f11a6931e640d92ae92bb25744c389451b6631e240dc9b7235e288c8d791a7004211dc33e91b91fbe3de41ed8477004219f432189c112ce17c48dc8fdf053246443618c1d121222c431081ad150e39540a983970072132c40d8ee8a34f469c51191af804211dc8c889baa34f008423b8e1b9c3646463d391b8a30f1e5c59dc6f51e651f963f28b3aa3073de4276858b0e723e5430390f3001d451e01b92cca26f2fd490882eaa19f0d94231840ea17f0a6439c8463077a12e47188aec96c746cc0428b6320d542f68f888baa16308dc11c82cca03713441e58f9d115e1ad4359901a9ceb2bb404c8e749c37415c39982991c362a1c72a81531fd20e5a23bc477137d2c0e58b8099160511de23b8a009757062c5d54477936e00848c68b4d138226fc8c68021169a11dc27386791f6f3edc4b350818a964112839c4e720ad3ede82b8900993f0f2c590828b0fd2228c43b8a7f1f6e141a590c3cb05920b1c033818b164122d60bc800e88ef00848c68b4d0cee22d43a487470e22411433c89671202415c39984f509e627e434d800f23d211dc54380a71e4922d6010918d169a19e44b38901004219dc8398967231a2d348d786790c8625ec58390570aba133c27a84f302eb1a244ce898d001e0fac0ba8b19035a2a1c053881082eb0fac6e2837d069617c445788b511f2215c41686b71f0e327c5c986d702e941ce010918d169a19e4957905f89da415a822c4ed208a150282bc3070bd20a6498c87391e8218148f850538096145a80dcab520362f5a73ace750a5606b444282e30516215a80dd01b0a0d411629f8f951c61270e94289c28f8f1f1c5e44fbb8f2e3eec3cd501b822a22627ddcf671fc538c62c590530b2508760dd92cf043a1dda6bdcf79258a1632124c0770491008601089bc843309dc10c4bd9895a11b2489c5ad02e100860b5802123ad1c961c9879e8d1f0e543cf4463806e002c23180fb0b251a3617f891284331bf44a8402182d6008434041e78476046c01640218042086437b86f51af6079c34691b90f2213b41818e3121611a360108d7b0432079c34684f509e61cdc39986f70dea1dd43be8791192600ec00792c324451a3627a84f314a215fc89b800e83cf08640f38f790b161a4491944258d1e1a520f3cd7b084a008410c86f503ce19fe25c879a83cf08643928d7b00421e4402585b30b5a05ac33f864303ce1ce414582a3054a3eec5ec90450e7a239c420828b068a447c2348a210d1a164a7ddc947001e0bcc0678fba8e4b08643928bd99af6190c39e88ed116600843c885b30d7a079c39c804b0c86447c1b283e10c3e26da0f3c7350d222f640f34bb7816200ea10cc0211af62edc3cf901b0e660e4c1ca8218a08b17c44a942198efa1a6c74d8213046a086280dc7330afe1a625dbc0211af62edc8dc8fdf208a1e7a7ddc96912c2258c2f89074976f00846bd8bb711e21f244738fbb0f2e1e7c80d9045942212e280dc37b108220d4528877312ce254480bc28d17320d1437e818b063e09b480d4fbb804235ec3cb8fbb1fbe46442c54fdf94a23f0e3b984bc9f77259c3cf837b0972239c420872908ce164c34e80d903fe0c741a289509f2712c425683bf001d3e0601b80350e011afe4b4896d12be258c35f896a9ecf12c482b419383261e6a799c79b1d6f09a46424e9b8dea339a6bdc02102d635ec3cd879704d23214733c6f52295064e13484ed032629bc82b803a9c6300ec053829903cd38b634d823506ed35ee0b587ae9a7f11849564d3da42a05c2679c7a31749321e1c98ed898b70e440078c5589ea) (ReplayFast.packedGroup 6 0x2964599c7a71ef929664a889bf133a3e644e08b33131a1d6401c80370e761dec1508a590b2a406493684670dc23e0c523800e96673e6439d877b166617b467d815102aa055c7f551cb8552337c7348fed00c93fae15082e51fd60baa8e0c2e505d60c2c0e64b3392a226fc4ce898d1f32270439d877b0eb20a8435489b91f0629642ca8a6d001e085c87f8b33068138763c286bd1a2529662688b8f11fa21ec5cb891f061a387452c897a9f0718147c151b9861a38762ad8e1c9f331cec3bd8f7597721e947ff90610f4a2ee473ad17d0f3537be3af876513bd37a638786b3097533c686f829905ca37bc85e8a3719e11dee3bd89bc944f21ec282477b936e17c44db896702ea170c3bd898d1bd2289c67d8c911eea25344d489a31f3e0df473a4f75944e05d467d8c910b862544576809913823e646934e75835a3eaa513ca270f4246e44a84a2782ea177c2ee8de90b8639d44d3895b0076275c2688307072637bc86f8f9f15da28dc4a181ad0132194429488891166289c82b89d09ceb37a45004be1956a23e442b8be1043937a60ba91c11cea46446f44e7599f632444a88aed02aa00ec25284b3137e2bb47cf8299060e1d7c4ce84d11eea25ec1f586491ce93dd633b87550ab63dd40bc81cd03b21c7a8e0c1750bbe177401d84b91159444e86f90569ac30c24889477b8ef626f251dca3b1e011d5e33c87568ef71dec2f889b698e735844e0477b8ef626da4bfc393115b1e9437687988ef7259c456898d12fe27044dd86c30ef525fe8e088ad131a472c2e185dd0bbe484c4bf89a3134e1e8401d8fe50fcd25fe268828d061a26fc3d08d411a76190c341897f07d630e435e8c730f3125fe268803b07263f940df897f05d21da404c8857110a3672909d1c1239626344df87a10eee0d0c4ce87a1051a247c1788d3310fd3d1633e8f44915b22b44b3520b9a66295a456d1c1239622b415589bf1bd32404562c7a71e8d22b68e091cb131a22b48ef85c323960a344c685dd0bbe1e946f487a50eea16c452884c7178208e456287209bd3269c01d898509a21bb41f5879917c6096c1308de9239922b64df87a5241615744568752a4171e9433b8751115b0bb41a2828d0eea165445652038f4a3d1a8fdc2390e4147d67a38900a3bf19dc2ad8c5ca39728044b385c3051a1d7c8e5898d133a13443f5890923bb349c4e051cba4da17742ef87a51fca00ea8e1c0770a0947060ba89bc9e6b134c79a501589ce40528c9d28923254216004908498f313b463c481b8012206a8d4c5ad2351440e1c99102a247055c8914f9d8c923e726f2c30f1bc9430e26990c2a21b0a94886503d854a40f280dc6ef0bfe3c0c58987970bc63fa401d4da78c96369a21ec6b50879364624f8d908a4b196c80d44d58eb21492028c4d500a1405691b85169a1b03e480a47959a1a1e52842d08502013d5e2e78f569b8b0fbc6e248458eca211240dc2a5103510962d6842486670a6c19951af806a47d28d4d2990d29440e37d9102a24700d48914faf8c8e3eba504ca3714113b463258ed0a0cf00ac83351a38a2a4c5a8bbc157242537962728de4a1871d7486143c98cb60f2282ac5d920a936c60e58db090c316bc430512d860a472a854c6f71801033e27980cea0fb477c7bc4b378ebe2cda829c15724c53fe614e90a89fbf13ac83e4bc78c062f1a7ddc4e520513cee291912c9e4f072c6d546958b5a1a5278cc7332351395625791c080db00e403645398a723c9a1d7c3af1e3106ce3db87d1140606cc3d84e1b97a606ec1c990e283671b1c0d9862099131b1c121862095af1b145014a3d94e212e4772437580824b520bac02102ea3eec8298a3d15ae0dd48dc84ed0532415c7ef918286eb13b42a785410eaa38c479d8ff506ea112256bc967136e3eec0108a3d191241142a9917713761b0c4c689511ae2247c1a28c1d15ae2e32644c4ed0a9e15043aa8e311fea0dd46444a3d9f7605d48bb8a3d0aca1db44dd89b71ff246ba51ec021234639548d1817520a646e451e8307053231e470d8fdf0b1a162c59d84611cde0b228d1d1771f7626dc4dd89670d8617c44c689510ef71d943bd5177947a2702829cfbb23ad21161be8c1d108a37ca81fc02b1dd140763be811b06e13f8e2a78541238614fa3bdc28d183a1dec4ce4fbb947a05d43d391911e8e4aba5a8c72319ca131a51ec1750f42461c0ba87a10f36317c1ca8a6f00421d4485c8d3b0e9e2d4451e8fe30aba129c2218ba70b6640fa5a8c1750f422d443cd4a3d8f2e3eec3cd8fe70dee28f265cccb913193cce3cb879b1ffe1bb451e4cb992ce32e448f4757862a1d5a493c37d124d3c9695f8f130d3d39562ad83130ea932e66b8834b12a232e44e04e21825605240b24de7860e1d42493c34b051a249a6cdc99f12a624ec490897d09a2198e17a866299730df4493417582ea26fa64ec6b113fd32262a790b9089105d650081750f4a3ffc79989e698632d349364a3d89da153c01d814f02a628f42c9417582ea30c4183830b234530c60ba87ab00421d423bdcd9b121105d60ba89bf131a259c4e0837d06960c1c4a88d711202249c18a891e82eb1dec4df898d12ce27041a5837d02ea30c44a88d71124e36d448f492785e201d464e8df682eb26dc4e085f1137e39744b3898d133a13440ba89511ae22e843f5890711fa))) (q (ReplayFast.packedGroup 6 0x49c2552cdc31251290e4e98c4094830aa45934a31805a09f438e4915850608c411c83388f3b1dfc521858c8eff29b41088207154a003a271cedd073505d60ba80f718aa07cc0074175806a00dc9094015802a02542ec81750f4a138c799874e82eb005404a85d902ea48dc3bf8015012a17640ba92370f3a237601d90a922951e7601b8a39072248647c0477f9f32452a19bc469257d0b16054830d066e35a205dc27f037e07ea04ac0950176464400a82c502ea176c2eb85c3060e1dfc46e91d518ca24547e3818b1f6e14d43aa86430cee1e749498d028f3b2424453926d0f3a25ea48ac5532259237600a8095058a05d42eb85db20be1dfe33c8ab30a6a2afa05dc2c5012a005451880bb234a19e43bf40bb94620b140ba85c3012a00543d38ac516022d5c46e8b7723aa4a4c480890912c2251c48a895f125e0bec05d4a31802a0b140ba809514620b149574a318bb6175c33c830b14621d523bfc477197226fa196caa9065a26da1e2ccc3067d0b1600a82c50a9e025433b8755166613b41508f9b060e42e41e28e5903360fec1fb800f21fe061c19c8bfd19da14f42c58ff308da120c6d043c5854200542768d891f062f947f142c5878a0054162877e84bb1c8c38d825d05050b16276829b14820c1c7e393190f662cec162477f8efe0254599918c8eff0254599801505423e0c2768d890efe2f962eb85db00762f94007477f802a0a847c18f9b09da36248c18ced0efe003a6c4c2a71b110f1600a8095078a2b148c65099888e111424484c8a11b0c4c5a7500592ce263448f8951068a2e327fcc67d08ed3ede7db8a86957f2afc7dbcb0b15d9025604a91d6943f0c2c65a4095943e00542768fb7002a287c0ba85db0bae0c2c04a8a318a6a28c417382e90e6a0a8c152839704c209a48c5800e812b0c2c00a8a1f02ea170c3aa89c1137626dc72d864309da1b0c2f88785121222c404a861f07c20d942a192a905ba464a7f8c21b06793dd609380969def164c802858c943f287c8eb4ec58b1612d42d884cc97fb2ff4732c18305d5396622283b31fc136d615083891fe1316e9078bbc891f1df42478a4a97cb03e42768a41015e0e24032833b024a025a5b4c23b03552c8612e81fa95d302a45b44a1f802a287c4254a41854236d41868d690bae43fa50fcf9b1efa1cd450f80f914822ba419f91730efd297e302800e94b3153c33e874e94831dcc52584611ebd0f161508f9b06163e0c303800f0dfe03e4057838b15d20cde58582e683b317c43248b20802b1cec3bd801503b23dd452f83c483b30cdc0ec89a121220cdc0ec89a1002a464484641d9866e005439d877b1482426439d81d90ef529065208a590c0a2a32520d1910c0e396219bc015066e4644520918c96ab1e94636433794821cec3bd8015066e0f168a583671d890cde520914b066e1cec3bd801505360d9c59480090b6629440d0930e866f290419b914a858b0b1419f433794822d5439d877b002a0a6c62d8be506ce0cdc078930f0f663d0c1bd915b16521654399931900ce26ec5e48877078a2aa43608da9989226e25aac73b0ef62d5400a4c5b8e761dec00a8c5b1b510cde14d8333067e00ac01387b3066d36a614d830718823d0427990bc98b71cec3bd8b5586ce0a6c62d916894831cec3bd80151cca07660ec829b0c0e085c520869b0dc200ec07b833f16aa3a0a0ecc0151b521ccc82b8da9002a399430287330e761dec00781d90712444a0eccead20fe0c44302829b0076119c0ec9169225e47c434e832915d90766756803b01f21ccc2338593094a41fc33c83110c0a0a6c77b82c923e21c7c0ec8a869def3ab401d80f908ce164c252907f0cf2496438f832903b23e7a756c38b01562bb25a3c4d1168d028e03e80a300c9399673280150e761dec52fca5f244139b690a803a9ccb1cec3bd80151cca18143038a8d10952f363d981a504763b82546c367179a2a340074e658e761dec00a829b1b5239b439d877b002a36a40cf81a11d59396610b800905360d9c7a18ff9067e03c4987924f1d5936a639d877b002a296614d8a5898b7068c5e6ca511651296657b8f83001d28562ef8c5a91a328dc620485f9cd2086a42dc2a105c51fee1f690ba8f9b177c1c8879a8a4b13d4620401592a2267400a89b681770f2c0cb88a710f639945e68da8802b217c4c684d114b248e4911876d0e761dec2b286450ade27043618525017624e413b86b30d6a005446889090e1e3c2c8d68ef709760dfc50a4015832e0bbc2f888a7104220dc3f58e591536075c14883c70f621f4400a885a81771db432285650d86469c292856f0cfa02ec4848785235a170c1bd82a11e8a0c2c3aa82e50ab647ac5e8833b0ee6163205dc67d039e15bc2f884d10ff622c43f58e5911162c5c14883ed035a1ec43e6830b2482005c3aa80990ab6247c03a82f1017549061508bce90bf29644dd48598d861ad4359827705de19142f888a7104222c430b8195111640c46fa83a3079e216442f87dd0f6200941c0829106b22c1291cd2230e761dec91bc7a11ef9489e5f28af6a447296442552219f3242a490ec03b07224862854d0a9055203e475c521981ee07cc90ac0350bbe484c62d4fbf8ab619f47df521388d20f72854c6f7042a42a4302918b88d21a827ccc5dd1dbe119c37a8a47146e462a52cc73b0ef6) (q (ReplayFast.packedGroup 6 0x3dc1c885df006a00dc50a885f09e60a6c2c68bc308623fc246ec25911ba1e945dc88fa96f7003401d84090df63452503c7a12295225618988948b13180c153803b14e61bec2c448dd84b2281c2ee801511ba1e845afc03b071e428a46ec259140e177446e4a798df6003c1fc8904940f096400a8a0914f2281c01d4b339e96058a53cc01514f2394453c801504b2282401d8259002a1be451b800f07be317c7f94a79802a0964504800909ea03e4536803b0b261be4233845918be2d7a504c38f206d281e37c8c5f1411149624584c8867b1be4201863884b3005412c85250c02180c2ff833d01ee055c4ab433d867a2ccc00a866b0a4a180c3008259140e175c728803b07124482503c5ed19f6003c25784a50966406431f843103862576141871e8fcf072c31f40c58e660ffc2a78e590a861d54062801a867b00542928259067a18ac72887e70bae427c81e47e7802a149419e8e5104b233ec80c85250e6a00542ff86711ca203e4301825919f6217c1bd85950ce618ac82885ef22963df43a487e6867b005429286030c021cd43998259067a12bc007803b0bda03e429e8533078a01943aa82c3024a0b1404b433d802a14942ff86030c021cd439985ef04b20cf401c85d7094a12cc007863f01f2406442f859516f6070c16a8bcd0ea21eac3b9895c867b281c585833d0c7d281e503803b0c7e003c12f8a40940f47241318a41001d255e01a800f0552217a468cb8300751c0e3ac8c030f09149612c80150a4a19ac2c287031706429c01d4703802a0964292866b0b0a2ccc51b8c230e061b74816914501e22344600837891a30f6c53c803a8e07005412c8525224619ac2c283db0e06003c01d8a0714811c0e33585850016309a2c2c4af096618e2292c259002a255c29288d1001a0a9c8b58cbb0b0a30f401a815703e61c0c2c48e851b4130f601d821106820f6c134867108123452613c5ed22122ff2600c15502ae472a42fc85f068129e637982150d4229047014a0784be098c31d495784b200546fe8c41039228da2c0c95713264654492893f0cc626021bccc57001d096600a83791666096439986030bfe394407c8a6d0962164c218803908b229e2258c0f9140e29b212cc01506f219ac2c08259039212c25e1cced18ce29de0148cea8b0300541bc866b146e09643738be50c72164c20191e084b30de412c80150cd60e2c1ed4379802a0de401c85810e66180430185ff001e03e45368593090e29dc5afc43114f3170410d81291dc129de1bc85810e6600543018601001e03e42c984a9095a3fd45368b7b090e16542ff87350bde09641bd8a5114963b841198f7d21e6257433986710c561d2482887e785ce02944e08a7722b61f9c6df80751487455c49247e78fce290c4dc850307961a8c4c0495d86f618fc17082d503860194163905922b6019c5bc895d14ef456c53b87e7a32a13443f34a7796f2456c282887d14d625ec5218dbf14fe0f2c0cb8d7f2311290e43b8aa91b5116061bc88d10b020054504d14b08ce1bc4523458184b2234400a82a70e720de45128a09065616043be4a099412163a512c4ad09522f1a504c2a70b622944525820b84160cfa503cc27178510ae21581f687b72ff45858a6f0c750de687f8258867b09a43814259802a0f6c3358b3318aa0cf42768e5116be341412c433d87b62ccc62a80150cd6394419e803700721b9c2588b730c72100c00782a7037a19ac48a8c98867b2ccc00a866b04b20a9c5c1858900761b7407b8e6906760d040bf833d005204a4633433d9f3e0de212ccb3318aa00543358a77001e13cc4e9833d076a0f742c986e901e218ec2e0825909161c7a4e9c58b0b1a03dc5fe84cb876a003a19ecb3308620054335863d0c72003c3748a2b09e6086c07b8c2319da0cf21efc403140d0f6e00a83db09da132c1ef8c551fe639445048ce313a5282600a83db09da0f7c62a8e511fe6132c53b89d39fb210c40079109077e121c2e08f1f2362086a1efc01507b6132c27685b11496274c203853f0a8e153c61e8e5107bd274e2d88f9b0bfe29e2265c4ed14da394462043db802a0f6c39a86010c06003c07c8c5514da39a452843db899600e401b801507b619c41fe8b73094e274c5218c55141200345128b7b20b1282651b8ff31411290e52189d3899600541ed83fd14da340c65c43db899600541ed8ce322960f7e00a8039006e16c452883df13a61ce415382a9147e3e4c20185791d890f6e2658d0307b600542658c012295340e01c803709e615e42c543db89960f6c68190d50952123a681c4cb14da005465cca3f001e07245e38ca705c612b48f24c0194da1bc47bc8c008997132c8a5801514ef05d4782803a8997005426585ff14ee16c453ccbc31ca129de00a8a6d1ca1132e52184ca8f3b36e44e044cb9a0600545368a79099619c465c873709e6003c2c487030efe3c6419c83691e8606aa2c4c63b038e05fc8a7803a8997005453c8a6d099629dc39b84f308120f6c0078da10e061e742c4848e9b4319048a8817f229d340e661801499731ce42c5858d197228fa53cca770e6e3d94230877d14f2163a53bc73914ee1df2661c30b19dd32e61da80f717fb18f4515863897cb12b42548638896318ec258863c9487290c5284b7780762c9e1858db4960312a421f4abf854e3d8419c83410472) (ReplayFast.packedGroup 6 0x499c02e83dd14120304273858d14da03dc313c627173a1be401d4627a4be1ce431391530f3d0f7e1ee8a0900ba139c30083df00761f3407b833d0b190f76060804b0bbe177401d805d0bbe17745bd84e7071e428c19e83dd001e03e461e8b5f9ed2145a1eec05d071e428c19e80c10d0e342430092b3076a123c3d7433d8b5a1eba060c4e701822d7c504927d1ba20cf41ee4b5f818217742ef8bf90b1247dc5fe860118aa478a060c0c10b79048e2c58a6d024528a6140871e867b180419e45bd941229a41c682a10df2467a091cbe50c0616f2060c05d09ce17742ef81230dca28a401d879316be3a9428b85610542072c0604c7f8cbe19844984b5fa0d616ac13e8a33898e1c7a091ca3302461a52519c05d0bba177c3d78b5e824701742b0914b0b5a17742ef858909ce147c03f8d09001e18045e6848e80bb0174091867109ce227451985ff0dde3a1c52e4221912224d202ec12309ce08842ec8a7b216e101c2028c7f193a1bbc52e913100ba003c65291e8993b38c42368ef700523fea63fc1230bb242dc202840709ce341463f84b1001d31fe09184e714ba362485482a919d6003c5329212980717742ef8c0298ab16ac7ac804b17f92f66372914a9623070431f4a2998fe00ea1b1c29b14520d8c119833e94bf1e7c0a78ef70b2629561da890493ff1804204467f8f4a352a315c6e513cd088609184e718fa08842ff86ef14ba2bdc0078469181d0886315812309ce08846e8867f13fe17742ef91f714aa16ac991803b0e962c8252acf5922de29924ffcdd119da49f430088fb09721ce43cd82d10e9218f233fcdd109ce048c63e8c410c023d642d591e284430c1c185830d024627fc110874b16222c84830867f02450886273812318fa069c34a85170a3a44542d58ded054a014c11085dd0bbe00ec503c3932301088600584e71dee2f6401c89e704420a1c90049ff860e0c34091838d054227fc3a58b110f9a32724ffc4e70d2a145c88a881d18a918ae273812313fe31f43158dd114aa143c89d858b1aa2474c5e88d1523ee1d445fe87931aa518ae273812313fe281c00e862b14be17742ef8d150ea21e4c3c7803b039637549904d158bbe17743a38c9d80762c861c990a294bf139c0918c7d21562c843a887a10f4a2d8c1438a5f1086231c85f800e94bf0dcc5fa8cd48c57048c27387550a3a297c31585dd0bbe322c7db911498fb0a8c8b54bf58442479a1d4c3a920012d8e0e190e29643048c3a3867f962219fa52fc12309ce1d54479851d0c56445414c90bf22d6003a315c2a515ee014c31582e6940f0e3462082a10c060b948698bd110bd27fe09185591a92385c50343a98af2289400741efa1561be4317910b0075048e27381ef0f421e9409185d907523f8c6e5914a8753048c2ec90b70a96139c840838d18820ee463e412383de1e943d084e71642155485a8a331a2a415c09182ed061a1d2485c83a9088a284476f859506f627fc358894312e2388c4ad44459cd642621d4c123217207bc3a4830d164242d42738a3320ae372c0d38555222a0ea4222800b1a0d048e0f78b2109ce42d451990571b9615543aa8b630bbe1e4c3c7812314be012c28e9115054a014c1724a5f94be0f4c21b800f00fe035a52fc4e70a2e147446a807f14bd2d8e0108a6918823f340c18ed296432c840f787a1137d2c862738a331b9607bc3d08d1516420c2c3a58307034e0dcc5b185dd0bbe1e3c450932320d616ac46a87350c0a3d64007851d0076014c89b4b6383de1e8418384e71b960c2c0d387a50e9635fc68a83a924fa3de42ca8c9c87530ea427381ef0f4234541b987a50a3a44546f68af70b261a4434b879f047a0e4c1434b21946635fc2738dcb03de1e8468a87a51b421d5459085dd0f261e3c681840f20ae2d8c6e8850f13f616440078bd1054a3d025b1c373034e0d9400782a51e820b8c0298ea517ea41aa590c1ef0f4a139c3d08a331a2a35fc6d087551b9636a4590905719aa00ac01384cd219e1034670800f054a2bdc7a08e3101561a44392803a964307bc3d284e70f4234546bf8da10eaa36a46e58b2105322d8c9064da989ce49f42878f78964307bc3d284e70f4234546bf8da1003a386c66a802b004e1334867840d19c212e4590911f1c22003a6d0c6831a0600826bfc4e703de1e8468a87a50ab20c343aa8683004217742ef87930f1e228401d9323037e09ec8354d15871a42a46c48edf1cd933562738cd49a0717742ef8793007606fc9454ced875a49f2675c4e70bba1bd42338ce70b2618148f0412382c6047c091851a8753139c813906b07512c863cf802116423b7c2568cb98b262fdc8004b21807628ac590427b841209ec1354c5780fe147252ac04b0ea928ce0f787a10f4a452a0f7cc571fca28cc0f7879a94673f941ca8a5514661e5a52ac39514a932666e8869c98e30d948d9800e98af31c47ff8c56990315647464c7198e23214830879a98e3315c8578c810dda22b412d8c710e3a139c390804b098e147c24192a698e316ac6384c67a63e25a262bcba5229530f627392e51d492c462ee8b10984f1bcc7984c0388122ff2600c1c30616398c6544bcd97ca0ed45fe4bc3a1ba22ea50ac6f30d4123ee2c9858b023a118a46ec01504b2237401b85df072203dc3e691310f4223ec153833b06822f0c0bf8f9e91f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec7f280f88b1316b42c487748c4f0c14172458981f21e3c3c985d90b86030402e85890c4e1584450462781f203042e185d90f261e3c2c4846108d23744753807f01124aaa2c4c97b136e2674329873d11ca2d1447688b307d6328c5c980990e56188c0d68c0f05d50de68548a648513193432989808337161c83540f981f201744de40f98512030407c8379208a066c288858920d616b44df862711fa1f0c3a082ed05322d0a2c3c38d0b0d16f61c6879a8513162406080f906f200840cd85ad20d60a242de862711fa1f0c39e874105da304c00e907b0c530a040d181fc8c4f16543ca45bd833616b44df42898b2a46fc144874118260bfc6854589833616b41bc80c10b2a47344df930311fa1f0c39e874123e6194c9044379833641ac1bc838d01f2161e1508a691cd21bb4375911c86f301740cd85ad0f5e0e3407c879a833703e406084e70b1616347ca819b06f2151c0a68ecd14d237440b8437989ce03e42c58dd106f112c63b78398840f081c4ad437986f203e45c484b08af3081c6d18b6c896301740cd8cf309ce2694060837901f216340b88ea50a2e37b40658c6522161e7c0d686bd13862eec3238af086f3066c27380f906f2163407b90c714d1066e1bc80c109ce03e42c58f950b1a01740cd8547029a00ec2568b9d14d23744489419ba296017427380f90b1603042588dd1033512c607c837909ce16342c58a6d01ee15e492f8f5522a60ce4525845900750de61bc84e701f2162c01c8c63006a3bbc0b8437980ba0de43d784e701f2162c01c8c63006a05c41c7879a86f300e427380f90b16318c01a858d1d4e1a540b8811900aa0e3c3bf8f43011e032c01a803914d228ac7e640f981f233cc8c6428991ce23b447c88b30c9d03e693380f90bbe0304144913b23a2452a144c0f90bb2030402e84e7033726944f08d930e7a1afc47688b30372466207cd2672296030482980f90e6a29940cd83b30c12084419c81831eb200ac89d85d90bbe17746b3878f1ec24ad4144419b81f2017482985d909ce3a9428b85610196145c2b091111aa503e6829914b01f244ec0788bf91ebe139c39c8a4924bd03e68a580c10bb21774207805d09ce1ce475386950336158492f808914ca0efc2c3845d14ea00b2060c0c101f20de42ff89f90bb244c47f48c8486f3030407c83790bb20cf489885ff09ce28442c68b89029e012c1ed43798dde17fc2ec8a0919ce28e401d41efa1a2151a07cc0c101f21b9465e8395018207bc07c86e5197a0de42d584e7075200ec26384b120550ea62ec8039080e43cc1d444b18b5612c4300862908da4152258ccbd161616bc2ec84e70c82101477b8c451fad0de607c81ef01821b9465e85d909ce162c6e88b8883df03042ec85bc824703d477b40f9a4ce452c06085d909ce1634091858b1ba205c40a68f39159e10140078e5101f232ec14e87188247030407c85d909ce048c37c84b11ca2499c2c689d301ee1622091c5d9141201742738a39173a00ec2d6812281f3499c06085d909ce162c2c68dd101f207bc31692f31a7907be2ec821e81f3139c2ec858d0b1601745048a6d01ee15e431340c181f217fc06084e703de44c483e927d06f227e42048e61072a2c2a1bcd13117120cf6377879700ba0cf20f7c0f90dde17fc2ee8a6503de0de44ff8c0286f31bbc2ff837908d210243f3ccad1cc10de62ff8a1518a2098478141ef8bba177c5bd80f90bfe1bbc532805d03de1024005837883df459c5fe40f983de03e42738b3d0b5a1f9c676927d17b224123f3cb3d0b5a2f6459e85ad0b2a01740f780f90182139c3cf8a5f142e2b043f38393075200ea560d17907ba34ac5604a1789ce03e40f78a5f17ea285a52fc03714bd2fd63cf8393038600ec254863e942f03e43cf80c100ba139c71885931b9e053c8e78061218a0c2450b4b3d80ba07bc07c80c109ce162c6e889a50e322e245ec879e964319644eb471989ce162c6e8858d00ba30ec7538913203a019c01b802b08da18041da8739051627b45bc90250efa0d0c6c98d2b145d07be07c80c100ba139c0f786e519e63b6433787970e32012c5c4906b190e0e5401d83a90fce00241b98bf48fcf304c0428a1683df499c0f7421f97121e7a0f7d14b00ba139c07c858b1ba2030434a8ea71712158406581ef0f3d03e607c85df0bba1b9410f803b13fe10243f349ff8c02402a10fc0f919e601740608643043e165494147cd91ce23e43ca89be87bb20d447c87952389087e532804b0bba177c5bd821f001e017406083dd2029087e07c85dd0bbe2dec0608b210c021b942ef84e70e321e4c6fd800b076a18c42c8826b01f6009c10f40f9a4ce03e21efc6fb038218ec4ff863e81f329942ee83df0c02102407c86fb0fcd0f7e07c85df0bba03042738c0317fa2f341d692a71d4e452a07cd2670bba177c01d85dd0bbe2dec060805d01f218040259015001e0f767b48ea481f303e48a542079be625c207cc6fb018246a46fd84e71caa0eb41da92a71d4d030606085ff0dde42a45328ce722fa44c2060c5bd01820f7427385dd0bbe2dec07c906b0af6081c01d838f167a003a103c6e50c02414c532820704fa09ac0258631077d03e62ef85dd16f603041ee83df0076214402e84e7001e0aa407c8f5f00960f1423689a514ed0f7e273860118810f76060804b07be) (ReplayFast.packedGroup 6 0x239c42088a50c2e25440cb828d1222005c49f40bd814a033c02e8061030217742ef803b0dee10cc4f085d90b5a3f7c57b85ef1fca0e4c15290a9047e00f41eb83c10d12104c27c81cf084a340c0df809905da09ec016877d02060d0c4db89670e7a23b445988ef0ffa239c4208835114a185c1168951032202f47d081b5102e1edc3da86b30ff6268a05ec22d051a0adc3b489bb002f08b435986c50fa21f5441287dd0f9e089c00b80bd1bb604bc18e4769924a01ec3598d448867029427385ff14ba015c0c6841f883e10cc31c41e5a582409a0c0c0a500c2033c1e984e71465033e03080a500ba139c0c0876920d616ac2d6833d12262794067800b010a14742a481e5101e24f437a86be927b13242088478901f021496841e589ce42a44078d0c819f244c03080a509ce07940678fb083cb029448989e500c206043b4833d0b5641ac02e84e713a6008449e84c9144210fc28881e494433dc460b41e586ca110c23c800f0346181c14e820d059607940c449d38b5a01844e3d0a913a5244e510806103021da427389c712261a4637a803b01ea164c3488af6944301740c087690b5a2e7250bc55718ad271e3b484e700c2060450b805d067a16b42ca8a210d7a271c1f083651467372c00749c793c228cc39e89db138e490c2f88a84946723b44598b1b205d28863b4806120d6466c9474a1780c206043b489130b5a274e407921c927b00dc2339000922701842d688df80ba1e5637b8b9c8ed3060403084e71ef21da48d98fb08ed3060415fc453014906060c0857b20d6018496c8a648303299403086f70bb2060415f84e71d4a4a9c4fc8ff508d2029428b855700ba177c2ee847925a6015c02984258726445a0c0ca65057e018437785ff014a017427385171d4a2974953805708d2003c4e9818111bd0afe2ef85dd0c9e018210cc1250ef90186052806104320f5c8a582a98b5a3ba2030d14b04320aa403084e70b5a1634489879509ce16b475391b31ca20afa10cc05d1b26452c21282a900c2139c2d6858d0b16318c80e8037004e03ec5fb842509ce01842d6858b203e029415491a3031a10cc20f858d01b218fc958837b038634ac3a091d911ce23c442087c9142e1da44e682191279285e812877d051a383a2bcc57912b510969338424938712a41da8ef6884b018405284e70b1a10948a547959f02270a229c4e708a61e52509c38f0d990aa68a582a90b5a2ca2154d26700c2452c0528a6d0552426a4aac38d244906e64aa81b912d5282614d881c81f30e4c3d7879880c3499c2ef85dd0076029403080f923660f5c774914a81f3452c07c85df014a46a450483d3227610cc20f800f170a4742504c4e7014a01845d287930fc603e42ec8c8b1d4a4a9c14c82eb0e7207144ffc3bd001d27e61da8d06857f0afc39c49d38cea070453c86030c7522864e889711246256a447c5f313a112de1fc83be80c303e405284b71fbe223c89d8061114123ee2f78738914317645e8805d07260b948d78316911f002c2ee84e71d4a4a9c236914b19261df225bc0f90bbe12dc89d8f1522bd12de0528ea502e204948af44798d02006c22142a980520f5c0b840f98bbe177407c803a82e3139c28b8f1b1d4903e68a5838f014a2ca43be8a4b06d20dac1eb8a4f01f23a9c00482a9148247c488d40f980160f4c527842514e903064488940814b01744de80a501f2030402e84790dbe05ac25b817109ce00dc2c4906b0b56367c263871f046208e411b8a2117f6003a0b8c4b708f2223c07c86df014a05c483589f90d7f367c273803908ce23ec007869d181e02147898ece896f11e444780c100ba05ac07c86df014a12dc65e907d1142102c35f81531545228636f84e71422119c835905509461dfa35fc0f9014a1b7c65e89d3007512de07c84790dbe029425b879e8b133de42c444b7872a228407c80a508f2160c44780c109ce1afc323873d11ce23b447c886713f2284423388fb0b2a103467084b726063e8c3af894712c60fac5658615082927e623c888f018201740b5803b01f21b7c05289d30f3d05c62738f7924fa05c24e9c4e720fa096c93e8b890b5628ca35fc8a100ba03e40528479111e0304273897d12a625a432f873d11ce23e460485951ef249f435f49c3829e1e7a450c0f9014a11e42c189be911f03e4052888e901f1bd42338a4719d51e562738dcc8e333e744ce45898b1634fc2c64479814a162423c805d0f5e461c07c4479814a03e427385ad08f2372c6bd458981f202940d787190b121e5437a921c8f2b017407c80a5035e2e7438cc5ad1425162602e80a501f242a437b8035173a11e627385ad12263de493e440f8e5e0c82052c05d014a26f21bccdd107b21a742448718814b162406080f900ba17642ee86df02d61e542ef803b081e0de42738811001e0a7c042851b0ac20e4c0528626881f030407c805d0b12177436f816b0f2a0b021bcc40f078203e42c480c119e6176427c8379136e26fc4bd85650ca61cf4476886711ce20d447c899d12ce25448ff880f17320bcc23c834f045a1692207c0f90bba162436f80c100ba05ac3ca85d90bbe103a3cad06b0b5615ec263877f8d3a08c438f440f881e0d9435fc8110d7e003a38cc2570e3d1afe2738b5f1d49193e854803a8b1301742c489bc8c5b1ebc7f245898b1217742ef805d0f5e)) (q (ReplayFast.packedGroup 6 0x5c0328f6b0dbe33cc27c85650f2617a407d83c107a6003c04287f1017a146c2f7842f0232040c0778343219a33c417689bd20f61d0447388f912ce26fc3af87711eda08b477540fb89ce17a485485d9014a147c8d98c71254e29e44fc40a380ae005c53280a301eb41ac2bd82968147177c052801700ae03ec1e9817102ca33cc07a83730246139c05180ef1465028e02e80a5002e015c2ef80fb07a605c47b586df09ce00b44088d19258e003c28d873500a6028a0b8cfdf1501048e7b5827d102200b4007886102ca03ba07dc01700ae03ec835857b052e299207dca6501f63f9402b40fb94ca1e4c00b8cf301ea0dcc2ef80a500ae3dac36f80fb024600b44088209047a46140d340ef81de37aa091c05701ea177c00b84e70a3e4a9c0418469150103ee273827d10220b04016800f0106147a07ac5df0bba193c02b40618016048a02bc06100ae0174052801700ca139c07a906b01f60f4c28a81710532305c858819b0dca407c37586091c6212e4732419b802e029427387250f3e1c7c91a84c30075060683d873e81f7066c052806113ca03d4835805700ba005c03284e7182e03ec37286ed0dd600ec1ca879b0e26060415f8f70830310fc221851125a2006a07dc299002e0294392879f072a00ec07d9227010a41bc0e382d5087103ee2d784e708c6130c4f2906b200203ec00789c3030206842218511238e006a0cdc0f520d6015c0b8c587002d03d6030805700ba029400b806509ce162c2c680f518c600dc0b891a303362fdc8fe8f150532305c0be82cc8337468c273858d014a1f8c2c58c6320522f44254901f178e2c3483792b105320b5445d417189ce015c2c580f5203e29a207ac4e700c202943f180570b1a162c00b82df17a203d437286ed0dd644745c48299182e0bac1de81830c1103d602b8171043d0346261871a80c3029403083d300ae005c679805d09ce03440cd86e5203e1bb4375858b1c62165401d80f5024648d4007911f03760baa0cdc0d1014a018402e801719e6015c03284e703361654392879f246a08120cdc06101a2468c00b8cf3239a02941e9805d00ae0194273858b0b1a318c06c80370072130c814819b17a2447c958837b055226f419e81e511e21f343e4923f004e03bc38f800f04da0a0c0dd82e705da12c219ec1c70a3634ac6fc88f10f9a1f243b78ef11a310aa62bc89da8337029403080d123463ee2068c06100ae005c2738171203e1bb437580d082e3015c5344123824600ea030c0610b2a066c02b801719e601740b8879f0dca0aa215fc5491c690aa68bc82118f9a07960f2874082e3066c030859502e2017400b8cf3014a01941ca820580761f344de87411bf2071c0f2cbbb23e5071e0e1906e8373270c2c9419b80ae005c052819b08a506062618b0082e3005c02b812f8dda1c9207cc5571c8d03d607a917880c30afc02bc05d014a005c03280610bba177c01d80570dda2fe407c83d722763d7c99180ef023300b413e8d1881f3005c835827d014a1bb491381cb0c7e107438f40658cda05aa02bc0170bba177c030803b0dda0294273805723660214835851d04fa489c33681cb00ca2a6202bc0170bba177c030803b00ae41ac13e800900161bb4052805d09ce285c91382a50726028c33690d303962a648f8831704d61474666842a81470e4c051406588461c7a02bc0610bba177c01d8ea500a6015c503922680c3177c2ee803b014a01941e98061002e1bb40078119014a0f4c00785d909ce1f8c07c40658bbe177401d8061014a27942ec8c8b00ba005c67980650b2a04bc14c839305ca0bb43e68c8e825f0e3c504406580c23a9405289e50bb2322c2738065254e305c05689fe80cb0e3c14d82e505d60b0c12f833880c3177c2ee803b014a01841e980170dda003c0328119a0d609f41028393038a09aa032c061014a0f4c00785d900ca03e664580ad8726071415182ea80cb018405283d3001e2fe42ab9323002e1bb42ee8cf3071e08440e28abe80c3177c2ee803b09ce029400b80610af6019402e816b0bb241ac67980ad22f2019413e85950dda03d41c980cf037e46146458ccd040a10940fb800f0e3e1cd421383be81eb41ec8a683dd11cd033e1848019017501967288064815b255403040a3884a2872032c4b716de071c0074061802e33cc052805d09ce145c0b88ea50aae3c8c08c8a6122f210a435481b8802f018405284e7019e0f5c00b80f9025e060414f80850552271c010833d083e00dc07a81e50b1a028c032850f015a1114407801a883f00ec67486f50d7e41aa19ec0a5019e0f5c00b806101f20aa446f40f9802e029406783d700c201742ee85df00761bdc15480f8802f107c00b818100c20174273833d0d222e7219ec05d083e005c3ca8060825f02941eb806109ce0cf489885ff0dde28448de812e883f005c0c0800900c2139c2d68d7b19d20c7637b872484f7198449f412f96160f6c6c78640802f01842ee85df0076017400b862c817b17742ef803b0dee029427385ff14ba235402b841f0a35005e02e89bd03022bdc2f785dd0bbe00ec1c982a500ba018406786f7086602944f085ad1fbe42a411f800907a60f0434484130e7a239c47688a5106a22cc05e8d2b062e449417281ad01321df41a18c670c42259c30b801712a2065c5cd8910802f1cf447787fd1a56) (q (ReplayFast.packedGroup 6 0x116425082970886006c103858d0b2a10c482d85c1024e1c7c0f582cf0421081e00d91cd01b2473c78a871f03d60b3c0f288e7108249b410342c19ece32f4276827b053e00dc2548cb8853f00dc27683a882eb028c0968065071a29a43cd86eb0f5d028e096801100ca29c427680fb002e0a7c2338fe714223b7c16090550b2a29443b9837b01460fec20389e10e7a239c4788ab5106a21043e4896702ea263214fc065025a29c48eb4297802e158c822412d81f600ec1ca80fb002204b465e86bd007602c455183e1136e17c414b412d80ca03ec19b812c82eb25444bd8a67202d04b6008806501f600ec0588aa307c205d465e812d0d7a31944db82978c8e1fd2096c065002203ec01d8175025a0a7a0bac4ed02a6053c0dc8aa2825b019407d8011007632f4772870121a227cc5518ca7207a4422008c017041205d4008877b19c608240ba8065002e00443bd80fb066d00460ba8209002204b476f827b0e663a6a13dc4670dea005c5088431208504b603280fb04120044642879f1d861e6a008c065041205d40088583002e04b44f0898d133a259c39e88e7106a019407d80a30b061db42b289bb052e25440cc82f31b321acc30a88991f1104b61048ce30021028e37a84670f3e1e5c83e911f006e3a6c3998a110b261a743b991cf1e260b32008c99d01f6321400b820900ca160c07d833713c21cf447688b302ea0cf435e80a306ca1fec26888ef0ffa23945a280210eda1e042b2827b0076469c2f88fa1025a187c54a81ad07c2443418e800f223e05a417582e30132029c1768d9d0abe247c2ea8fe11136004440c87b486cb019407d8337136d0cf603280fb190a1e7a19bcc8522610c767bc8c2506c905d610480fb00ca0c741c68edf02ea00ea18ec20901f6019418e42c18dea0b0218ec38d05423b7c66d8f650076294423080f70b1d0b062338a47146e24b415fc20f0d390aa62f986591d410a7e3cf879b0dca1eba14bc9671732254213fcbbb136d0826936820884fb180c45d4209937e0824511806504fa29c44dd427d80ca03ec51e8c85156109ee4dd803b072a3b92135ca71190908fe119821a843f0a6405386268413019461d91d68383070413d89d48383197432c894082d7048c4ea812f8cbe2602091c6590cb6260a08cca0b131903ee032831d00ca04bc8eb40ad868e1eda032c5df0bba00ec03280ad002e00542ff86f70bba17640e58dfb0c7619c419b840881df17fc3398c26815b17644ce80170bb203bc03290a90ef626dc5dd80170b86176403290a901de1dec07d862d014626dc4b3870911ce23b4472812311f222cc5a283e107de0fb46ce8647013202b40e080ad072642a4344823f0f0226fc35d8e5d0b2a0b0400782a505ca109417582ed035a3bd42f7862120ea1b6c14987b9118903ee03281190bb2267403280170bb203bc051820913c242a43bd873d11ca2d1439a839301f6170c2ee8f711b3a026421286810e6a278439e88e5168a367404c82e500ba259c0b583050abe006c72c40fb8bb2170c07d420980ca42a437b85df0bba47a496390ef15ee003a0e0c4d10e7a23945a2803d007e003c5ac83c106c905ae39e88e5168a367404c88f10f92239c41a823f136e25446b883ef05e60d148028a2f11d6358401f8f770262027a08cc6f70f4628ea077c9bd00ca17fc37b80ef0e7a190c80540ef814617644ce806511ca2d142ff86f70b86384c1f087e68147005c4c64065802e475c3768065002a22b43d2866b18e901962ec899d00ca176400b80a30ef603bc8eb816b0b8604644c681c10e821cf4104865517ce24e4067891e84132f9c17e8921019e24ea0e0d1cd11ce23940918b45136e36744dc83ed11f213442fc88570092259c4df86bb05263e1c2d086ae8233200c8eb40a3a3ae028c8c640ef937a17644ce811901de005c8eb8e2b0bb201942e184d103821cf4102c64703ef197c4be41c191ca2d1477186a921110466077801723ae38ac66240ef8bb2019400b85c301de263408c91cd133a25ec4dc89b709a20fac2fc8d7117c504668eb806502d61bb43d1871d04b63c02077d1d7014645e400b91d7014601942e185d90dda489c0778df911ca2d1477186a92122230c4c240ef854206fc84740a3871e028c4284065802e17648eb85c3023238ac0778065170629e414f8cc5137a072c8698a9905da0f843a0812391ca2d1407dce13133903be8eb81191c56005c2ee85d90b8603ec662917918fe1cf44728b4501de267208cd1d7023201945c18a790016048c0e58393054a4492091c6ed04fe0704052812303ee066e213871e82471bb4666826b0f261c7208cc0170bb2475c2ef85dd16f628dc07d811902460e4c78091791bf2267447284d124da223c450417192be400c2f98b6a824726544b0894b1a9e24ca08cc38f0542072c6208601224903ee33783de81df367404c8299140d02f62f98922814b19d458840a394a215f453a405d936e26344bd8b231339015e4c68bc91339005e00b80570dbe028c347805700ba029400b8065017a03bc36f906b0076130c233877e81eb17fc5b940ef89ce015c05180170dbe162490b80bd8146005c54480568147177c2ee803b00ae005c07a805701460174052801700ca3dac36f84e7017a28c404688430a3610bc38d40bd8bbe139c05180a50fc6059402e80572152) (ReplayFast.packedGroup 6 0xefe3398299161a43dc6004113a116146a03cc8f9156a1d742698ec90a0608bc089847f0fa21ef43f783bf00f20ac47488856877f010c306424d8eba000c02090c31c72079e24b845483730c1c02d41b3898e00ac14140c3804e16fa02dc05b0cd6385c33f8ba9018606cc0dc81e6815b0d2405641e78b8627044df8e5d131a1aec4b388fd11ee0d2c43d8aa9107e0efc2b2824d133a015c5eb8067183a046435e889505322d8463c81e7059208ec82d857b0b1e22ec13e80090995093643d837d131a153c258872b0e5e307457e831f049a142a1dfc98d1a4626ac2a784d3096106e60d980c3175219fc46e8d23037226fa0d9c1b3175219fc02d89bf1382267466381b99c2e49b43358d370bfe14bc61141b39752030c335867f00b6148c0dc8895077e265c4ef922903662f5c43b8aa9168a214c6938e1312e20f8446e8d37136a26cc34589d0877f016c33f80c3037222541df44399faa22121dfc523138239744c6829f0232401c5eb896710ee21ec46e8aa910a62be447e89ab0f1215b435c847509a906e62918ba90186385c33f805b0aba26fc4e0900712ce19ac35489b91e0a17fc36e8f2d1d5a2dca061c3bf1f4e227400e8e170a9619ac3a88ba90cfe0a648768c01038643141bd87330bfe18040fd809917a21c5431f83e11caa06e469180c2877f385c2a5866b175219fc02d8439136a348c4e089bf133a26ac26c900712ce0efc4428b4911f2215448487710ae23b9c1a180d906f62bea1dfc4d90532231c776852701320f845768bc50716003c45d860109d22f3428983be8873385c7d3866b0afa10e437386e90b0e003401d8299118e152c45d85110bb1161e4638e51113a152c4638587001d10e627388c70872496c007443989ce152c3008905075a100c421843906ca2ce414d91ba8873231c2a582990bb2144421c457d918e385c2a5889d0cd615f452a8e4f17ca3d4a2becba90dba463202dc3070532016c2be88c71ca22ce42ea44cb8c7618e40e484ca8bb348f479e8aec8bab0c1c02d857d118e39443358b2b0a9622747d38ba90cfe0a644da8d23133a27042ea8e630392302c00745d585320c1c7cf8aed0392003c04c88bb00ce16243fb8aa9168a1e1429686bd07c224122c4c939123e0bec64d457d860e016c7d3889d003a19ac595854b175219fc14c859521da30040e190c501760dec0a985ff1ca202641cb90f1203218fc69183e1018749b44d3906d152614b202dc307175219fc14c866b16561654215857d0aa622542c480c3180243142bd805b1ca1162639984f3146e161e0e48d5a818710ac46e8299060e2cac98c80c305ce2bb42c381cb029e0e5a2c3c42b11ba0a64183859505ce2bb40e58c910b1915f61838ba90856237433f82990cd62cac2ca81e718f215ec2c3857d0a6a176c6d882e68b0f16541838299175210ac46e81e718f216322c1c8bb00a62f0a2bec299060e33ec6488f9f15da072485e800b191515ee862858d0b2214d425583a889eb1ccc27984f5001e06f46ad441b90e6106a258c98d067b0464281429f933a13444c6420b9b6600440a2c145067a26220d9c3cb1309051619e8cae824300e414140af9cd23fb419d408f824205140b1404b8a9642cc2bd87a10a96139433e87490ce6012c0548d79053e15e425788f30d2a39ec2f58bff194a07a41744071854e082a025c6730af619f42a5804b1b06118c7e18c94809715ec3a480710532012c64a87732519012e2a584e50af61e8433e87490ce615e405780b1011e14fc14c8c6f011a012c737818da51a00b2025c3d500962ca400785eb17a600e4648408f9b1e0eb4597800f0b6a00e45e98b29072d01c633e86730af202bc03890b71b1e00a42da808f18dd01c6272854b0cfa37440c686730af202c42bd87490c861e8425885c319fe17ac01c84910afa146c2da8c9507b23d64111873913f60e84620828b23aa43d452186c118ca26dc2c19293121222c44b38951108a01a403889ab137626e407086a70365160e9498909106e259c4a882f11add15f6057801d011e00a401383d91eb20a1400681a9189a07d20c6c18d0b5a37fa2bcc54b09ca15e22bdc54b23f115e671f8a7a896319e43d38d7c88c7139428e911500a6002c53d92fb0a8511663598a44888b34cc5eb443381520352218c51d08921ccc27284eb0e263cac73943e987ca0fa4502442f937626dc4d58e5f12062702216c73709de22d4163442b9fee26fa214c42d003d109e41a88571cae0af414887b106b21f4220fc6730ea1107673c808b0ee639bc1eb852087eb17fc1f7c67318010f7e75981c3218a19cc06390e287bb2eac28343d187320e6c1379082875305541b2438f8f7e21942688d9d0a4e027c00183f286e71cd439b83be866f0f4401d83f5066d0d962f380110bd90cf626984d113350cde25f8442863b067c0dd81f8859f0be41488fd281af0234189855920ca035a160c73524610a7e2a689f0852f0bc41ad859910fd09ee3c7879102b1084637a86ef081508263e581e281f7238438e4065a2620e4c19b401787261e6a008c01100ca005c00a820901f6338c19b42078ce62f2a0f5d205261d05d61da8408802300444de412d93e63be2051c0f71ded00460ba8065002204b47b38cbd014613b45ce827b053e00841bd8017006e03ec7f982c11546415488380a905ae)))) (q (q (ReplayFast.packedGroup 6 0x1afc01682390e462d442aa84230fb6004404a863d05a21ce45e28a3680c31e9c3ba877702521ccc3a786bf005a39bc11c87230e3a33945a885551ec6108c3ed8011012a34dc87886e91ca2380403046bf8f4e04a401585b5091609740f58c6d06e112ce2a7867107fe283425986be9007076404f47f78bfa215c0b9862286670ccc48c47e79fce3f9463547e59a2627d2043c0871bc51f6e3ba8d650eed1f3604387cc8f9f3bd417547cd860a0b223e5c0110b751dfe25983648c2b19cc23b443d895e055401d4427801a180c6ad42f98eaa1d4c33b87aa85df0bbc0cb864b0be2229441a861706ae0ae423f83c70e521cbc21341e985320c346b48fcb164a07a2167cb9511ce20d455a807505f2196435a82cf16b22cc4397843c859f01d417c8f090c2a0b3c15e81171cfd191614d833e8c4f1ccc34d84ad0d3d16e63788a8e8a130d6c7bf442f87123afa1f2c2770cba07421efca4b0f4e2b7a19ec03724590abe4f690c4855b05cc32285f10b2e166c35a87d51cfe2a7430b8813055e05cc40982ad191206d20f5c8dd0b72014c4a883df11ba16e419e87a10f4e16544c689ab1cbe134c0f585c3085e247c03a8627131a165446e85b9067a1e9c3d083df1356397c26981eb0b8610bc48f80750a120f9476b85048a13148c4bd8b7f143d0f964c6859511ba16e419e87a70f420f7c4d58e5f09a607ac2e1842f123e01d417889c10ee6014c209801d0a0a21dc43e8a8314d60a84284811907c9142618582a111ba17bc62084ef09e2003c83b81bb03e90f96712828f052226ec32d8a7f23ae0abc1fa89b70d86222c644878707ca3aba217c9c113760c547fc8553169e25ec7598643023226dc36185f10a1224243c3837b16cd07ae4c688dd1356134c2dc833d0f42397c1ef87a70b2a07ac18a8ff90aa62d3c4bd8eb30c8604644db85f1085e2424284c8a710f61fac53f82b30a1107ae4c6891f00ea23744d584d30b720cf43d089c11cbe1dcc3d385950542141443b8aa910a615c406c833b06f607ac3c5877f136d0f7e46e85b9067a1e843d380530b2a0f7c4e08951131a348c4d5899d123e0a845cb8877155210bc78e877f87ea1e721efc8dd028a16e419e87a10f4e0a845938fbf07be1dfc46e85b9067a1e9c4dd43df862a0f7a3bfcd23136e26744d58e5f18e51da63618f1c867b23742dc8ac511ba1f2c4c68a590ed216544d584d306160cf420f875310ee2aa48eb877f071a10ba3e5c98d0ed216544ce8f45061625ec20f8a57136d1e56589879b214634723bfc2a117a60b9437f8531001e18146204769931a170c2de89c111ba26ac269876311ba348c52c85951e8e0a8418589bb083e1d4425889b70c8621dc3618aa915061e1c6158fa08107020c007472585320c1c7a0803502a607347cf44f389e62b22380c2171b0d0e0e36b83830f0d17ee2fd8d728d8b0fe4360c3d3087d1afe2a1852f0a7d1abe39b8f208247048c39e46a7a212190414e8b0a8d2b151c2a083ff0ac50a760ab8c6883e30a74915412f89b207c2091c123025d1a46290851f09ca1582347c6dd0e3e120c5f540eb81d61642345c599133110f608b843c8cfb070c337862c8c9f0ff4687462d8bfe39022f6c91b126a25dc33189888bcf197449c450da0861e7a214c3051ad109663368b7084373b9c5498eec83e3171c5a58ee6838f0e4c1ca81c70075077600c8d7501522fa40a58fee83b31e141298788812313643f24081912224da03ecc950a1a4292029c367053602442f3836700fa2b343d087a70122086c04085ed06f618b402c805300122cec12c829b0c3207c42918307150e415c16381dd156626ac4c68b7f09a60762199c3cb122d07ae3c581eb0f1107c654381ad03e109661b38333004e193a040c2590536024427887390436002403e8367085218b459d80810c9e0ccc2ff89b68c9f00ac2dd8b288c5b086c048800905360d9c787802b004e16ec7744429812213c4042804b263109664ce8acd0f42086c04887a700fa0d9c2f6837b0852270210dc0910016002456687a104b2086c5368f5f23662a345fc45ed8122002414d836715ea01548338f0e8853348c14d85ed060e0b2468d81ad085117b614d85e7810a3f6a214c29b028a26ac48f89bb136e3b9c4848821169214a404c8307161a0b1c49c818b04ee197417d81d08123024459441f19a4627047d589ba83d71d8c36189b081232b343d0807d05360d9c10d9077012232541198ffc812307ac0bd823303e20244787421b8b5a09620f8c027024e3c3a03ec3670eee1e844e0829b06ce0c4c1648087058e3cdc46e807d085a08cc016817b001e1e840f88d2308521ecc593821b0c0a1df422f86990d7a179c57d837b0f15179e788821f01f910b614d83670bcd10a618983671e6e0a6c16382c900fa07c403385ed121221ec02b41f1a11a154c18981491f9602a40f88429085a150a313ca27121117b62ca8b288bcf42847a141e9a11a154c0a48fcb015207a42148544882f004c20b45df8ece23622eec19109be215a2ecc2f31bed14662e185188bab0a3426c80e3013601a472487db1075161e77685c71ac515f626c87630b8e30622bdc7530eaa19e43d541f5999a21240fa41b38e3a06cc38d452f8a7a05545fe450b8b0a33e45fe44cb80e6141224bc7631e6a1e120a4c31305322ffc6b481491665) (q (ReplayFast.packedGroup 6 0x1b8c1bc4825a23e4aa2091c73b0245206e6b89004902307c485e43838eca0e0a284c2f10a1113d627684f481eb1bbc07a480f85462ba2404c0f312ad1f3614c87cc900727d47f144eb982228fa217c2a1085d10a614c842882031bbc5f540fda21e447a076c4e901f9003e076800e81e703cc007407f80fe003a031c063001d016602c800e81fb13ac007405580aa003a02fc05f001d00f601e800e8017002c07e4009801204023fcc00901f902ce00480b28fe30bec745454587f615442a247a78f0a349c90347958fe248323c9d13f131d1d5657b8a328e6337bc67b8970885b134457c412789a2307c3a04085824e32542d68085046610b237fc73505ce060c7a040d581520c3400f881b02920352353c08b177d14f62ac8754858b494483542a5861a02a4152873716b627d2152c30d0aa635d44f884070a7a055c1528735058914f637f853c854b154c4f884071aea055c1628a6f05460a94353453da21214f4653472382ae0f6a376c69b0f223e7a062c3ff018a2f144fa84b2828f022c0a346e98aaa0be232dc9b70c7f227c4e0463da1e218fa2eac559062a3aca259c4b3161d06a6339830b196e31f400e8e4b170e08dc0d4453783ea4632278c1f5229513be75a89b8889f0c2c759444d838618fa219c405120907d64dc86a303e90fbe18a841e87bf424c3ba41d3842e189a0c4c18913ea1cdc18681d315d2007a0fac0611375074e2a984e509e20c34219418992a21394267891f131a25ec0c486631271062627281d3131a247c03a82f1137625ec00e89f50e6e133c39981190cb6141c43e888114d620f47a4830b0376062c0fa818884df3fdc58f8b8e83a7074c27284ed00c226d42158951123e26344d589bf171e01d458f426b8e6e1ccc1f740bf817e166c52d87f883a7133c27684e503a609bc135838d103109ae26784ed09ca074c137826b09720cce2f0902084d713b4272842b099e074c137838d0fce2544199883704d50cce47e82f585a626fa137c7a10f221e4c215826f11fa26fc53482d391c64c0a137c7a1085621ec4a8898d0a0a140c03a833284d744141a28ccf051a2e346858928842727d4109909683a713c427781d30bc6178429c92b683a71cdc3cd879f0f421e940e98ef9137e28d468041d38f361e940e987a10f3e399c2778737081628ac0588fa90a89074e4fa873703a61e54729826b206e00ec0e48ef884d713c427785370bc61e3c8a841d393ea074c3c882618972101c5e341d3962612e20dec1bd152106de227844c82fb17fc1308dfb02ea285209bc5ff1e06310c0ab8d1106c9018609b87a702fa0184583854b131901860db87a702fa2d5c09b86e90dda018433b866b0cf2074c2a584e50ea60b4c23141d38e4625820dbc137036d05f609b817d036f0f7c4c6417d92ce04dc4c6826b0dd21bb4030866b0cf205f40db8937135a253c4cd8081106634d45a28d3905a22e4c2e18b4c836f1dac135817d0f4e352437480610cd619e432188110c7a24ec490931f12a6004c0cb82f5107220f41a2828d10461cc42ea81d31fa217dc6dd826f036d18f603086790cd61ba43b5826b02fa20443d38643100618f41888a710b862e4c41685f112a20a34404463d87d618f41ca86bd0dbe3b9463285c31871200e030867902fa2402298c3eb186e2e4a135c1370dd21bb403086770cd619e43d3897912ea257c3b590ad101d05f63d390ac826f04dc03087a71d0205f41358ed882fb04dc3d3853102fa2b1c27c86e900c219dc33586790b86157458388250bd914c609b87a70a6213e440186ed0f4e20663bb8c930fb5200e09b84f90f4e2cfc3ba8ac70dda018433c8e8105061f6c24587210dd60c4475b821e8a6316f418682a1071a0b940aa90c882fb018433b897a826f018433b897b09f204dc030866b0cf21e9c4018819060e2c1c14c8fc710362f0c0be8179150e14c439c4819900604dc27c80610cee1e9c2ae8b069007018433587a7026e2fcc3768d23136e482c4ce41378f4e04dc5ab86e90dda018433586791032200c49b894f0cc6247240cc9531276198c490480380c219e449c87a712a20f2c0cb8a9b11561dd455e859518f504de37486ed00c219ac33c8803026e2702401c99b126e26b44a783cb032e2a6c4518d231eb504de030866b0dd21bb433b86790f4e1dd469185950796140c43b887d168a29ac40c880314ae04dc05a8d9a9007267c629894c826f1d8c1e5850310ee214c71c8b4515520f9c7768dd3026e200a412d20b1b351ba6030866b0dda209433c8145099e1e9c5ab88490dd20c1c14c8fc710362f545e148498dda20943d3814516ae2124030867710e619e4430872f0e56190c17a819710fe29fc5578bee90ff20944c6487392f2134c4ba4861926e134c49948499232134c48e4825904a152c26787a700c219ac33b8d49160e118c1ef875305a715e416987770e72324c7ac483b933e45d44d048258dda267426c89aa903324c449a8b9312751c8e4c5876b0e4520464b1894d126a34d44cf480f9292257c4988d3512f91c8e4b08933131e34d44a546ed80c219ac3d38ba500290f7e3d383df0eed1ba64a784d3129517b62f6894c8d7f37042f9810512d518f63cc81570f2d0c4601d83650dda279a055c0ab001d0b464b2896b0ed626ba04ac3110591018603087a70eea1ddc09487510e9e) (ReplayFast.packedGroup 6 0x1bc45f286988ad3404c34c44fd8bfe1bbc4a444f58c7226d43914427805636da1fac2a107e910662d08d30855f02641f082ae86a7003c01643518d321ddc1a7ca7d1495071e0e190ed161a19bc0e38fcb1d82109c30090c086231d843c442f79f7a447a15dcfc5033e03b215bc0b10af1095e00f80d2844f0f4c28b42078dba03ee34d871d01f6095c141417787a614720b6ccd3134504e600082f71835039e2ff8e9480f701ec2cf859d0fb101ee3b8835f0d6e1f62034c1b90f56081a027c4f50b090006296808100022774155804f25d201a2027c52d000202044ee883511f21d7c1a882ab0ee24ba41a7400191f21d7c1a8877100022104146837d08322cdc0b6810b0c1e215c2b4800111f208b43af83510ee212043ec882b0f7a201c420828d0d524b5402780e7005e04e411340698ebe0a3400088f906a21dc4240860f10ae08b441a82b709fa0c442d24045a5ee151a000c835051a0d4415d88f90ebe1dc408a8c61000213f4022806905e201ea034c8f90ebe0d443b884810fde1ae43de4001906a0a341a882bb11f21d7c3b881150902215c00080691d110006146926d0d1220d41a882bb11f21d7c1a88771022a1204420828d0d72395c3de87d9100e1fbc415800125aa166447c875f04ea0d443b88841051a13f4037885701ce04e420c8b3706a605da113c227083114b600889ab0623020447c875f06a21dc435c8481137a167c3ea88350ebe0d4414682f317323ca42ee4081810223e49368841013a1d7c1a887710b2a28043d290af169a1b7c3cc837b02ae10640ff869d193212ac6c18310813b14b447c876d013914b60088081810227021a9c02f01cd02762158c088103210447c875f051a0df47498419166e07fc500926d1482220c040898f002a17c4519898a81030a3447c8e9310820df420c81ff140249b45208b37021612041a980810aca1692040c8f91d2621041be841903fe28049368883166e027441a875f051a0aac18c80811472319a04eca01013a19e4482409d940219e414688f91d2621041be841903fe49b44418b37021612041a987810ebe348c4ce8d2712122d24458853d216a26dc4bd83eb0c923e442f882510a5a313c48e809d0fa5290647c835109f23b244d58015110717fc4414a3b8d1249b251cc5f1146715a442b4a318b3e2b72517c9f51b5928ae14c8fcb1daa35a2513c34b15b928862fb82930fd128763de87d5100e1ee41d28ea881d728dc094812501d611a48f74a1780fe14724fec00d0c0e27f250ac23b024a00b2218ced10dae0dfc7ae40af854210c42248ded098602bc21790fc942316dc64a83690542083c67a89ed17b60cfc313860700aa1472506c9150e3d282e274851b0a2e02245244a098bfe4982503c06712a927e662082a119ea03b410b89fd0c4e27e202cc307053222d402c49ff846a1a724fec69b0d3e12b423549f994ee27b2466c8cd0e1d27b687f83388137027404d8a0493cb071c18580fd1951274e0e390ec887310e4709472398be1c8c41e49c7889e25240e189c30aba1cd40638bce9387392c4a481c306162e1c39a82e3046e3b6a4dac4af18bd26c694d82c88c4713942a58c6f0c4614724d7c7a10e9d266e3008603253514f6186853c932b0f84669498389ca26021eec8a5156a0f7430b40d38626034a4c0c8c5263125e61508f8309ce31046e5921f23c210bc2c88e7d007645dc62348838dba1a6a144c28911062e4a4bbc675170d25961df87dd1d5638ea1bacded015d000603d800106e91da63b48bed162d255e33a8b1492ab0a647ed494f8d8e2b5a4a6c2692491016639c88bb0d5e016486d8f3e929319cc58a49418bfe0a846208f0501da316410b8a2521fe00ec8a08ca6919b233478e493d8c02467249dc6eb1ce924de26c85c9013a14a20a3c30f028d1b061fb86c08c4712347ac42518c46094430f44e38702138a498c3051ced24b62a5830d060e118a492c1511fd5248e2698be09237167c66b491789b227f213cc2790739244e8818d1e92232f1c8ce82e10c021902226c66f08990b6e39a82da84b7072c6608dfa833743c464140a5838641c407e866d195243140a9803b21e2096c05d819b014924162a590b292071e9448040798b3201e247bc405223d23ae2e88f8c81a7022c2ac80d28ff323ac0a687f891d74bdc0a6800a91bf12341ec46d5965a1b5475e48d99cc60b8a46ac73d15b209d21dfc5cd07021e220d4c35b1d91058e03a826e826f0efc0d440d7a03604da069c0d301ae30140538162918f0c1c14c82e3150e054c81c48b5860e0a640e488b4918b0a64461cc7d0e72180494d48b585c62a1c456c15301651d562f4929a8b0b1d547bc84690b0a35441b244b38ce213b425948ab81fa0fd2451c1f10e7103562a980d4914346742bc4861861615ea0cec191033a395a168c86105a11cc64b887310022238a24fc4811f49093624f82470fb900c6269875d0ae215b412680e5006211522d1c5a300e61f0244fc06723dd226e2d0847f024d223e35b8faf0fa521fe1c08ca090e71b2c45c4079956a01e47634861802247522a8c2f70cc2185c8ae88bf045e3ca20eec3090aa20772393c29100de0ae20cec7270e561cbc0ce48498c02180c8f8483d8f421e6241cc0ed0e710f4617d83d0906736646c840d5854a035205fc073017d1b8e88f912486f3))) (q (ReplayFast.packedGroup 6 0x26ec324855300223fdc3d2897b0f3626dc3358d3a8aa71e942a9875701a9192605a84f90eda2704324855310c20352324c0bf12a213e44ce8021053e01bc46e8967013b02748ed406f86b6397427c89ab1fee09bc6f080790e0601bc1c0837f110a2d0404f8eec8837058c4d54193924e259a05fc2ab09f21bb400a89b713563fdc35880bf138225ec32485f10d6e134c27c81191cba12c43e2819310ee21ec35c816f155223f472183bf1f0e238c40984310fb902fe4bd879b1376134c32484f902321e945aa893917e6247c258801305f621f405f86b70d72219c012841a8f3726740108a568ddb06e450046a9936e25ec2be899c823f047c0b346a58d6a1acc1e381af05dd18ae2f888af119e241c36a8ed10f0a17343ee827710e237a224bc88516922ad44848bd7092e1412314c0f3067513c635e8b5309e1178e1e6859717ad15e64838855121221ec2cd8505020e15c22adc3bf03b2280a299c1bb12090e464cb842b18f5028e15089790146139c7c1906b20fe372c10783908a43231c40844f38fba057c22c44bb9c5212ea1bbc555196905562ad8e0a802f055400b42cb80220a6482b84f317620b2c1bb8125071a3f3457681cd0ff207ca279d0570e661ecc37684eb82f207321bbc733053200445d882cb024a46d471683770dea08d47e7869e83671b94315873103650cce3d2866b0dca2c2422789e70666178c299819a889f1e9457242b789ca152c008914b089e1bd437b803b1a3e0adc85b8d8308c63e547b980c30bd2308c827444fa29600442bc844f09ca152c246848708c6147434c85e90c0a4a6a227cf4d11e510de4138a02883b10dc290408182361fe2010c0810042348c3d28a00835f01bc50d40bb8ce61e9418590ab0386113c4f28b63003a156406389c70f220ba2040c011138206bc4b380210eda1eac04086a9137202ec0088901020b41cc00a40bb837204144a84081802200843b687ab0102005433e853681030c2c010876d00221eac33c89c1035e259c1be85c309ce3f0485a801d017649b46e5841d0e6a181493e808112a218a4421929b06ee3c3a040c6791f8200744b3801113821d64155808119aa241c140878703fa1af47898a2920221a7220ec967002227042e1873924660a64279846912a2036460786bd108906be46e80210eda00443d5926d09ce028c2e181af20fe3624107919b07231a748f08467085e00ea010c5c30042280451d89b9169a348c1c8896711ba1d3c2aa841c872328ec4dc8a010042170c5a68de723e900862e18021140219dc27580178f361e5c1c886eb002d13ae2e18d2311ba49b420ec0a309ce06bc6c4907f041e466c275869d24aa40448fd40218b86107469186a500411076352841d136d1a963358a00883b29044dd86190b861a9420e89b89483170c6184a398e1640ca519c733187e3e7238cc97b0e3226da4ffcd391a4a25ca200c401196101c62da8c950b5a292c842807093fb16d464a85ad041a27f2224c4d91cbe215a11bc67b098a11220a3c30921820b9a043c019061e021c0a341fb8fb220ba0fcc1f9046e07ea4fdc595024d27760878458936b35043418d3a91971e9418c815511952496689883884af15541508cf509ca039c4128dcb07f6200c8ce85eb006a0e2c49241778ab235240bb825692ff1f7422c493b8d6a39fa2bccd8318de15e489c89fb22f523ce272854b1b0623cc2df48cb92ce2ee449d879682ab0e344bf88cb02aa249220ec5bd169a3f943cb841d0f3526ce0e989f486e70dcc51f4731807200d41b246e7849a1f42297cdbd182a2a5c33686e70a5d1076824841c85470a8c398498ba23e46747a04725a5361c9481c41b38f4a279c0d984a50e35260614d82171071131e263845492bb27fc821441da28e0e5a0bbc177083901f603e80ec929317847dd493180721bac4ae40c38056030a48ec2991261211e187884691af4a6c28d48b5930222d407646cda4d21b3200bc365002e00ea3f1c08b061e41a43f144b78c0212da40ec7370575197640e865d11ad207649f864b1389131e4358a02824309745a88121098d195e4bd8657136d0b6688f82d923dd18ce2ab852088db181c34f42c5982e354c3cf82eb060618cc0e641578542055c01d40a388da028c27384690c0a0b146a8446d8146003407b80350542055e1c5885e814703dc0519027147e0e2c73440eb93ba44d44e540a3814628fc273815702aa20740758d508147139c51f80370146055c40e8d5108da00a407b8341101205fc66f84e701ee44ec28f815502ae247416182e8923b139c07b913b0a2e147c0aa81571f92032c17440eb81ee0cec734846103e603ac01644d585ce0b940d684d4920b085c84e48e38d723e1c3e8478d88be1a6226ac37b0f1a3e8221cc7591b8a171c2cc878903c607641df87bf10de13545a38e130872221424bc3c7092d13562e385990eb20fb435b84550ada1ae441888ff09a922b662c848713f91cc617388ad05c502ce5438f9f072a02ca307c7510ea6153c341443f8cf610fa18fc60f0e61042618f8327021237720bbc1f10e6e155c0458176910719f4936480fa1e243623f7ce811a3d09a6184880e82fb0cf41cb826902f91e4e14c81c321da0c0c5868e6310920b22391c9c90f26458a307c8e30ed626ca074c217041e03cc074845f0059177601b89ec8b0b) (q (ReplayFast.packedGroup 6 0xe2c1c4838d007627046918763235a2424483890f169221544db8571133a334c1f680071375062615087ce81ab237404b84f700c2031c341805f076e0ec406a80df061a1d3485c8749207211043ba80370a49035646e809709ee017c03080c7071603544da903881bf031c46e82a104ce216c10a81cc81ab23744d587a113821d8c04b8d2309ee017c1d08061018e1a0c20986430d120514029837b07160e248d6803b1212241c48789bb092221544db80c5000e15c42bb84730b3611544348458800f1b0c248837b0ec61a2431381ff0652001c5d7856c800f22c449c82771bea11d422a886f10d6001c06f8a0303620952062c933129626240cb8858812f01848eb80970a9e031446e80d5188236243028803233a20941fd8189006a0e2c0798fea831300ec2f587a11fc9035603089b313ea085c68990ff115a098c5d38704812f07d402981891882031c06a88dd0542297450a8d890c0a0b843a5919d0eee1f6c1b58a7d012e47bc195833105d63b4c34e42e19b1207ae302898a818f0c2c5938a3b00c2014c0f587750d521d1c0638cb708ee00743be828586d23c5c7cb40c79476031c7df83f517a202640f588dd174e07d43ba86a90e8e014c0308b27061626ac1508a1f06f62f4c66d833b050a3e5c525843508760b84247803b08be02aa50fc9c1097f086c4ce43f59476031c0f581f50eea1aa43a3805300c22c9c18582a105ca0e2c5bb82e18efa0da45258f171f2e12fc22d8435091d031e51d81eb07ea2e9c46e8d2303ea1dd435487471382014c0308b2706160a842ae8a430542031c87182e119b60a147cb46a9947607ac1fa8ba711ba07d44e080611356287c50a86a91375290e4d5876306160b941bd91ad148324245a4805c942b014c0c48c411b1218148ce92fd10490fd618588dd13560a841fa806f0386330c8628fcd06f602644e0821b142a262251dc9bf145b005c4c6455b9c86156a514c0991437161c4ce40c58ce201bc0624a15802e282e0fa89be940f24243cdc8b10e31089e64a822682271e6c08944ad8d3e1a6c25689ec93e70bcc74c49e78f6608a24e3c29905ce3ecc7a040e99ce20a4407443a38c8e17c41798e991ede066414887831eda1ed41d18b1a8cab073c32a83171b5e2ed2050c3591716418c05049ad8542310452e86030c0220248ce90eb05d51f3605482d913ea329c8808bc685b302a41508d750a8e10148808d6905d6329c06582d901e63c9a0c6c2991cde1f340c6497d839222ec4fa8ae119f9178621484b9015217842a246118e5618445ac47f985360c141c687cd14c21fe4172492787ba28841e3902292234a6c3028c16920b022c8f648f78efa0d0c56148e38efa235e59a820f1929233e11688e7106a23946cb87d10be206446a187e891371b7c3d18c0690fb0a443dc46458aae089a022c6070c0a1a5c25584a9008a1912438c6050d3101b603686988c7b101c31e40718b6e01c2430c6b9111d214e3778d12908b1e8c57244038c0212e4201864090870a642ff8b5d13ea072410b85b913d91f8e3f082950f7104f609e81411b391f4e8998b5888fb2f241ab850708fa0f1c3e887b90522365a26dc6ad0d561f42113c0ed044e136a3e2c07f25360c5a3d5c30515ea2cec765479b941601fa1a0ca9f1a4d020615089ed01020d0226ecd290e7d0d4e0b08afe81d3137442b406d842a083c074803b08b601b41a946eb81da2b9c263441b8be21b5444740878aae021c3f1426786720d041b587f884c70a841318267085e0ce404082ea87530e3415086eb0efe0ea40a8841a8eaf272c00889ac8e1b1d04472875915f2226c3e946fb854e4392376c9f50a8d19266f68a15067d114e2e18d2320d6114a2a9c2e11cc5142634f869b228e28b226dc0ed0a2e146c1eb80830059131e07688d6870f00cc1c344b38be22c6412887ba887319e47e0442385322972210c42114e10d3e1a786988837448c7c282ea854b30ec3728ae5089a12bc25c41338e1a253c1cc8133073d0a5e490897d03bb077413489f484fb0dd428d851d091a16fc08e8a4c84df1db415588611201089611287d084d70efc72187dc84c33ecc15141a98b8e17c45418b4510a6136c76890311b8e15b41f684c682eb2f940ba41938c06180467e827c82c71a6c8068720826f058c09b879e82c71be437d90d1097200ec65389f313ea3be447b8546826f12e405fc261080e27d44888546813b1bbc52e913104c227d2037c26b054a04da02bc041020e039200bca01017e13e433b80170a9e2fc485c8057002a12cc1ff8e5880af02fc00b854f0cee31743b6886112722fc41838951061a247c4d581a911fa20dc0cb8508802f015c4e087a509f201bc00a89ab133a02fc33b91df0ea2247c183801712a235c414b4057817e19dc0aa806f136e015c4ce84f9002a3fdc4d5829f0042397448f816312a20c1c21c8909120e2d245f0861b1c25015e03784f9002a02fc8dc891f09f23fdc4d58021133a39740b187031e3a25441a1890910f6281c02b406f817e01bc4e087a5161202742118258813b1e94372867f15320b543cc406f813a26ac27c829f0042267472e81b912a2058c037409d89f2008400888dd138206e44b3809d12a102fe72e84f9017e25442a9891f141e106c4e0826f11ba064a137c4f904de26aa20dc4f90022106a2a9c4f90d62) (ReplayFast.packedGroup 6 0x25e42d680a31095014e03189bf00a6017c500406380a6001c3d083de80a7018c4df8061000e029c03189bf00c226ac4e08763000e0a84057854b1a4607d41ef80530b2a1dcc64a820f19b60cfc1bd80d9235a241c42a857109b22672029c063137e1df400380af0a96018c4df808301860a840fa8cf5081a0f7c3a3874b0ab200742f280ed1382292c0298f4101322f4405591f1012610bc01d851f0d7a116c24484b480a7014c0308b27050902be03189bf03ea001c0578063137e020c06182a1107226ac4e08763018a16d47ac8a10818b001c1508cf5164e012c06180ed00c2146c28b91f1018902be03189bf0106030c00380ed00a601844d589c10ec60a840d386830a7a07d467a80af142a325428d85171bda47c421780c58efa47041bd8329235a326448486bd0f35030e00382a100a6018485a8555034e089c0fa80af86d2083c11e86cd050d029e4a091d68107020c1508063014e0c2c17190ff1416074c6e540a78106001c1508063137e01c4029806123ae02545b4877c812b181c37d408380c626fc03089ab000e0a840d681c9030605fc0dd87391c3213942848083137e01844e0876322c220ec3b49170810726fc030865c810313941508cf51b124672031c76d109649b4031876d000e0a8467a808113f2181c0418a77014e0f5c6e8848911421794206809506720cec10a92f7238102561c583890129029e041800701021db44fc86070e660a8467a8063015e029c50b851704fa118c245848707160e242f2840d0129029e3b68081015e020c53b800713f2181c39982a119ea018c2a585590bca103400e80a70a3e37b41ba842f067e0e2c01d86970d260312053c0070ab2152c01582a119ea122c2438511014e47bc061830b0e9a1d2c12e40c385423d041728f470cf23e5c19a87150d39029e5e880ab085e025683f92468107001c040876d13f2181c39982a119ea270403189ab012a029c05788f50186156400e80830a3e16fc08e812923de062419d4083800e0a8467a808323e200b47a0820f050219e432481fc8187001c47a82a119ea0c2c3a6874b16a2048411c80c3041e0cfc02a851e815f001c37485550cee0c3485c80af0e9d029e00380810eda27e439982a119ea0f6493586e9216a155429e90b904fa0e2c1c4907f0076130c223871f01b60afc1414095800e0a8467a80630eda095c45088f281031db400383070dd2020400382a119ea018c39986070eaa415c31180950bca103474180a701562ddc83f845b018b130425a40a785422bb404bc32b23dd020600382a10e72260431390ff01022bb2049c9ab0ec6286a031c007128249b2003c0071475017e1c6844f1195001e03091d711ba025c0298061018e26ac003806300be024c0aa80a7107a27044dd84130ec625444c685e7127226dc6c58a0f05de18aa053c0c700a6104c46e806113560dec1c689c11a461d8c3c48909120e21ec45889b71b1626ec06289390ca237d44a886a515dd024e03088dd1356024c1bd838d01be27044ce812f23564132049c061018e014c46e82a1107a27046c589ab133a1d8c2c3809905ca0bac18681ad0b021da44db405f91ba025c0538063000e018406382a10d7a03540e6809301be0bac42d8267061a1a4c2ae8739135e017c8a3903881bf23741bd838d1382348c520878a8127237404980d58712098a049c0c7000e055400d80970d7a2374053806300a60734049837b07160e3464b803b1382348c253878b088624241e0887b15dd024e150809305d5029e27b8dca8127237413180c7000e055400d8063012e01841508bd104ce07cc19d869301be292c39c805f0a720ec419b8e73228e1d2c2de4063800e237404b89ab054229742ff84f700c6029c4e085e50ec6024c70680d50d7a28a400382a114ba17fc46e809709ee018c05385e51382024c70680d50de2031c00d806105ca0bac31b90990e961dd43bb8a4b0916123482c40d58542402c31c8b7307f203cc02f833b02b20dac0b340a78bfe1bbc27a409391ba13dc0a28053018e26ac049830d12a2263449c897b0cc6247a049c2a1014e0b92031c5ff000e0e2c2c283da800f025c150800714ba17fc0318093061a03541c5838900761bc41a840d58bfe0a8417187770c5e0d3a049c097000e0a8452e80630ce217fc46e814500a6031c4d5855d0bda1d4c0498f0313821d8c3bb834f0d7a18bc77f8586812723740a289ab06f60e2c1c4838d05aa00ec4e08d230de23b9c6148f0c80c7031c338801f11ba13dc2ff814500a601844d582a10f421d243a389c11a4617943b180a705ce0b94317863106f60e2c585902d1c2a17b404981651dce241c42a806319b200b2031c02906d6133425a844b077615b403185950255029e2ff805f077603540538e070d31035604c87630bda30b42c3400791ba025c06389ab000e181c06a87a10e92270437f80df031302641bd84be81ab001c30286070e660184063868300a623744da87751eea03540c4809911ba26ac1bd838d05ae27043a9821b16f906263ba88dd018e001c39986070c0a014c03089b51eea035404c8595012e05144d582a104ce1a4c3cc89c11a4626344ce84970a5103563ba82a123de04743bb85bb06560cc453e82eb0d3a098c0e6400780c2031c32188dd012e05144d582a10e7213dc06a8f410e921dd42ca818906f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c4e0827700960df401f82fb016a24244878821106e1f24448839912a20d0c4aa8bb1031607440d68a87118e0a8c8f8405b9a4e1ba4484888712f5012e0038967002627041be8765007e005449c82fb009626dc325843100b626ec6c58277183a2424485890f1162234c3e4888b0e1e0e740878459092605743ee405b80c2024c2a782f88097001c4b3801313820df401f801512720bec0258d7112a20d140cb8b0504ee26ec030866b137e2b54516404b80b626ec01f80b5002a0a6402586a3137217fc21189f50d5e3ecc3d985b91f3e2a1c4a6869a809700544c1401380ba004c56987a50f42212a009c05d007e005449c82fb016a012c33f889d13762de44bd801300d206b40ea881f106a24e40038967112222d44a8406980ba012c33f89bb00de01a41f08e6123ad01be04c82e905ce12e488f86f9080501a64ce803f113a25ec00e801512720bec00389670a562214444888d106a208c3ff86691936062c0338b6100a322444a8404b933a26dc02e800712ce00444d5876b003a00fc00a8939016a192c2f88d3512a201444df8021009606b403481c500de1d4c3d282cb1a0101be2aa853112f501a614c88bb0e4a3d0202ec00712ce00444d5876b003a005449c803f016a263400b89bf0f421d443a9805d0aba19c44db8d3512a20a644e382610b05017600a898d002e26fc03089bb0f421d4c2a7805d014e02aa02ec98d002e26fc3d080612036475a025ca870166148200ec01d136e1cac01f801512720bec0038967009626ec13b865100ba27041be8d8b183a2424485890f1162234c3e4861f0c421c3c1cc839d0362124c23d80ad02ba280a02ec04b137600444d584d909a626744c680c515a5012e03089bf002e2634025801113561e9426c8ad31339012e03089bf002e263400e89b7002a24e4003896713822404374837d12f6195c049899d09b20fac4d58c5b020a26e200ec015000e259c00e805b0cfe240200ec9bb23ae0d3400a84cf000e259c02587a10039012e00a84cf000e259c06b801d8846240200ac1cf003a0c2c02e89c1009632dc037898d002e26fc03089bb000e259c3b289b7002a362c2f889ab183a134c484890f114e21ec45887eb0f9212c458b82950559012e025854b0af5017600e805d0616007401f80b5137e005c4c6854b15aa0ddc7598679056d0176030804f93761e8435187e713710076185804f00c226fc00b898d0042001c4b3834b0ebe19e44ce801d136e1d441bb87a512f627041f5837d1a4e401c09786b70d72242448385a516922104085840f1725013e4ce801d136e00fc05a800712ce26ec185804f002226ac3b584d90d6226fc3d08f450ea21d4c4bd855d0c8617c41f580511ae2024428c8be280a31e84856404f803a001c4b389c10eca0df48d689091162362c39d804f13561dec85a8718809f0074003896713821d941be91ad121222c441b89bb136e267401f80b50afa25ec85a881b1606086a00ec03f016a013c0288061003901460279203137e013c27e8d00803b19cc18589e5083e007405d878f1385013e00389671382013c4df80211a4e241c000806912a1013e0fa88ab01de018401f80b5003a19cc1858b62807f001c4b3891f018e01844dd803f1f7e014402e867307de1e844e0837d009e242460e84ef0d7a13c42ff81750d31013e063891f007e3efc02e85d5023201444ce83ef0f422634339831500c221ec8eb8bd70bfe165402789c1000e259c1be8673135604bc157821a80bb0144063891f007e3efc030800712ce26dc02e89c10eca0df46c58a072359014601f80c700c2247c00389670c2a012c74789b7002a26343d089ab13fe27042f884d31b16307448487eb03d235c201fc0c701a600fc0288011015d014601f8007255d00fe48f80d5112a007c0a4800712ce037c4e080c700c2247c06a889516f20c4c06989bb133a0a7c3b2897b154e0df4155898d02321a8c4dc85ff007e26ac08e887711022aa441f8a2110fe307443986b500661f5c35e8a031056201c8a182031cde327c39685f502121acc028411d8eda2f5c28381150d6a1acc44c403f9dce171c484857910f62d2435a85e30a0e1f5401f87ec81bf031c03080d50f42035c8eb40d581a6263400a89ab09a6001c4b3876b018e01844dd8939136e194448f831304ee22a43d085f113820df43618c1d0d4610c414c81e91212241c486899d1a4622c43f58855119a30cc26a87fb1bea40c414a847b0d6a026406e8e271ce2377c0ad814281a7031c48f817701a5020e0418d5c81a7247c063800712ce35243d08900818f031c48f89bf002e263421c8a00818f247c4df8017131a15640038967018e034c4a8826f0f4a212a069c53d0ab2001c069808b0d4e007c4aa905d0839031e00b8d491319017648f86190f42035444288af018e32047df805d0a321c6206ac7a1133a2ad40638c811f7e263408c8444818f1e8403086191369030e0038967002226ac3b5899d136e24e44a884d91a6902ae06180ab018b1e841a640c3802228ec057c7a1000e2062055c0930d0635f2053c3070f42183a051c3071201024e03089bf002e2634030809309ca26fc82b926c8127254400389670126240c5694093800e259c49683c1136e38f449c40838d86357a031c17b047d017e21b820080a711ac1d784870a3d001e00380530a6e) (ReplayFast.packedGroup 6 0x191c2f88e571a261f543e8803d0f72230404940bb8156029c03489bf15c62542055c0a7008e013c4db80690dbe1c240f880ab00a202ec04582bb120a3f14323834303161cf447388a52476165428f83c1154102ee00889ab0dbe029c0278047136e1c240558051039e01a43c080bb133a13644df891f0c8e17c45dd82ff1d42239c47688e511e221044598b450f922a5449b80c1018b170c2b3801113561364534879f12ce0dec1a58a21052a0c8c1cc84b3048239c2060c1f1002226ac696809906060b9c17281bb071a0e54076929b23de44ac16440bb80d226fc344899d123e191c2f88bbb09b20bfc56d88e711da2394513835f06ba21544598b4512ce1adc3e88a95126e344c4008869118200f4072809308aa15d2055c007137a00444d589b700d21e04344907b0e7a239c47688e511f2208c4598b450156267426c85c5137e167c2ce89390be20bf435c8ea100f61f544648093005e0a5401e8d1312cd024e1f680930ff500be3dc8da71bea00bc36d40ab937e41ec0f8806915b60d0c0558d132536279c16640aba0f6015639e870711cd014e076929b00a5013e02a804e80a7131c46f851c809f01440278047014e014a030cf6f04f1014e00889ab00c2014c4df83030156239c39e87411776197c17f8296815710ac03488f90e462bac2f8892312c101864df80af11ce079202ac04f0dbe29a40308d1e80a713942f4801106060a6467a919d0eaa47bc17282c9029e44aa027c007008e029c03486df002226ac0278039006a084c8f480ab0f3e170c05d8215166a1a6c34e83430e6a1814225846b1d7200ac53b80d900aa0694029912f08560bb42b9889310621f0c47f81810ee2276a05dc0070156011c0538069002202ec0608429123e26f44df896705fe41ec51340c1800e01a4060895912b6251c83d8d2b144d030600380c305a623f441b87c3018a03044b740c5a0f64532061c00713b625c46a789428177029c02380bb000e26f44df89671272254483d81388177001c05380110856165402780390dbe00d48f48213008e0a6467a84c70eaa152428f868506f102ae1c9804f8dbe347c3cf804f0972001c02386df07f612a425186850d3a1c7c1188930809f1b7c68f8a69009e347c36f879f008e029c00884b90176151c16b82dd015610ac7eb860703d502ee36f873313ea189c34c820d094224c2055c0a900a2259c83d80c2809f001c36f8d1f0f3e1e5c02380a700221c5c34280ab0c0e344c34d8f13030a05fc25c8fbb085602ec05482d71f8e013a061c069236e289c4df40bb80221e7c25c8fbb0856190c034854505ce303402782ed131a01443e08067059a0d0c91d40ab800e1a1468f879f13ea361414e803b096a11948ce40478dbe02ac78280471a3e29a2023c0510176029c02389be8177001c0558f050dbe344c08085ff014e00443278b6f0cda343c07a83f914e60ebc06d8a3f01061e7c3478a770906283421e814b03c2077c3ca82370abe33f466540478dbe02ac68985ff00da040422580a700d200444d580b30c861cf447388e510aa2d141508a6914c2170c1a18adb085626742cf859d0f2a1364696897b12a21ae42bb804707c6395c50c40b382ea18e2055c1010dbe17fc34d80a7002202ac6db817f0056036c69b86430cde014439e88e711f202cc14c879508561aec4df40b3906a4714057c9670a5a2542055c007020217fc0538b6f1cc23b0431683b50952190c20489bd01561cf447388f9106a02bc4b3893911b62542057c01103e23f5c2158aeb12c2257c60680a2815700444d58971130a250c7a788e7156a20d41c8889112b607c47eb40a797821e8c3ba80a711361b7c008812906e208e411a84210d3618145c0869c814f1e8c44d86df167e1ddc3ba8e6f0f32121c82140a38cbe21e202cc0591e75024e12886da812300444d5899d09b226dc5c9897a810728fc314406980d215bc18f406d80da1a6a037c0070f5e3c0a034c011137e1d644e04061842a0e248c2405d8dca113202dc5030a0a01cc73f40599a8e12344828fc51bca3a0c82e404f809e01443a082f30d19014600389bc809f239c47c82f48097194c17282eb05da06b4646403f89ca3104150802123de4784079803b07120bac0e585eb1d461502010c2a1030643fc175401d8fee12ca00bc0111355005613d8a3480271cd40c9400780260c1c00a800712ce240400a803f003a267400b89bb12720bec00889ab09b2001c4b3876b12a20d146b88277032e1a8c3588b05137226fc1bd87a11e0634d44db401d802e26ec1a68021002a007400b89bb1272001c4b38951136e020c02789c08043005400e89511272005c4dd800712ce008442689c08043244c09b401d860e004a00bc013002a001c4b38061137e005c4c6801d014642bc1998092803b004c1838061137e005c4c68021003a242402590af002a030c33581b28097001c8ee8966803b001c4b38013002a24e441b830700a1004e00a800712ce007400989c10096267402c89bb00c226fc4808017004206e44c6805b136d016600989c100962674003896706fa1d9401f801512720bec13b805d10e62bf443f87dd00b2213c4ee40598096004c4e0800712ce1d941be805d0f1200844df8d23002a24e435189b90e1246b42ff85c3007e02d441b889112a2381402c405d802a179c49c800712ce)) (q (ReplayFast.packedGroup 6 0x1d41788d9717de3c241f887d0856f43b4586866f03860cf4058894d11a2064c8ce42a7847a08dc01d425f85320c1421482651f9602a4648897c848719b4153410f8c020abc8ce810e843b054407f421382b64a5c135420d97f2318c825826883a72fe42428dd1203e09a47748d19023631da0e6cc410c06180403f41b98aae23a20dbc60324c105fe62086030c02099c42f873104d1055e62089ad0c0604bc300823704ce055a0b3c4e51882150c8ce83b3163a10fc00d4129854213944f880a913d63102057c99d24da02bc06b89bf224e26344288bc1147a04a473d87a30b2a170c740801709b21cf4182829911ce239455a8b45179214a40338099177e0b9c06681db09d5035e32389b6815f49b405786470c262724490912710a20bfc4fd898e815f49b405780d585fe247a057c91f0e7a23c43e488e5168a23b445988e710aa005c26c8937136e397c4df89b9224e28f44288bc10d5a26342e1859506861f1c2b6824300e606da013c06d01aa254401380af23ae03061c990df006a00e414c80170dee47a410987390c0a46744c582eb04be3d0c34e82790052121c07f877d058647ba013c0d500da254401380afa29603043f340278012475a00ac5950ee60872004cd1f0532005c3f3800909ca33d46e58755233a47bc1628547029e12e41c68791095203fc013850c80131f9c14c8017015e1bd451a87911df2087c05882e5060613ac0e687ab001a181c0bf869f04f200a40b38009002902be68f82990f3e29a425c80af0e66189c4fa86991e26083422d802d240a3ba2057c79f097229a414c8dcb0e7218148ce85470a820fec25480af12ba14340dc8cfd108d035600e926d053a26fa036c95101ae0adc25c839301aa26ec0368a22817f12e437c8913017d035614087a303a62cfc14140d381aa1a8c06942b781ae01b442291d6855f180c3008299060a43048628012825b244c729879f206e04b401d40d7a31a01b64a886ef0bfe00740328c07071a01b457a80c080cb17fc377869b0202007414c801701ae030439c809d07760abc25c806504f2109c94a42af8bfe1bbc34d8101053212ac870845b144a41047748795004e1f2a156c76705510a9e1ff8bc5145d0a964a4817514e6292c471429d8f461fbc51e42438bf2090c3674297a01e00ea144c66d05320a2417382e3037a180405288108513180c0e488d8850f007493642858cde070c31e42659f96099421441e98b8e07a203dc75d00f500be397802e80db344c03642818f460a920dec2d7037909f62b285ea80131594004400b8aca002a13dc56508dd09e62b2846a81ff159407f426f8aca1792135c591135509a62c689aa84cf47844d542638b5626aa130c5af135509762d989aa81e303c44d540f781ee26aa12bc57f135509562d689aa848311744d5423f8b6226aa11ec5db135508e623389aa846f175c4d5423188d226aa101c461135507e651b89aa83eb13b44d541eb89ce26aa018c599006107a626c8496805f1ca401741e58ec225920f0c4130511077e168929283ab1d8c2ad41d38f4610820e2c565072107063b1826a802300443fc41bd85ba154a04ec9130139051e88f814683730c1451541b38ec60efa015c02b06c50636182818c83630a9c29941a78c0a10020d2c67513a5064e30090f8830b0a844f6417b8a921b020bbc3030639033e33d80ce82970c240a541758b6a3912038c2a700e105ae30181bc818b2c840624165a0f203120aed04700d1052e054826913ea052a0a1c0190cea050a0adc58b135505562c789aa8297070c86282e90e6a447c20290f913ee151a0a4c2f312a105162c989aa8287070c07e897703f23b6c65441398a8e128c5ba840a825f1cd430181cb0c0204ba09bc7650f1104be8ce82ea800f001c32a412b800e1f12090c007038103ae00380ea823b001c348410f800e1a52085c00702d504260038478820b001c4d240f9800e452207ac0070dc503be003916481bf001c18b40db800e1eb206ac007139d034e00389d4818f001c3d440c5800e276a060c0070f5d02ee0038560815f001c2b140ab800e323a053c0070d0d02460038680809f001c342404d800e2782023c5ff1ee500760038689014e011c027801d137a1e041058011085601a44d589bf131a26744db8647177617c456d8f891d42239c47688e506960d7c1ae83c7079a21544598b450fa22a54400886908aa00be2b685750276013200ec047009e029c034801113561e043448709015600341d0860509d20144057899d09b226fc2cf859d136e191c2f88bbb1d42239c47688e5051623e441188b3168a171400e893905fa1ae403d87d5119200bc148879512a1007636f80a7008e013c05580510742181427490e70d32112c0578011076a26fc4d589b7177623c43e488e5168a23b445988e710aa2104323899d09b201a42f88ea1051616742cf800d039e007405d891f05fe02442bb8dd30f2a254435c828f143102465a28011133a26ac48f8937039e171403480c4803b00444d589b7133a2d142e284d900d202444bd85c907d6007205dc67b01f102be4df806915c602bc60b8952815f01a45dd8c1711ce23e45c789508157001c4de80ab002226ac0538047009e26dc03486df0e122eec47388ed11ca22cc5a280bb133a17144a889bf002226ac26c87810d12167c2ce80af0d72) (q (ReplayFast.packedGroup 6 0x2394478820d11662d143e4803519ea03040328733099e422c0d08240806b00d401b42a382420694026420d80a200241a18e6f0b6a00dc89389bb01660f5c14c88f10f9235ac5118cf501821ccc49c81a186060cca0b7c16f102502ce0048037224e005c73785b5068601440a3810b01761d1437588ed11ca23c44598b450f920684053820d23ae17a430380b3099e422c120c9b7028217142f8891f13763ddc64484f2841b26ec6b5893883430c0c151403783420024737803706ce01440a3874111ca2aa40ba808483430024737803707ae16d41b38051028e07ac28f82130406090494d925b0e8208cc4728aa9137245544e04037801206841068037028e0144737874108e20d9c1a18233059900de272829906de0d9c6e58cf50eaa1ce48ce803723dd0b36168815f91ca23c455487c907320e6c4dc89c103661e243c3891f049a057c123c6ad0fa1083600483671cde0db414c831f03420834168814700a21d04291834303e208ce97589c0841b139439c85b50406181c67a815b233a08f4153833724224a7a0f8c8e511e22aa43e48399073627043c4878715fa3b7412385d283430024737836700a2051c05d807d0e8204264728aa9010b0b5c4e0407d8b6a07ac00d83750a3500ae4ec837d12d9006e0f5820d0a35002648e808500561df464a85b500fa0a6425e8a5d0036068489380090e7202441b18233059a07c4084850f088d07c67b884a903e10b362648ff503e31bd434e41a1828e01443be8085053201f452e8c95097a06044728aa911ce21544fe85b704aa16540158377133a270426c87630b8e0bc42b686bd08961a741198362810b00d448e802b010a1df412a8c9500fa0c542a4851d07a607c416681a1233a2a2c2a091ef07f6054413e43158efa09542ca8051028e27043a08393137217cc3b188e711ca2154554834d05e226743c184d90ae21fa418d896685e33c744ce421d84d62fe41344085828e0144015808d043a05d401684bd0efa145400d82f1062a06044728aa905321394042873885e3152417880911c110c564cd852e85e3152427283ff05e2266c33a8314862349e44dc421d80a2051c3be8255138208743a088e515520b5a10ec05100561df42ca8255192a12f44e085b500fa1454288801b0622051c038929b07261d14321821d20f50e4e47388e510aa2aa44ce839189b21d8c1a685c706f615c406c8afa86230a6470488c301210b5e975834c843b1b1418e84c304f508360f58213041a145a07fd0ff194d00ae48e802a80a71ca43978574805703fc015877d13fa0a640048cf50176014a07fc91d005642b43be80db192a27f403e85b704aa0b5c1888299059a1e5467a8233233a47bc0228037843a03fc2a38037008d011614c85dd030a011419b4311992a01f42da80bb0a3a3d646e892511e4a2eb216bc02b0efa27f403e8910805700ac01ad12723ad00ae48e877d192a014414c84bd18fe00ac1e08515059a062c1ca402b828e1df40288c95097a31fc3a288e515520a64111807d0b6e095416b851d059a02ec0c581a107223104015803506220e821c8c8f10f9223945548c7f05a226e44e0891f1272259c1ca81b306fa307423f8afd07a20d246ab431185320b340d08c410056419c01a860125ee0dec1c48dab0a8e170c4dc831113810b5e02881470efa325425e8c7f0e8a2394554807d00ce0ec41c8899b010b02144dc89c10cb64bac62440858a220a6403e85b704aa01c4042929b058e0ee455b854322460b5c0058afa8723051c3be8051192a12f463f874500fa0954620839105a20e4c4e04391872227021d8c14700a231fc3a288ed116623141d7c65b0e310ea64bd8a33136d0e860058608872b45744dc439391ca2aa41c992eb0f110e4e4728aa9036623bc3fe88ed10ce1c242e1897b0b9626e448f8967183a1af432d86d3157224e42c48c4b082d0e46028814702161d144728aa912ce1e7460e437986f226844d18f7b12c50de62e38ee71a4e486c55d896c869b3b9c4ce40c18eaa147a04ec08b0699002614c809d018200221bbc2990a9233d43aa8825233a0fec01f91ef043a15021bac203042502ce08086ef01650d8e67a875505990d464a48a1314e6347c8948ab0866f41fc34e414780a2051c06a42a38b6a02ec15186ea828f0cdc2da829905da1a9c045891d06a20ca40cf851f07aa43048f7808f019a076c0a3435180a20d3e17e8938843707ac8458e1905ce0b8c04c837b1a5a086c4168f51130d0d361eb8632866f014414c82ed1cde247416482c7011a00b40d191b683db1c6c39081ed009d0cce14c873906531394076881d054706ec151431f81b642b20a0c1411f1508660168c950432146a18ec3d3096d0c5e11c815a862b142c29f43138e6a181c30289b0861b080c34f430b860e344c1334307846221c217ac5ff0de20bd217dc699040600b217cc20302b50bd611c869885e703c413542f18a920b7c6a383ff182a006c220848b094a1322170cca70dd90b769908bb705c90b5606c833e8257447c095931c85a7447c8ce84251a3e151a125cad125f635e2096c0bf0259017e125805e859713946b642c588e236540ff8a4b0671018e3d18a3d0752301a01ac03500c61772161c3671e862bd459d82c9059a0c0c3d942bf940621ac3b085f30ef22e7c00283a7177a189432587ba8577) (ReplayFast.packedGroup 6 0xb7c00f851a806b002c00481490e8223945548035008d012e12a83df01b6012c3be404784aa396c3c4878506f61af4023865b1b16238c025c0c11495011e150908702fd00d612a80090efa0da452583d708a5002e004800b006a270402881eb09ca03b40a4908b0e8223945548b4505e20d3466986bd25fe0f841f58bc725e900d64e08051001613940768e1903d61d8c00481490e8223b445988e5155238741a6837b21162d147768099194e0eba005c9c10016014200dc1c30095002e004800b0036052401a804680e30bdc39c403582921d8c6b8896712a208cc02f83450e7e239c47288f110822aa43e483210dfa0e6c071856b1e5e36ec5d0401b80a200240a4801b0016095401a85c3008d012e2ff81932465011e4b3805f09b9002e00589c08073093c07540219882180c03f400b80a2002c1ef80db00421d8c00d85230012052401c854d008e012c321864703ee1b742198a0880bf197c4bd404b87be1cfc61a88e50d7a2aa4689878902260dec3b988d6808f153488c40398012052400580210ec6006c3a088e5155200e43c487851c3a0dec35e88e3149611c40698a3f007a05243a088e515521d8c3c4837b03b223bc3fe88e7106a148c4bd8951123e06cc32f8c41210e02042f789b705d6313c0ea81ad0fc22e8c3f983e901420a3c4f987b6807300240a4874111ca2aa4476886711ce20d400583df01b61c2401087630036170c4bd85cb0b9a254448f865f0542310484380810bde181430389b70a8e22f41f080471f2a105c5d186e10d3a1eec0258335113e3c22005c0510012052454f801b0072153400580210ec61e241bd8c411af227c4094913c8073002c004814900421d8c00d874111ca2aa43c4878506f6196c3ce8039054231044d6860310be18040a892f700760b9414280de801700240a480210036170c4bd865f0e7e2394554805f192a16dc03889b90542310403f865b0c1231241dc837b0a8e39a4058800a80ff31044d6860107120e2c8ce90e880bf170c00d8d77004225ec32f800912a226e40a4873f11ce1ab445b88350be617342e585c30ec60c6400d891f00fe147c1e08f6d0d5606443be834320c6057c3c1837f00be280c3bc84510f6901fe0a4873f11ca2aa447688b311ce20d44dc89510ec6019c78482a100fe196c4db8c49176a22f41bd80070f7501fe62089ad109244042a340219382006c0048255006a08f4153807f0042014203fc25507be085406d8337007f080c84d40218ade002400d8255006a08dc010851b0a3e14d46e882f3149200fa010c01b04aa0084165877d14960f5403f81b7049500860048255006a170c0a4874111ca2aa43c4837b054e08dc6f6821d04d6145c29a82a11882055c88b8021077a04aa01cc65b025e310201ac03504d2056c2a68ded1ba2047200dc9c100a2006c01c800902921d044728aa9006f08cc1a6401b806e006c4e0403784aa00e404280090eea1df4649808f06e231dc11a823b006e147c28b8213017608c406480cb00fe181c34d871103fa4aba00dc05100720954042800902921d0447388e5114a2aa400d851f0782374410e815b02a2170c1b2877f03be12bc22689010d7e400c63f8616803700240a482550036144c12a895112ce0a3447b40399382014401c8255192a0da42ca800902922a7c1a6837b0ec60bc43c1874111ce21544ce84d90ae203645294039810a002401c877d14960dac02880c104de27040a4874111ca2aa4060834d05e20dec35e8d1301a628fc066851b0a3e02ec6e8848919324a8c10a8331081a47bc25a8296819b344c03f80cc81a718143c640cd8176047c6f68fad1c6e145c0ac8dd1091232649518215081a491a060c20304d6022618580f720fd00e602889c1001205243a088e5155223b4459808904de0bc41a686bd06f600e428d851f017637443be8a4b07aa12241d782a11882180c40490c105d6072c31a924680730024066800902921d044728aa901120d341bd82f10d7a23b445980bb1bda145c150833b06d63f2471b885f007247dc12d83ae81130214044877d1496030428d851f0176374410e8a490912056c195832f01ee099c72a87310efe2f1c0698915009e1c7a069c30917a5030600480c1019b05243a088ed116607341d740c1817637b410e8516811303c410e851f0a2e022405d40858012270406d80c101de095464a80850eee08d4028876302922a7c178834d0d7a1e0c34d85ff0f4d021606981490109030606d83de81670c240a1408f824a046c28f8dd104d5021654f837880fb06e484d40379ba23d6434f403583d637640ad401f9bda0872004c14700a200241a183671cde16d401a808b013a3cec00f912702161d1447388a50d4e062c01b908b182e147c2f78cbe806f005c26c810b0e8a23c43e488ed1166239c45288e51cbe259c4bd89bb07861a8c51089b900ca26dc38c85f10266245c14a87b4803f002473785b500a200d479d836d06ce051c3a088e51552007c85680db010a00da00fc14700a2002473785b5006a3cec3a08367021200d418286a7001239bc2da8f3b013a022c1b7836703d60c7c03e851f03a608740ad808f1ff61cc464880cd05d2076c00f40378b6a07ac101815b04d61cc40a8907f219500d61558037004e002401b9127002e0a6473785b506ce0d0c028814701660f5c151874511da)))) (q (q (ReplayFast.packedGroup 6 0xf2c1e3811907e6255c709893905fa01fa089c9bb13c626da088c7770eea08fc73741098012263201cc141070e094c01c40038fc2280c42a88350ec6395c32389f3074612cc001800a81ff0a4473f8f8f0c2d001e054800681fb191c4cf40ef81da024412340ed89a6166c8e140eb82e225aa056c4d30e86239455481b311ce2ad4048874311ca28845548afd0f0e23c43e485f30da63aac75087e114060a543dc80ad078e0e6495c822b0fa103763238aaa819b19bc0b140b7868a20ca025c6c70e8223945a285c50c9a23c43e488ed1046239c55a827701ba012c3ee880b019a0d1c1cf822d02c2075c3f880b70c3a2f72066c0cd0fa103a674f84ba8197193406540e38ec606cc72188730f7503861ff8f0c81371acc04d40dd86920e7c08681110f8d012e09e804b073903662ff8675038603f446c407f8b9e1b2c3ee87830e7a23c43e488e7156a01fa069d03f05f5033623f848117ad032e3a088ed11661fec4728aa91e16239c41a8ab509a210b44398a030fc2002c75085fd0f6a1c9c26b8481119d03261e38a04817f1acc35a82cf05761cbc5c840bd86f6007e14d801e814302847ce40bb86ce210a050c3eb147101c61e584d11eae01c204dc2710d6a12ec387403f8de61bc401d80f7007e0552048c4d31b1902160e180a6810743b4586815302f901f63b2807c80ff3a7422c407d87962bf4439866509a221fc038d2b912fd012e2e481311c65007e21482c28037101c29d80fe801b211425c84c304b1002e147887c8013014400680090292007c0058951002e006c344801d009a1cfc47887c911da22cc4738841106a35c472f8967136e26ec4f9834511222e642f885fb191227bc0c884e109be1ed4414881725aa06d4070894f2269006e63280171ae226dc323873f11ce11244ce829d23ad0036005800d0012052400f803d0e82239c41a85ff0dde254400b801b099e136452e807112c60b0411040478386398200dc5ff0dde00744a880171ae2397c4b389bb068a27a46e488e711da24e441a88411cae215c43381c3162a27cc2fa8e610cea25ec02384e50035011e1f08e2f07921a8406e8324801b002c006803d89ca00d60968913017e447c3cf840503dd003600f82d1001205243a088e7006a00343019233099e35c46a6403581da00240a4874111ce20d400f800b12a2005c01a87a3147a0a0457286e5097212bc16d88fb007a08844b1403d82921d0447382d109b200de6b88856806b456400481490e82239400f800b12a2005c26c80351ae20ab44dc403592da02f44e6401f806a00dc00f80ed09ca1cdc399800b007a085c006909500120e34689822903e628d437a8a4b029a10441eb8c5905d60b947fa81bb01be02446ac403d842e3f7201bc051003e03b401a800b212a042c004814921161cfc47688b3042e214c1d44035801642548eb401f8016007c01a81750a9225245258a73006e0f7c1528d890f1e28d429f83f7010500de0ba8a4b1292152484a8017043209ec1a88a3f07a60fdc1b94035807a007c01a8c4104960ee4568403580164254004801f23ae0e3462082a11b12020467a8d5305d6037c0df82d31a3e0844534401f80a2007c005800912a20524023874111ca2d1447688b311ce215484a80171cbe26744dd865909b234b42938e57013200dc4db85f10b8a0fb4224828b071a1ce417581ad03064a0489a803519b61b1c322809b123d011e0048149003e002c84a89bb0b861d0447887c911da22cc4738951002e397c4ce86590b92136472b8047136e17c4224829114d21af43fd8b1b0f6203a4644835908b1011e4ce85c3008e0a2c52e8a22808f005c26c8e5f08920aa42f789b924c244c418e846514e5007e028800b212a011c00b899d12f626ec26c81e1003e26da023c5c300120524005909502161cfc47688b3007a21d438c403d801600de84a89bb003f421c511400b9382002c2098009003e01440f587631c3203b439b8149211600f43a0890111ca2aa45a287891a5a0dec0dd8efe803f0144004800b003e00dc023804b02920d044b3404b8ec605242e18c151ae2259c4a88233136e191c2f8873f11ce210442b856b1be500de0048149003e1d044728aa9006e011e72d800902921d04473801f11ca2aa44208255008e08cc3c440478b8625444b3826906fa2d9200fc9c10012002c2098319003e3864028803d83d61d8c0768169099e0524845874111ce239442a8aa9168a2be40ec87890f0a23ac6698d2d14061f8400187b510c601241f9861b10ad007e4e0801f00a100d61ef8595192a1dcc2b8820f05a9007e01a801f00120524005803d008e24243e1873f13d22ecc32389bb127226dc0b5852f127a2a5a023c5c302ea292c2a487630f121e141bd82a118820ce466f818704fa089c1fd84a5041e2b440b3879c807b002c01a81751496152400f8009029230544db86470e7e23b4459803d07be036c10c820f008e41fc38887130bba05ec51f4047841e05d4816869d0c0a3eec13c403d936e191c98589b8806b007c00481490016104c3a088e711ca2aa401a834c8007000c1d38d2e806b1d8c55482f104a61e0c5a28855133a25440d984d919a6395c57c87e110c600d484389b70be203a201ac3e104a61af418c89b90cb618fc6208bc707e6180401e84511a5d007e005800904aa012c03e80350a92) (q (ReplayFast.packedGroup 6 0x20d42e185cb0b8e267401089b7117a070450183a30fa1008636e87e50041007e02889c1002a002401f8007003e0bf44c684d305fe0bb449c891f0cfa06344db86470be22eec47388e507ba2d141e081190cf600640ee84c5133a2654221401f801200543a088e7156a00fc003898d09a6239455481b311e21f2442087630122007c4b38233026e3074510834d15fa00a42818119078e039c4db86470be222f43f18ea0805316542cd85670efa0d0c1cc8323049a089200fc01509a61d0414c803f000e0d9c59485950f82019c1648ecb06061ecc1c98049095a189c022401580a2270401f800700ea08cc0848009007e001c03a896700ee26dc3238e5b177645b447388e5106a21045548c1d002a052405b8950802b2eec4728aa9183a1af4183911f0c8e396c8b685c3022200a412e823f0ee600b400a82ed05fa0b1c0d18938802b08fc12e802d0ee6396c5dd88e5155222f447887c911de1ff447688b311ce210455a88a50c8e45b42f88f6f002a3a8483a829f1d62007c09d8135027e247c193839d017207fc136903509fd005614a8293002900a6774802900fe1ccc06940158e5e165400a805b060a247a03bc6dd0bfe19f434c89010406108c12b8ee880eb022403a823f0406030462c81f880eb10bc1508a4b0e020cec19f81f90716083c01d802d04720974179400b89a62ad40054007800e0142024c3670309001e00389c08037136c3568ab50be6067400d401f83ea026c13282a68037350c42b82911cfe141c159915c800f001c4dc400b90aa141402b8e38800f17cc00f8009007e001c00d876300922f9c2698bb304fe24e448f800b12121fac14581c301560c24173818905c5002e2f9878503b21af436880ab001501265d9804912662f9c7a7891912ea0c240e187410512052200fc01b000e26e44728aa903c626dc084876311ca2aa43c286d103b207942f9878906f61af44738ab50012002c119801f01de254200dc01b04fe001c00d832d11c901264c88209131d006e003803f1cb6006c04287848037001c4dc85f31cb61af436886d3001607d4052916d06f6055c119400b801200fc14f899d00ee396c004898d007e239c472885715522d141458d2710fe1e246ce8e1312ce0dec04c804907c20b9404f844d016a0b0c06f40078012002c3b185cb0b8e17344dc898d133a134c00d89b70cb6191c13f88e711da23942ef88b315520a2c8cb8ef3062222f40d6817306f61eec175801f000d006e00585c7133a00244dc87630b8600fc05180ab11ca2aa460e878712ce0dec03a89f50392006c65380b121f502ae5f38bb30156247a051c5c7133a17342e186bd0f063aac4c680a50e7a028c17e80d50157052c49c40a58cc2017c49c81c321ad028e4738ab50122134c3b180ad0d5a259c3e887cd0b36132c48f409b9f9602a40d68fb50a8d01d60108966801700244dc800b0a4601d44db864701ba0dec119838106fe007c2e981490936345c39f40758016396c004898d00ea05244a8874111ce239441a88411552026c4b38233016e307204dc1f50b86008203ac1f50b86496c14c810f0e71002e4dc85f31cb6002414f899d0b9e174400589b70cb6191c5dd87f51d42239c47688e5116e22cc55491971de6307445e81731c9a0afc41386ad0401002e4ce85f31cb600244c6800b00ea05246b8907480eb002c1198e5b007e01d43c3808592121f0c03bcbb30e7a1d0449c805f05da029203ac99d0ba200244c6803f0d7a3aac03a80ab09b6239c4788ab50f923a7203ac2ff05fa247c49c82af1571002e4ce85d10b9e002414f85f31cb626343b68077022205244a880ab20ea239c47288f105160a3c55a8835116e2aa43e4800b051e17442e786d31d561e0c3f0880b00e901de4ce85d10b9e002414f85f31cb626343b68085013605244a880ab20ea239c472828b051e2ad441a88b71552002e3c3837b06fe0b143eb87e10fba225c005847d078e01dc2d381268137002414f8e5b131a0a6c1b3809b11ce239455a885715521e1c1bd82c316520c1400a4085933a17442e78009053e17cc72d898d0da63aac3c187e1101602140a48951015641d447388f1051e2ad441a87c900eb11f474e807505620d4a042c367010a213c3e1809b97661cf449c86430f2502161b3899d00120a7c2f9898d007e136c5948595014625ec33680850cc21e4c49c40858e7a3a844738ab51d3a0bb400a407f847e0be201fc0510012270401f807f0292013439f88e711ca2aa447688b3131a26ec72d89b71b162544439819d0be244d455686d50f0a032c1c085d312fe038c03b82ee80ff036c8eb811102ba00fc4e080091b16044c4728aa905e230743c380bd12cd01c63218b15024100fe4e08e5b137600244c691d70cb2021447388ed11ca2ad441a88d3155201fc3c3878506f608cc2e1803f0176254405f891f05b202a44fa801b05c100fe72d8aa90f0e0dec1508cdb0f0a170c1c088730cb217fc4ce82f100e210b404d810305f600b411f803e810b2f9c0918bb3123e02cc49c407f8d7a26ec32c800923ae270403f80e10232048c4bd88ed10ce1c2c20a83e11e1a02145a940e18cb217fc0708957035a072449c89f505fa09dc5d988ed104607440cb842312a101fe36586c90d7a196472d898d0bfe186414f899d0e7a21fc47287bf0fba2d1443284592572) (ReplayFast.packedGroup 6 0x25c201ac6b915e5000600189bf1402000c01a8003109600044db89c112a2000c4df870900b60034323873f11ce20d41b08add0066065c026405b8c8e1cfc35c88e5155223b445987c300520e042ec4057854e014e11c81448097098c060403f839e00ce00686470e7e239455488ed116600fc35b86b911e21f240198edd070237c40fd80608067003432385f10daa00fc014803306be20bc3ad8adc808f0034323873f11ca2aa447688b3007a0d54518403d801a1ae432385f10daa1adc4478d551df5008e006873f11ca2aa40e087d106be28c2005c00d0e5e0a544758e710f7e280c669886f0f6a115c1d5400180461ac401189e911da208c38480010096000c005914b020217fc3778957008e00f4717404b80061c244a8894319921a8c4e885ff0dde012c1f281ad1cc218ec05383fd14e601ba011c02300020a1c4dd40238002000c01a89d6800300043588044800326ec000888300890006001800d0002254400584f900a604844eb893f0e7e065c1ad88e715ba1ae435b88350045014e00180c7008a49b42ff86dd0d361a6407d866d202234840b1404b8006030a011c04d0b49000600180230002277c44189d880031d04022802312a2239c47287c311f200045548b451106003435c891b12da37dc0d98d010d6e0dec1bf8f050f6e280c0e182a10922172c175803b0f0a02c424e816c808300345a28aa909b2171c78e8af911d6076436c40239382254401180410087198449c4041801a1adc35c873f11ce239447887c311f220d442a800115521f2448d87d90f6e1f44417880d10020d6c6fb81b306f60dfc50184910b9630d424c8041125e09141508161016a392406f80e505ba15dc26c8934808300340cb8bdf056a015c39785768047000c4a8800b09f2275c0b2894319921cfc06188e711da23c418c88a5106a215441187c90046012c0214023801a008c23f848108ea185c7a4872b0bee17d47548575100a01043dc404b8006250c0b282230d5a3dbc13981ab13a20dec0d680950bfe1b747868cd101e9010e006873f11ca2aa40d988f10f92239c42a8835114a012c02d83591e522f7c15a86170086041c086872f051e014c1cd8571074a0dfc2e58a0480b700340d988bf0fa23aac45c81e48097012c026c115022e0af2025cdd70b51006e0068b45155213647738f1d11d60f9c12986d88017000c00d800b01f1012600684e28017000c0058997003632aa005c149008a006c024800b0cb226ea024c003201100a6006841a803701444c6814900362544022805f00171d044738ab5106a1ae4014872d0015006e0a4898d0006006c01ac01d2319006e3a088e7106a2ad44a8801b008a1ae401a800b01ae00a200dc00d0e82239c41a8ab512a2011435c926d01ce006c00590751339006e006874111ce2ad447c82750d721cbc14782911cfe006c2834045800626fa014c00d00521d0201ac74111ce1cb439780d70069002e39585f70bea1064005401b941e090c4e0801b133900fe00686d7102900de5de8bb51de6093c7384035801a229455a88f9033a215c35c827501fd00a6473819d001a1ae446a86b70fa2350c75082911cfe3aec7b6401180221cf200fcf6d045a05ba00dc01b003e16640f44021801a1d044728b45155223ac386401f8dba17fc00d89951a1d005617a83070812447c5e3801480371b742ff866d1a1e18b41fc81c9223e00560fc8a5c802301e4473400d800601a2004c1f5054e0c5c13480f70075001e2698cdc800701440848007029200243a088e70006254400b800d0006001c00b84d3003a0a74632806305a200da006c04d09a60042004c1090012000c003814912a2005c00a87a3003a1b941408c071cbe003463f874311ce2ad40768c7f0e86239c41a80eb003613ea00ac0150292254400f86ef0bfe01c44a88017029200464dd86b51cbe1d044738ab501da22940088e571d420a4473f87d2803f005c4dd86590e82239c55a80ed1cbe006c4dc40158f02133c01a820a80231cb43a088e7106a2ad404889f31cae17d4005c1af0572182c308400780a20424001801f0022007400388e711da22cc47282ab137619640138003002e134c72f800b12ce288400e89bb156a140c1e3850501222d1442a8689133a00544db85f1152a112481182950f7221b422a8575020e116200fc0030556009c0018011003a005c08489bb0cb2001c005896709a6397c4728a21168a23b4459886711a6239c55a88a50b2e166c155899d002a26dc2f880a1152a112414a801f05da249c22c401f8be2196449d86170d6a03a4409804b0ccd0056001800b00c9004600191d7053a0aac03680ae80170a64001800906ce0e3400882c2800f048c151873c800701444e08009003e005401f80070eda1d8c0a4874111ca2aa44738835156a26344a881b309a6395c07680031b4a14142818e7f04920f1c4f98b990f7235c440280210015000e4a8876302921d044728aa911ce2104001837d1be6159c6934003931a05243a088e7156a02444a880ed09a6239455481b30ec623c43e488ed116620d4452870912ce00840ec8789005226dc72181d50f6e000c0cc83570a021542014c8e515521e140ec88ed10ce1a2438486190db210b424a899d01ce25ea010c98d02921d044738ab50122254407684d30ec6395c4728aa9036623c43e488ed1166))) (q (ReplayFast.packedGroup 6 0x14e3aa80008093468400040479d060002014c08d0001009e164800080470a6c000402186060002008c011008900564c781b30051004e83d85990b3a24cc023898f0d72030c0114011802a02d40098c7f0042009c008403d819a49b2013c015002600040458c7f00060a6c18286a7123a22ec3d9834302f202f410d859524da147c6e8846c8043005400989c118fe0082009c9c1002a009c009402986be00a2013c001000600f4024866d055e009a024c0b520f6004201ec001060a000c14d808b0d4e247445d83431d0605e404e82890b2a41ec05e4013802a000400183050042190c83d8013004f203c1c5821e804349b4001800b003207e200ac045009201d400a80b5004e0084008c0111319008600080270006008414d881d0d4e247401e8e8300b21cf447681ed11661af438c4049800200540438413016a000c01081dd131a004403c80fd110a241c0768007069a0bc42e380c51682094c323838e802b0054022402180020c3c3378cef161a0abc0de40198002022400c4015802a2704010926c804f000418780030536190c1028cef03860abc7314021800619f4102800b03f20036000819f0361002e0018089085e002c0064019842e1c04303830d1d050056000867b00320324067817703f2005401086470ead008603a926d0002000c044802115f60e2c01d907f01a10086000800306863a0c26280030112080c060871b028a165435e85c30e0500564e0800b24da0036000800301122bec1bd838b01ba00ec2e180528017000400183431d0602f493685950181000e00180271401000e001800d05fe01c2001c0210016005c024805b002a048c4738ab51402000a00ac00100920a6440e86a7123a00f404f80bf020a3d6400a405b8092002c00b801d00b60174102873d11ce2ad4936800280bb071c000405b8002002c00e804905322074353891d007a027c05f810507b20eb402e80ae8093028c000800b009206940484055803a031a013c2870017003402a800b004e0bf470f400b801a002c02a804d85fe02da005c00100aa002c157814b0166070c8768b0d02160dec19e894d0c8210248fb83b700b61cf44728aa900da0134037806300c2019403e806880db020c936405b80021a9c48e80bf22210166000848b0912041202ac055001a0bb4005834f00020a6433780c9038643b4586833d1cc6054c0cd82af207501560008299001600341768055236e35a41328fcb067a32440e489f501522b8407b4055856e0002023c2fd1265009e17e805a8017002c010c34f0019002e022802700160004023800d0042081404382ff0c8e2482010c73d11ce23b447288b315520082013c04700b20034013820503ba0352013c02700a901660008299001a00f406a4047808e0164005c0d7136e270439e88e5168a2aa447685f112ce26744c6829f001602b202cc00d01aa00040fa81dd04ca10a405482a7072e151c0a78f950289011e00680d5000200341768329010e2474353809f017e068c047802c807b0164000402b928a0c04495402191f2259c072803c80371ae4014400d808a0034936401583420002006ca01003a01b400a802101ea31fc39f87090d12003430c801b11c90086000801d001a19f412f89c1003a01b463f873f11ca2aa400a891f12ce037c49c8c2f11e21f244728aa90b3a1dbc119807f0d720f4200dc99d12f6006c4e04015802a005c036810b0e7e239c47c88e5155200342ff80ef01ce00ac4b9896d12c2258c8c786b9004100ae531806d02161ac44c9802b008d039e0f580e681df00040fa8c168107020c0004015801a1b74077806d002903de00084291f9607245858cfd245d03d633e800c81df000400681f50dba17fc18388a281b3000418180d880db01b450040e788460002069c00103f2067c35740c98002070c181828880db03ac006806d00ea0034936866d0bfe1b7433e900b0e3a2384141400d808a003450040278b322632006c00d01d6009c06440038006018a064c0010123007405740498bc2000201bc0111231003602289c1001a25a497a834b0e822bfc47288f1006e00d455487c901220e62006c6470e7e239455488ed11661ae40068967133a039c014803786fa0282005c0d30c8e17c44599031052a031424f8383006e0324005404786961cfc61788e511e202842d08aa90f921ae46938c1d00921b9c1cc400d808a03bc0c089b71382148c4b3804704660d2c00640ef839e1ac44db8033138103b632389ca807b26dc01e89c081d70aac0004021812a02e401040df870a037a074c1e70061039e2e88385026d03961aa859f2611000602881490001038e1c58f0681c3098401640df8b9a04da000c00100a1033636e85ff1e0a1a642b490110199003600681f081bb00348b640db801a06a2001c0030389034e0068a208197003450e40c780064632062c00d11d5030e0068430817f000c82e40bd801a2b6a05dc00d10fd02e60068872816f000c55240b1801a1fda056c00d1d4102ae0068adc814f000c06240a5800632ca051c003109502860068df0813f000c8da409b8006059204cc00d1d5102560068f86812300347974085801a183203fc00d15f901de00687e880eb000c0634071800624a2037c003132d01a600189d680cb000c4ef406380062612030c003134d017e00185c080b7000c4a1404d8006) (q (ReplayFast.packedGroup 5 0x1600280430001001693680050002042c06c8002800b49b433e800381ae0006022926d0012000400380170d120012000c003000e0004030926c80130a1c003ca0124da0004003800300ea00f42ff866d040d001e33e800194020a1c000926c800b0074052400181461a240028011000200240058007001e1cf400e88e51232263c49989890d6e003406d400f802200144cc8945139624ac01589a90b3245fc3e38d810be20f341e3807300d623b4472818f104622cc5a281951dfa171401a8a028017000c00c81f9001500260008689000a00448db818111da23944598aa900120034055822f003a00544cc400d80261a2a004c1f5001500060018009000a00343448709002246dc0c088e50072001400891b70302239c4728aa911da22cc42a8003001e02ac4ce834300022702007c59f133a270405d801a801b008c0f5804b0112011c74b87b300b5002600280750006002427280231b96020467a812b23de003c079805d20fe013c38d8139094a09f2004c4e50046012c0448047078a3a5c004820f01c100169368005002e1a24006801d89a6166400183190e7a02f461088e706be0d7455a88551d8e11fc01287bd10de201c04c83a501d1003600f8005003a32aa002d26d0146007c0068689039e1c24014802100221cf447388ed1166215447c8ab511ca000c18c80070b323b1c7648039006e02541ae850300d611fc06580250f7a0014058808510de201c018849b005d0086010801f0022034c005c00b138100360088027009a1cfc47388e5155223b445988f9156a02dc00f80a50006008c01080e31b6a00ec248800d0b32134c76487df0b4608bc531847f03661f4402a80b90fb900360108db50046038c01d800d13ea00b400480f104ce069c246805e805300440148918804f00cc384801f039e0044001802300421cf44738ab511f200dc0148ec71d92019c1a1802680532664014898e805f1154017403380060224016c1f500460084071842f00ae00ea00fc6b124da007c00e89ba80530bfc019401f80220354014926d0d121cfc472802d003e00e64cf80411395007e014873f11da22cc4728b45005a239c47c926d00061a2427c81cf00220c6401f89a91256136435c86b70be201ec2e2893700ee232401c8093014200d43ea801f140621741e783eb04a100b6936800309ca008c010800d18820204302805905ca014c04b4029a4da073c0088029138a298c0268032805307ac0018011004601240258089008e00b419d802904c23882030c0230bfe1bbc492405590c22712008c0a300aa004200fc0eb003d00061c8800080bb0ddc000405b86c6000202cc3130001) (ReplayFast.packedGroup 0 0x288001000a029c00180050002026c32f80c900c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h48 h50 h54 h58 h59 h64 h91 h112 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1025 u5 5),Z1783,(R u121 Z2528 121)⟩,⟨⟨Z453,Z3715,Z453,Z453⟩,Z1202,(R u54 (R u6 Z1925 6) 54),(R Z2695 u114 114)⟩,⟨⟨(R Z631 u69 69),Z3879,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1395,Z2135,Z2855⟩,⟨⟨(R u65 Z832 65),Z4109,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1544 32),Z2309,Z3211⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3510,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1056 u69 69),Z1828,(R Z2616 u59 59)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3763,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z673 70),Z4026,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1451,(R Z2169 u122 122),(R Z2909 u118 118)⟩,⟨⟨Z876,Z4127,Z876,Z876⟩,Z1640,Z2346,Z3291⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3591,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1113 7),Z1847,(R Z2646 u123 123)⟩,⟨⟨Z556,Z3818,Z556,Z556⟩,Z1306,Z2040,Z2808⟩,⟨⟨(R u7 Z706 7),Z4045,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),(R Z2219 u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z931,(R (R Z4146 u48 48) u112 112),Z931,Z931⟩,Z1693,(R Z2381 u112 112),Z3331⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3644,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1150 71),Z1886,(R u50 Z2662 50)⟩,⟨⟨Z596,Z3841,Z596,Z596⟩,(R u91 Z1365 91),(R u57 Z2083 57),Z2835⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4079,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1500,(R Z2274 u112 112),(R u57 Z3116 57)⟩,⟨Z983,Z1746,Z2425,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,(R Z1794 u67 67),(R Z2537 u114 114)⟩,⟨⟨Z460,Z3721,Z460,Z460⟩,(R (R Z1215 u72 72) u96 96),(R u70 Z1944 70),Z2700⟩,⟨⟨(R u6 Z641 6),Z3883,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1409 91),(R Z2142 u58 58),Z2859⟩,⟨⟨Z840,Z4113,Z840,Z840⟩,(R u91 Z1571 91),Z2320,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3521,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u54 (R u6 Z1067 6) 54),Z1833,Z2623⟩,⟨⟨(R u91 Z510 91),Z3780,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1261 121),(R u71 Z1997 71),(R u54 (R u50 Z2758 50) 54)⟩,⟨⟨(R u70 Z679 70),Z4030,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,(R (R Z2193 u44 44) u59 59),(R u57 Z2925 57)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4131,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R u1 Z1655 1),(R Z2355 u48 48),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3613,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1122 7),Z1851,(R u50 Z2650 50)⟩,⟨⟨Z568,Z3824,Z568,Z568⟩,(R Z1318 u122 122),(R (R Z2061 u72 72) u112 112),Z2814⟩,⟨⟨(R u71 Z720 71),Z4051,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1484 32),Z2251,Z3096⟩,⟨⟨(R u91 Z939 91),Z4156,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u50 Z1705 50),Z2395,Z3339⟩⟩,⟨⟨⟨Z424,Z3661,Z424,Z424⟩,(R u71 Z1156 71),Z1895,Z2666⟩,⟨⟨Z609,Z3860,Z609,Z609⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2098 121),Z2839⟩,⟨⟨Z792,Z4084,Z792,Z792⟩,Z1516,Z2283,(R u57 Z3123 57)⟩,⟨Z987,Z1752,(R Z2431 u112 112),Z3408⟩⟩⟩,⟨⟨⟨⟨Z141,Z3488,Z141,Z141⟩,Z1041,(R Z1798 u67 67),(R u50 Z2551 50)⟩,⟨⟨(R Z469 u66 66),Z3735,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1226 57),Z1958,Z2738⟩,⟨⟨(R u6 Z648 6),Z4015,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,Z2156,Z2890⟩,⟨⟨(R u50 Z854 50),Z4118,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1576,(R Z2327 u125 125),Z3246⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3555,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),Z1837,Z2630⟩,⟨⟨(R u91 Z519 91),Z3787,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1275,(R u71 Z2003 71),(R u54 (R u50 Z2764 50) 54)⟩,⟨⟨(R u7 Z691 7),Z4036,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,Z2200,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z905,Z4136,Z905,Z905⟩,(R u65 Z1675 65),Z2363,Z3317⟩⟩,⟨⟨⟨Z391,Z3619,Z391,Z391⟩,(R u7 Z1129 7),Z1869,Z2654⟩,⟨⟨Z576,Z3828,Z576,Z576⟩,(R u91 Z1350 91),(R u57 Z2067 57),Z2820⟩,⟨⟨(R u71 Z727 71),(R (R Z4055 u48 48) u112 112),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,Z2258,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z973,Z4160,Z973,Z973⟩,Z1720,Z2401,Z3372⟩⟩,⟨⟨⟨Z433,Z3689,Z433,Z433⟩,(R u32 Z1172 32),Z1905,Z2681⟩,⟨⟨Z616,Z3864,Z616,Z616⟩,(R u32 Z1387 32),(R u121 Z2106 121),Z2844⟩,⟨⟨(R u1 Z804 1),Z4088,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1528 u96 96),Z2299,(R (R Z3181 u58 58) u64 64)⟩,⟨Z993,(R Z1768 u3 3),(R u57 (R u50 Z2490 50) 57),Z3422⟩⟩⟩,⟨⟨⟨⟨Z187,Z3501,Z187,Z187⟩,(R Z1051 u69 69),(R Z1824 u44 44),Z2594⟩,⟨⟨Z474,Z3749,Z474,Z474⟩,(R u121 (R u91 Z1246 91) 121),(R u7 Z1974 7),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4021,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2165,Z2903⟩,⟨⟨(R u50 Z863 50),Z4122,(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R u32 Z1609 32) u64 64),Z2335,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3568,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1097 70),Z1842,(R Z2641 u123 123)⟩,⟨⟨(R Z550 u44 44),Z3810,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1293 u58 58),Z2023,(R u54 (R u50 Z2771 50) 54)⟩,⟨⟨(R u7 Z700 7),(R (R Z4040 u48 48) u112 112),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),Z2209,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z925,(R (R Z4142 u48 48) u112 112),Z925,Z925⟩,(R u65 Z1682 65),(R Z2376 u112 112),Z3321⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3632,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1142 71),Z1880,(R u50 Z2658 50)⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,(R u91 Z1356 91),(R u57 Z2076 57),Z2829⟩,⟨⟨Z735,Z4060,Z735,Z735⟩,(R u32 Z1493 32),Z2265,(R u57 Z3106 57)⟩,⟨⟨Z978,Z4164,Z978,Z978⟩,(R (R Z1742 u66 66) u114 114),Z2420,Z3378⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3708,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1186 u8 8),(R u6 Z1920 6),Z2691⟩,⟨⟨Z625,Z3874,Z625,Z625⟩,Z1391,Z2117,Z2849⟩,⟨⟨(R u65 Z821 65),Z4104,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1533 u96 96),Z2303,(R (R Z3207 u122 122) u125 125)⟩,⟨Z1001,Z1775,(R u57 Z2499 57),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1027 u5 5),Z1784,(R u121 Z2529 121)⟩,⟨⟨Z454,Z3716,Z454,Z454⟩,(R (R Z1210 u72 72) u96 96),(R u70 Z1935 70),(R Z2696 u114 114)⟩,⟨⟨Z633,Z3880,Z633,Z633⟩,(R u91 Z1403 91),(R (R Z2138 u44 44) u58 58),Z2856⟩,⟨⟨(R u65 Z834 65),Z4110,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1549,Z2311,Z3231⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3512,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1057,Z1830,(R Z2618 u59 59)⟩,⟨⟨Z501,Z3775,Z501,Z501⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z1991 71),(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨(R u70 Z674 70),Z4027,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1452,Z2170,(R Z2911 u118 118)⟩,⟨⟨Z882,Z4128,Z882,Z882⟩,(R u1 Z1644 1),Z2348,Z3292⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3593,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),Z1848,Z2647⟩,⟨⟨Z557,Z3820,Z557,Z557⟩,Z1307,Z2043,Z2811⟩,⟨⟨Z709,Z4046,Z709,Z709⟩,Z1481,(R Z2220 u123 123),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u91 Z933 91),Z4153,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u50 Z1696 50),Z2382,Z3333⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3645,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1152 71),Z1889,(R u50 Z2663 50)⟩,⟨⟨Z599,Z3854,Z599,Z599⟩,(R (R u91 Z1370 91) u123 123),Z2086,Z2836⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z4080,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1512,(R Z2275 u112 112),(R u57 Z3117 57)⟩,⟨Z984,Z1748,Z2427,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3469,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,(R Z1795 u67 67),(R u50 Z2545 50)⟩,⟨⟨Z463,Z3722,Z463,Z463⟩,Z1216,(R u70 Z1946 70),(R u54 Z2703 54)⟩,⟨⟨(R u6 Z642 6),Z3884,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1410 91),(R (R Z2143 u44 44) u58 58),(R u54 Z2862 54)⟩,⟨⟨Z845,Z4114,Z845,Z845⟩,(R u91 Z1572 91),(R Z2323 u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3524,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u54 (R u6 Z1073 6) 54),Z1834,Z2624⟩,⟨⟨(R u91 Z512 91),Z3782,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1269,(R u71 Z1999 71),(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨Z682,Z4031,Z682,Z682⟩,Z1457,(R (R Z2194 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R (R Z897 u66 66) u114 114),(R (R Z4132 u48 48) u112 112),(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1661,Z2360,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3614,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1124 7),Z1852,(R u50 Z2651 50)⟩,⟨⟨Z569,Z3825,Z569,Z569⟩,(R Z1319 u122 122),(R (R Z2062 u72 72) u112 112),Z2815⟩,⟨⟨(R u71 Z721 71),Z4052,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1485 32),Z2252,Z3097⟩,⟨⟨(R u91 Z942 91),Z4157,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u50 Z1707 50),Z2396,Z3341⟩⟩,⟨⟨⟨Z425,Z3663,Z425,Z425⟩,Z1158,(R Z1900 u69 69),Z2678⟩,⟨⟨Z610,Z3861,Z610,Z610⟩,(R (R u91 Z1374 91) u123 123),(R u121 Z2100 121),Z2840⟩,⟨⟨(R u1 Z795 1),Z4085,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,Z2289,(R u57 Z3124 57)⟩,⟨Z989,Z1754,(R Z2432 u112 112),Z3410⟩⟩⟩,⟨⟨⟨⟨Z161,Z3491,Z161,Z161⟩,Z1043,Z1799,(R u54 (R u50 Z2553 50) 54)⟩,⟨⟨(R Z471 u66 66),Z3737,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 Z1234 57),(R u7 Z1965 7),Z2739⟩,⟨⟨(R u6 Z650 6),Z4016,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,Z2158,Z2893⟩,⟨⟨Z856,Z4119,Z856,Z856⟩,(R u91 Z1578 91),(R Z2328 u125 125),Z3247⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3563,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1089 70),Z1839,Z2633⟩,⟨⟨(R Z522 u67 67),Z3789,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1277,(R u71 Z2004 71),(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨(R u7 Z694 7),Z4037,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,Z2201,(R u121 Z2942 121)⟩,⟨⟨Z911,Z4138,Z911,Z911⟩,(R u65 Z1676 65),Z2365,Z3318⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3620,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R Z1874 u5 5),Z2655⟩,⟨⟨Z577,Z3829,Z577,Z577⟩,(R u91 Z1351 91),(R u57 Z2070 57),Z2821⟩,⟨⟨(R u71 Z729 71),Z4057,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,Z2259,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z975,Z4161,Z975,Z975⟩,Z1721,(R Z2404 u48 48),Z3373⟩⟩,⟨⟨⟨Z434,Z3696,Z434,Z434⟩,(R u32 Z1174 32),(R u6 Z1914 6),Z2682⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,(R u32 Z1388 32),(R u121 Z2107 121),Z2845⟩,⟨⟨(R u1 Z806 1),Z4089,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1529 u96 96),Z2300,Z3200⟩,⟨Z995,(R Z1769 u3 3),(R u57 (R u50 Z2493 50) 57),Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3505,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1053 u69 69),(R Z1825 u44 44),Z2606⟩,⟨⟨Z478,Z3752,Z478,Z478⟩,(R u121 Z1249 121),(R u7 Z1976 7),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4022,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1440,(R Z2166 u122 122),(R Z2906 u118 118)⟩,⟨⟨(R Z866 u2 2),Z4123,(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R u32 Z1610 32) u64 64),Z2336,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3569,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1100 70),Z1843,(R Z2642 u123 123)⟩,⟨⟨(R Z551 u44 44),Z3811,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1294 u58 58),(R (R Z2033 u8 8) u48 48),(R u54 Z2777 54)⟩,⟨⟨(R u7 Z701 7),Z4042,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),Z2211,Z3052⟩,⟨⟨(R u91 Z926 91),(R (R Z4143 u48 48) u112 112),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1684 65),(R Z2377 u112 112),Z3322⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3633,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1881,(R u50 Z2659 50)⟩,⟨⟨Z586,Z3837,Z586,Z586⟩,(R u91 Z1359 91),(R u57 Z2078 57),Z2830⟩,⟨⟨(R u32 Z742 32),Z4061,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1494 32),Z2269,(R u57 Z3110 57)⟩,⟨⟨Z980,Z4165,Z980,Z980⟩,(R (R Z1743 u66 66) u114 114),Z2421,Z3380⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3710,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1190,(R u54 (R u6 Z1921 6) 54),Z2692⟩,⟨⟨(R Z627 u69 69),Z3875,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1392 32),Z2122,Z2850⟩,⟨⟨(R u65 Z824 65),(R (R Z4105 u48 48) u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2304,(R (R Z3208 u118 118) u125 125)⟩,⟨Z1002,Z1777,(R u57 Z2502 57),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3445,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1031,Z1786,(R u121 Z2531 121)⟩,⟨⟨Z457,Z3718,Z457,Z457⟩,(R (R Z1213 u72 72) u96 96),(R u70 Z1938 70),(R Z2697 u114 114)⟩,⟨⟨(R u6 Z635 6),Z3881,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1404 91),(R (R Z2140 u44 44) u58 58),Z2857⟩,⟨⟨(R u65 Z835 65),Z4111,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1550,Z2315,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3517,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1060 6),Z1831,(R Z2620 u59 59)⟩,⟨⟨(R u91 Z503 91),Z3776,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z1993 71),(R u54 Z2755 54)⟩,⟨⟨(R u70 Z676 70),Z4028,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1453,Z2181,(R u57 Z2923 57)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4129,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R u1 Z1647 1),(R Z2351 u48 48),Z3295⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3596,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),Z1849,(R u50 Z2648 50)⟩,⟨⟨Z561,Z3821,Z561,Z561⟩,Z1312,Z2049,Z2812⟩,⟨⟨(R u71 Z714 71),Z4047,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1482 32),(R Z2221 u123 123),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u91 Z935 91),Z4154,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1698,Z2393,Z3335⟩⟩,⟨⟨⟨Z417,Z3651,Z417,Z417⟩,(R u71 Z1153 71),Z1890,Z2664⟩,⟨⟨(R Z601 u5 5),Z3858,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2093 121),Z2837⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4081,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,Z1513,Z2276,(R u57 Z3118 57)⟩,⟨Z985,Z1749,(R Z2429 u112 112),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3470,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,(R Z1796 u67 67),(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨Z466,Z3724,Z466,Z466⟩,(R u57 Z1223 57),(R u70 Z1949 70),(R u54 Z2707 54)⟩,⟨⟨(R u6 Z644 6),Z3885,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1411 91),Z2150,(R u54 Z2863 54)⟩,⟨⟨Z847,(R (R Z4115 u48 48) u112 112),Z847,Z847⟩,(R u91 Z1573 91),(R Z2325 u125 125),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3543,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u54 (R u6 Z1076 6) 54),Z1835,Z2626⟩,⟨⟨Z513,Z3784,Z513,Z513⟩,Z1271,(R u71 Z2000 71),(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨Z686,Z4032,Z686,Z686⟩,Z1459,(R (R Z2195 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z898,Z4134,Z898,Z898⟩,(R u65 Z1670 65),Z2361,(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3615,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1126 7),Z1860,Z2652⟩,⟨⟨Z574,Z3826,Z574,Z574⟩,(R Z1320 u122 122),(R (R Z2063 u72 72) u112 112),Z2817⟩,⟨⟨(R u71 Z723 71),Z4053,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2253,Z3098⟩,⟨⟨(R Z947 u67 67),Z4158,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u50 Z1710 50),Z2398,Z3351⟩⟩,⟨⟨⟨Z428,Z3665,Z428,Z428⟩,Z1163,(R Z1901 u69 69),Z2679⟩,⟨⟨Z612,Z3862,Z612,Z612⟩,Z1375,(R u121 Z2102 121),Z2841⟩,⟨⟨(R u1 Z798 1),Z4086,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,Z2297,Z3158⟩,⟨Z990,Z1760,(R Z2433 u112 112),Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3495,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1045,(R Z1820 u44 44),(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R Z472 u66 66),Z3739,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1235 57),(R u7 Z1968 7),Z2742⟩,⟨⟨(R u6 Z651 6),Z4018,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,Z2161,Z2894⟩,⟨⟨(R u50 Z858 50),Z4120,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u91 Z1579 91),Z2329,Z3257⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),Z1840,Z2636⟩,⟨⟨Z527,Z3791,Z527,Z527⟩,(R Z1291 u58 58),Z2005,(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨(R u7 Z695 7),Z4038,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,Z2203,(R u121 Z2943 121)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4139,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u65 Z1679 65),Z2372,Z3319⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3627,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1132,(R Z1875 u5 5),Z2656⟩,⟨⟨Z578,Z3830,Z578,Z578⟩,(R u91 Z1353 91),(R u57 Z2072 57),Z2823⟩,⟨⟨(R u71 Z730 71),Z4058,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2263,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z976,Z4162,Z976,Z976⟩,Z1724,(R Z2406 u48 48),Z3375⟩⟩,⟨⟨⟨Z437,Z3701,Z437,Z437⟩,(R u32 Z1178 32),(R u54 (R u6 Z1915 6) 54),Z2683⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,Z1389,(R u121 Z2109 121),Z2846⟩,⟨⟨(R u1 Z809 1),Z4102,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1530 u96 96),Z2301,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨Z998,Z1773,(R u57 (R u50 Z2496 50) 57),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3506,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1054 u69 69),Z1826,Z2613⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,(R u121 Z1251 121),(R u7 Z1977 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4023,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1449,(R Z2167 u122 122),(R Z2907 u118 118)⟩,⟨⟨Z872,(R (R Z4124 u48 48) u112 112),Z872,Z872⟩,(R (R u32 Z1612 32) u64 64),Z2337,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z368,Z3570,Z368,Z368⟩,(R Z1105 u118 118),Z1845,(R Z2644 u123 123)⟩,⟨⟨(R Z552 u44 44),Z3816,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1295 u58 58),(R (R Z2035 u8 8) u48 48),Z2806⟩,⟨⟨(R u7 Z703 7),Z4043,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2214,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z928,(R (R Z4144 u48 48) u112 112),Z928,Z928⟩,(R u65 Z1685 65),(R Z2378 u112 112),Z3327⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3635,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1146 71),Z1883,(R u50 Z2660 50)⟩,⟨⟨Z590,Z3839,Z590,Z590⟩,(R u91 Z1360 91),(R u57 Z2080 57),Z2833⟩,⟨⟨(R u32 Z745 32),Z4062,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1496 32),(R Z2271 u112 112),(R u57 Z3111 57)⟩,⟨⟨Z981,Z4166,Z981,Z981⟩,(R (R Z1744 u66 66) u114 114),Z2422,Z3382⟩⟩,⟨⟨⟨Z450,Z3712,Z450,Z450⟩,Z1193,(R u6 Z1923 6),Z2693⟩,⟨⟨(R Z628 u69 69),Z3876,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1393 32),Z2124,Z2853⟩,⟨⟨(R u65 Z828 65),Z4107,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1538 32),Z2306,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨Z1003,Z1778,(R u57 Z2503 57),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3446,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1032,Z1789,(R u121 Z2532 121)⟩,⟨⟨Z459,Z3719,Z459,Z459⟩,(R (R Z1214 u72 72) u96 96),(R u70 Z1940 70),(R Z2699 u114 114)⟩,⟨⟨(R u6 Z638 6),Z3882,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1405 91),(R (R Z2141 u44 44) u58 58),Z2858⟩,⟨⟨(R u65 Z837 65),Z4112,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1560 u27 27),Z2317,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3519,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),Z1832,Z2621⟩,⟨⟨(R u91 Z506 91),Z3778,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 Z1260 121),(R u71 Z1994 71),(R u54 Z2756 54)⟩,⟨⟨(R u70 Z677 70),Z4029,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1454,(R (R Z2191 u44 44) u59 59),(R u57 Z2924 57)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4130,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,(R u1 Z1653 1),(R Z2353 u48 48),Z3301⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3611,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),Z1850,(R u50 Z2649 50)⟩,⟨⟨Z562,Z3823,Z562,Z562⟩,(R Z1317 u122 122),(R (R Z2059 u72 72) u112 112),Z2813⟩,⟨⟨(R u71 Z717 71),Z4049,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1483 32),(R Z2222 u123 123),Z3095⟩,⟨⟨Z937,Z4155,Z937,Z937⟩,(R u50 Z1701 50),Z2394,Z3337⟩⟩,⟨⟨⟨Z421,Z3656,Z421,Z421⟩,(R u71 Z1155 71),Z1892,Z2665⟩,⟨⟨(R Z602 u5 5),Z3859,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2096 121),Z2838⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R Z4082 u48 48) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,Z1514,Z2280,(R u57 Z3122 57)⟩,⟨Z986,Z1751,(R Z2430 u112 112),Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3472,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1039,(R Z1797 u67 67),(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R Z468 u66 66),Z3733,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1225 57),(R Z1952 u118 118),Z2726⟩,⟨⟨(R u6 Z647 6),Z3886,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,Z2154,(R Z2884 u64 64)⟩,⟨⟨(R u50 Z849 50),Z4117,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1575,(R Z2326 u125 125),Z3245⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3550,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u54 (R u6 Z1077 6) 54),Z1836,Z2627⟩,⟨⟨(R u91 Z516 91),Z3786,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1274,(R u71 Z2002 71),(R u54 Z2762 54)⟩,⟨⟨(R u7 Z688 7),Z4034,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,Z2198,(R u57 Z2928 57)⟩,⟨⟨Z902,Z4135,Z902,Z902⟩,(R u65 Z1673 65),Z2362,(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3616,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),Z1866,Z2653⟩,⟨⟨Z575,Z3827,Z575,Z575⟩,(R Z1321 u122 122),Z2064,Z2819⟩,⟨⟨(R u71 Z726 71),Z4054,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2257,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z951,Z4159,Z951,Z951⟩,(R Z1715 u2 2),Z2399,Z3353⟩⟩,⟨⟨⟨Z431,Z3670,Z431,Z431⟩,(R u32 Z1168 32),(R Z1902 u69 69),Z2680⟩,⟨⟨Z613,Z3863,Z613,Z613⟩,(R u32 Z1386 32),(R u121 Z2104 121),Z2843⟩,⟨⟨(R u1 Z800 1),Z4087,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1526,Z2298,(R u54 Z3178 54)⟩,⟨Z992,Z1763,Z2488,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3500,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1048,(R Z1823 u44 44),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R Z473 u66 66),Z3746,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1237 u27 27),(R u7 Z1973 7),Z2745⟩,⟨⟨(R u6 Z653 6),Z4020,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1427 u96 96),(R Z2164 u122 122),Z2902⟩,⟨⟨(R u50 Z860 50),Z4121,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1584 u96 96),Z2334,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1095 70),Z1841,Z2639⟩,⟨⟨Z532,Z3803,Z532,Z532⟩,(R Z1292 u58 58),Z2011,(R u54 (R u50 Z2770 50) 54)⟩,⟨⟨(R u7 Z697 7),Z4039,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,Z2207,(R u121 Z2944 121)⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R (R Z4141 u48 48) u112 112),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u65 Z1681 65),Z2374,Z3320⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3629,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1139 71),(R Z1876 u5 5),Z2657⟩,⟨⟨Z579,Z3833,Z579,Z579⟩,(R u91 Z1354 91),(R u57 Z2074 57),Z2824⟩,⟨⟨(R u71 Z732 71),Z4059,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1492 32),Z2264,(R Z3104 u122 122)⟩,⟨⟨Z977,Z4163,Z977,Z977⟩,Z1730,Z2419,Z3376⟩⟩,⟨⟨⟨Z440,Z3707,Z440,Z440⟩,(R u32 Z1181 32),(R u6 Z1918 6),Z2690⟩,⟨⟨Z622,Z3873,Z622,Z622⟩,Z1390,Z2112,Z2847⟩,⟨⟨(R u1 Z811 1),Z4103,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1531 u96 96),Z2302,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨Z1000,Z1774,(R u57 (R u50 Z2497 50) 57),Z3432⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3509,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1055 u69 69),Z1827,(R Z2615 u59 59)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3757,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u121 Z1252 121),(R u7 Z1978 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u70 Z670 70),(R (R Z4024 u48 48) u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1450,(R Z2168 u122 122),(R Z2908 u118 118)⟩,⟨⟨Z873,Z4126,Z873,Z873⟩,(R (R u32 Z1613 32) u64 64),Z2339,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3589,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,Z1846,(R Z2645 u123 123)⟩,⟨⟨(R Z553 u44 44),Z3817,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1301,Z2038,Z2807⟩,⟨⟨(R u7 Z704 7),Z4044,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),(R Z2217 u123 123),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z929 91),(R (R Z4145 u48 48) u112 112),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1687,(R Z2379 u112 112),Z3328⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3641,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1148 71),Z1884,(R u50 Z2661 50)⟩,⟨⟨Z593,Z3840,Z593,Z593⟩,(R u91 Z1362 91),(R u57 Z2081 57),Z2834⟩,⟨⟨(R u32 Z751 32),Z4078,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1497 32),(R Z2272 u112 112),(R u57 Z3112 57)⟩,⟨⟨Z982,Z4167,Z982,Z982⟩,(R (R Z1745 u66 66) u114 114),Z2424,Z3384⟩⟩,⟨⟨⟨Z451,Z3713,Z451,Z451⟩,Z1196,(R u54 (R u6 Z1924 6) 54),(R Z2694 u114 114)⟩,⟨⟨(R Z630 u69 69),Z3878,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1394 32),Z2126,Z2854⟩,⟨⟨(R u65 Z830 65),Z4108,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1543 32),Z2307,(R (R Z3210 u118 118) u122 122)⟩,⟨Z1004,Z1780,(R u121 Z2525 121),Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
