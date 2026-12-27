import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2473924 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 141303956119745) (lf 286727) (lf 286727)) (node (lf 12416589989) (lf 131955623329876) (lf 12416589989) (lf 12416589989)) (lf 11953868503918561476612) (lf 123710025195727)) (node (node (lf 139273) (lf 3227973) (lf 139273) (lf 139273)) (lf 16040583343) (lf 1053955576194228418) (lf 57731273252903)) (node (node (lf 3246771085906328846344) (lf 1105937) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 66524816023607) (lf 102157552558725185994768402) (lf 59930565189709)) (node (node (lf 53330676293657) (lf 12482723864) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244535) (lf 423388948615282762) (lf 508967238281003088))) (node (node (node (lf 73733) (lf 3211529) (lf 73733) (lf 73733)) (node (lf 10994520702001000833058) (lf 136354072559706) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027664488512300269574) (lf 436900846807679008)) (node (node (lf 3422773267) (lf 3342685) (lf 3422773267) (lf 3422773267)) (lf 3691421747) (lf 15906480331) (lf 1908841)) (node (node (lf 837756402579759250) (lf 14630469639) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711688377) (lf 119311307415701) (lf 132507057873069)) (node (node (lf 6644097059) (lf 117659824472116) (lf 6644097059) (lf 6644097059)) (lf 105015911309487) (lf 68725718605901) (lf 811091))) (node (node (node (lf 1630343) (lf 3227925) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 138553901154406) (lf 3288703013) (lf 3288703013)) (lf 14027382921) (lf 9445746396616225063072)) (node (node (lf 83418980732527781374738436) (lf 1187973) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538930286629) (lf 16040730831) (lf 1908967)) (node (node (lf 10805813397) (lf 196625) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 122060287959238) (lf 9298240007368015970476)) (node (node (lf 125905692565667) (lf 126456051843126) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744829) (lf 121510733455517) (lf 140754200232120))) (node (node (node (lf 385041) (lf 3309863) (lf 385041) (lf 385041)) (lf 3288719403) (lf 50033081294923) (lf 57731139018789)) (node (node (lf 47832447049751) (lf 14630821978) (lf 47832447049751) (lf 47832447049751)) (lf 279253966913945622) (lf 16174948559) (lf 59930564976683)) (node (node (lf 12819112095) (lf 15033171985) (lf 12819112095) (lf 12819112095)) (lf 139101174472891) (lf 123709622509781) (lf 7449927727)) (node (node (lf 12282355879) (lf 116561118134336) (lf 12282355879) (lf 12282355879)) (lf 1597507) (lf 53332690034767) (lf 68726725247036)))) (node (node (node (node (lf 9518817198302440767492) (lf 1157563659344150720) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12416589961) (lf 123159664394326) (lf 12416589961) (lf 12416589961)) (lf 15369543875) (lf 122610245099727)) (node (node (lf 1187977) (lf 3342663) (lf 1187977) (lf 1187977)) (lf 62126769446957) (lf 5167996997) (lf 4058752127208773959718)) (node (node (lf 3246879176145877762056) (lf 12080021511) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 66524279119897) (lf 51132995624981) (lf 68727060930661)) (node (node (lf 106113677910173) (lf 14630469656) (lf 106113677910173) (lf 106113677910173)) (lf 4362592311) (lf 423388398255423514) (lf 141303419363565))) (node (node (node (lf 1122437) (lf 3195149) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 128657893703776) (lf 129205167038635) (lf 129205167038635)) (lf 15503777987) (lf 141302345490653)) (node (node (lf 10403094675) (lf 3228009) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 14832738501) (lf 66528037642341)) (node (node (lf 6241361947) (lf 15301640199) (lf 6241361947) (lf 6241361947)) (lf 33539064422427) (lf 118761551593620) (lf 139104127639757)) (node (node (lf 11476967587) (lf 126455917625396) (lf 11476967587) (lf 11476967587)) (lf 864796144299262110) (lf 53332555767837) (lf 2039929))) (node (node (node (lf 630801) (lf 3244315) (lf 630801) (lf 630801)) (node (lf 7315234853) (lf 136355548954736) (lf 7315234853) (lf 7315234853)) (lf 14027366537) (lf 6778806307)) (node (node (lf 117110136348821) (lf 12080685108) (lf 117110136348821) (lf 117110136348821)) (lf 252230719546621972) (lf 14966972615) (lf 16712016101)) (node (node (lf 14832345237) (lf 12214255633) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 122060220711062) (lf 7584211051)) (node (node (lf 15369412773) (lf 138550679928886) (lf 15369412773) (lf 15369412773)) (lf 106115557171377) (lf 139103322218701) (lf 2072811))) (node (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 58829979607107) (lf 468429893160960036)) (node (node (lf 118209782210711) (lf 15301910628) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 132506252353741) (lf 495454789460115498)) (node (node (lf 14966579355) (lf 15435874321) (lf 14966579355) (lf 14966579355)) (lf 106115557138605) (lf 136904298930391) (lf 132507192058063)) (node (node (lf 127005338427555) (lf 125357211287616) (lf 127005338427555) (lf 127005338427555)) (lf 5033746499) (lf 6510338135) (lf 16980484285)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 1044936279761125512) (lf 131955757547606) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 15369609413) (lf 1008928926708908190)) (node (node (lf 1204243) (lf 3293515) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 6241787981) (lf 131407277777063)) (node (node (lf 50031738707987) (lf 12482723847) (lf 50031738707987) (lf 50031738707987)) (lf 12416639157) (lf 48933972254741) (lf 68727060930605)) (node (node (lf 1008894837821505680) (lf 15704342552) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228341807) (lf 1810525) (lf 141303419363505))) (node (node (node (lf 1105927) (lf 3326221) (lf 1105927) (lf 1105927)) (node (lf 1053937981860438178) (lf 126459138850916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393151171) (lf 141302345490593)) (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (lf 3959840787) (lf 1695823) (lf 136904835916005)) (node (node (lf 4093878293) (lf 15704342535) (lf 4093878293) (lf 4093878293)) (lf 270248416591036442) (lf 48934106587159) (lf 132507057823917)) (node (node (lf 55528894275619) (lf 138550545711156) (lf 55528894275619) (lf 55528894275619)) (lf 35738222010401) (lf 68725718556701) (lf 8120893496))) (node (node (node (lf 1417361) (lf 3178789) (lf 1417361) (lf 1417361)) (lf 11879686309) (lf 14564335753) (lf 7181459523)) (node (node (lf 1237015) (lf 12483338298) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 1712209) (lf 16712081641)) (node (node (lf 2214846491) (lf 12885426193) (lf 2214846491) (lf 2214846491)) (lf 68723839311917) (lf 48934106603545) (lf 7584211023)) (node (node (lf 56628003266595) (lf 119859250413626) (lf 56628003266595) (lf 56628003266595)) (lf 141300197728417) (lf 9298167940976811344076) (lf 1925307))) (node (node (node (lf 1302663) (lf 3309873) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 31337759301653) (lf 15704563818) (lf 31337759301653) (lf 31337759301653)) (lf 101167352037526) (lf 6107603027) (lf 131407411765419)) (node (node (lf 8191210140627843104918) (lf 16107044881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472861) (lf 16711885013) (lf 1080995317913796814)) (node (node (lf 11879637157) (lf 136352327729216) (lf 11879637157) (lf 11879637157)) (lf 6644392003) (lf 52232909938767) (lf 141304224751857)))) (node (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 125358956118106) (lf 32438747504683) (lf 32438747504683)) (lf 1630279) (lf 53332555800609)) (node (node (lf 5570207763) (lf 3342673) (lf 5570207763) (lf 5570207763)) (lf 16174686381) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 120407194837147) (lf 14227767303) (lf 120407194837147) (lf 120407194837147)) (lf 16711622839) (lf 414377900465750036) (lf 110016824881924623227781164)) (node (node (lf 2885984291) (lf 100067638165556) (lf 2885984291) (lf 2885984291)) (lf 106115691405487) (lf 53332555816989) (lf 8892402629997261095088))) (node (node (node (lf 581639) (lf 3260687) (lf 581639) (lf 581639)) (node (lf 3288703019) (lf 138553766936676) (lf 3288703019) (lf 3288703019)) (lf 14027382981) (lf 8302034753247350751392)) (node (node (lf 46731190542357) (lf 1089543) (lf 46731190542357) (lf 46731190542357)) (lf 31339638579221) (lf 5302214727) (lf 16175145191)) (node (node (lf 10805813403) (lf 16643981319) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 423386749323493398) (lf 139104127590573)) (node (node (lf 11611185315) (lf 117659958689846) (lf 11611185315) (lf 11611185315)) (lf 292768064398032928) (lf 139103322218715) (lf 141303956185273))) (node (node (node (lf 1679517) (lf 3326245) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 1044953874094915720) (lf 59930162520133)) (node (node (lf 30238650343447) (lf 14228168788) (lf 30238650343447) (lf 30238650343447)) (lf 103366241058964) (lf 12396716465226540220432) (lf 61030211084363)) (node (node (lf 4228112411) (lf 14362001425) (lf 4228112411) (lf 4228112411)) (lf 95507501207548606221221916) (lf 66526963769429) (lf 61030076833839)) (node (node (lf 10847144907794593103878) (lf 128655343566906) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9445602264933595545760) (lf 9298154428528259072156) (lf 68726792364093))) (node (node (node (lf 1695903) (lf 3309881) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 120410416439491) (lf 129757741613220)) (node (node (lf 48932092846103) (lf 16644087928) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558581) (lf 5839151171) (lf 68727060930667)) (node (node (lf 53330676293663) (lf 16912449553) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401697948) (lf 51133398278219) (lf 1974385)) (node (node (lf 12416589991) (lf 123159530176596) (lf 12416589991) (lf 12416589991)) (lf 111063963566275) (lf 6376087583) (lf 141304224686273))))) (node (node (node (node (node (lf 286739) (lf 141303419248833) (lf 286739) (lf 286739)) (node (lf 11879620745) (lf 136353669906516) (lf 11879620745) (lf 11879620745)) (lf 11953940561512599404548) (lf 123710025195679)) (node (node (lf 270353) (lf 3342661) (lf 270353) (lf 270353)) (lf 8781505959783715651750) (lf 1053962173398221003) (lf 56631493189671)) (node (node (lf 3246879176145877778452) (lf 1187975) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 66524279136281) (lf 1744981) (lf 59930565189677)) (node (node (lf 87045020344130017658339344) (lf 12885426200) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362592315) (lf 423388948615282714) (lf 508967238281003056))) (node (node (node (lf 172037) (lf 3227913) (lf 172037) (lf 172037)) (node (lf 10994736874783114616866) (lf 138553095848026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027736546106338197510) (lf 436899747296051232)) (node (node (lf 5570256915) (lf 3318163) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 14027432133) (lf 62129454243941)) (node (node (lf 1286173) (lf 14630838362) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 121510330671253) (lf 139104127639781)) (node (node (lf 3422904355) (lf 119858847760436) (lf 3422904355) (lf 3422904355)) (lf 105015911309471) (lf 68725718605853) (lf 811059))) (node (node (node (lf 1188959098322862084) (lf 3277077) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4094042157) (lf 131957099724906) (lf 4094042157) (lf 4094042157)) (lf 14564253833) (lf 6913040483)) (node (node (lf 99516339626131) (lf 196613) (lf 99516339626131) (lf 99516339626131)) (lf 33538930286613) (lf 13893198023) (lf 136905372803301)) (node (node (lf 12684894365) (lf 1187864) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 122060287959190) (lf 9298226494919463764140)) (node (node (lf 125906229436579) (lf 128655075131446) (lf 125906229436579) (lf 125906229436579)) (lf 106115691389089) (lf 123709890928845) (lf 136904768684216))) (node (node (node (lf 647185) (lf 3162411) (lf 647185) (lf 647185)) (lf 3288719399) (lf 58829979623499) (lf 59930162274341)) (node (node (lf 100615985488019) (lf 15033171973) (lf 100615985488019) (lf 100615985488019)) (lf 252231819058266134) (lf 132506252353743) (lf 495455339820105802)) (node (node (lf 14966595743) (lf 15033573472) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 14564384981) (lf 132507192090855)) (node (node (lf 15503581351) (lf 117660629778496) (lf 15503581351) (lf 15503581351)) (lf 4765294659) (lf 6510338139) (lf 17249050861)))) (node (node (node (node (lf 1204357) (lf 1157563658807279808) (lf 1204357) (lf 1204357)) (node (lf 828759099600830600) (lf 125358687682646) (lf 828759099600830600) (lf 828759099600830600)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 1319057) (lf 3162443) (lf 1319057) (lf 1319057)) (lf 11215908654132681342992) (lf 6241755211) (lf 468430992672604198)) (node (node (lf 1269787) (lf 12080701492) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 46734814781461) (lf 62129722662989)) (node (node (lf 123708011454623) (lf 15033171992) (lf 123708011454623) (lf 123708011454623)) (lf 4362592303) (lf 14967087323) (lf 132507192107217))) (node (node (node (lf 1220741) (lf 3244301) (lf 1220741) (lf 1220741)) (node (lf 102816082649251) (lf 131956428636256) (lf 102816082649251) (lf 102816082649251)) (lf 14430101703) (lf 141302345490649)) (node (node (lf 10403111059) (lf 3309933) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 15906480325) (lf 1621361843598311524)) (node (node (lf 2214830101) (lf 15301927012) (lf 2214830101) (lf 2214830101)) (lf 279256166205636650) (lf 120960574849172) (lf 139104127639725)) (node (node (lf 11476983971) (lf 128654940913716) (lf 11476983971) (lf 11476983971)) (lf 864796144030826654) (lf 68725987057741) (lf 66527500640313))) (node (node (node (lf 630829) (lf 3277083) (lf 630829) (lf 630829)) (node (lf 7315365933) (lf 138554572243056) (lf 7315365933) (lf 7315365933)) (lf 15638143173) (lf 7181492323)) (node (node (lf 810733704834072708) (lf 12214255621) (lf 810733704834072708) (lf 810733704834072708)) (lf 270245118056103956) (lf 16040714439) (lf 16712016101)) (node (node (lf 14832607389) (lf 12215001142) (lf 14832607389) (lf 14832607389)) (lf 35738221977645) (lf 1777753) (lf 62129856929839)) (node (node (lf 125906229502117) (lf 105565599039546) (lf 125906229502117) (lf 125906229502117)) (lf 141300197728441) (lf 139103322218653) (lf 2072795))) (node (node (node (lf 1302673) (lf 3178801) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 12175256455500821782594) (lf 486444291670442020)) (node (node (lf 819742003734659206) (lf 15435874309) (lf 819742003734659206) (lf 819742003734659206)) (lf 105015642742935) (lf 16175079633) (lf 16040960235)) (node (node (lf 12819095703) (lf 15436226662) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 16711885015) (lf 132507192058031)) (node (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (lf 5570617411) (lf 53332690001951) (lf 141304224653533)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 1044936280432230536) (lf 136353804124246) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 15369674949) (lf 1008928926440472734)) (node (node (lf 1543675923) (lf 3342667) (lf 1543675923) (lf 1543675923)) (lf 16174686383) (lf 7315529805) (lf 131407143297191)) (node (node (lf 10404224882845128286226) (lf 12483354682) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297269) (lf 414379549934633028) (lf 68726792429645)) (node (node (lf 1008911880453062800) (lf 16107044888) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 4228341791) (lf 53332555817045) (lf 141303419347153))) (node (node (node (lf 73735) (lf 3162383) (lf 73735) (lf 73735)) (node (lf 1053944578930204834) (lf 128658162139236) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023044291) (lf 141302345474265)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (lf 92484965266054652776169490) (lf 5436465227) (lf 15638257893)) (node (node (lf 6241361941) (lf 15704580202) (lf 6241361941) (lf 6241361941)) (lf 279255615845777434) (lf 423386749323591750) (lf 139104396091597)) (node (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (lf 292768064666533936) (lf 105180088500219139439820828) (lf 66527433523256))) (node (node (node (lf 1679505) (lf 3195173) (lf 1679505) (lf 1679505)) (lf 12685025453) (lf 1044953874766020804) (lf 7181459491)) (node (node (lf 17044108140563) (lf 12885426181) (lf 17044108140563) (lf 17044108140563)) (lf 103366442524836) (lf 62128917192783) (lf 1974505)) (node (node (lf 2214846487) (lf 12886089792) (lf 2214846487) (lf 2214846487)) (lf 68723839311901) (lf 66526963769431) (lf 7584210991)) (node (node (lf 56628540137507) (lf 123157785346106) (lf 56628540137507) (lf 56628540137507)) (lf 106115288670369) (lf 8265136760400524181660) (lf 1794235))) (node (node (node (lf 1433735) (lf 3326257) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 129206509478091) (lf 129757943210180)) (node (node (lf 48929945346069) (lf 16107044869) (lf 48929945346069) (lf 48929945346069)) (lf 855785096552431766) (lf 5704933443) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 16107315312) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 16711950553) (lf 1080995317913796782)) (node (node (lf 12416508069) (lf 138551351017536) (lf 12416508069) (lf 12416508069)) (lf 13356277955) (lf 6376087639) (lf 141304224751841)))) (node (node (node (node (lf 1597603) (lf 3293443) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 126458467762266) (lf 58827831877675) (lf 58827831877675)) (lf 47834057990211) (lf 436900847076180048)) (node (node (lf 1812127763) (lf 3162451) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 14027432139) (lf 127558852591782)) (node (node (lf 102814874558611) (lf 14228185172) (lf 102814874558611) (lf 102814874558611)) (lf 12953526453) (lf 414379549934518292) (lf 132507057873125)) (node (node (lf 6644080675) (lf 102266661453876) (lf 6644080675) (lf 6644080675)) (lf 106115691405471) (lf 51133398294605) (lf 9445818464107209818288))) (node (node (node (lf 1122439) (lf 3293455) (lf 1122439) (lf 1122439)) (node (lf 3020251173) (lf 128658296356966) (lf 3020251173) (lf 3020251173)) (lf 14564253893) (lf 9445746397716005191840)) (node (node (lf 46732801155093) (lf 1106053) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834789) (lf 7449862223) (lf 16175145191)) (node (node (lf 10537361557) (lf 16644104312) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 423386199232135190) (lf 9298240007368016167116)) (node (node (lf 12148056227) (lf 119858981978166) (lf 12148056227) (lf 12148056227)) (lf 292766964886405152) (lf 123709890977949) (lf 141303956054201))) (node (node (node (lf 1679533) (lf 3162407) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 1044953874766020744) (lf 59930162520101)) (node (node (lf 47830836387863) (lf 14362001413) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163456660) (lf 14027448525) (lf 61030211084331)) (node (node (lf 6375596059) (lf 14362484822) (lf 6375596059) (lf 6375596059)) (lf 106115557187765) (lf 53332287332377) (lf 7449960527)) (node (node (lf 11745419427) (lf 131953878499386) (lf 11745419427) (lf 11745419427)) (lf 9445602264933595480224) (lf 9298167940976408625308) (lf 8389492828))) (node (node (node (lf 1695919) (lf 3277117) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 31338296188949) (lf 16912449541) (lf 31338296188949) (lf 31338296188949)) (lf 31339772813337) (lf 5839151123) (lf 62129722712141)) (node (node (lf 35736342732825) (lf 16912621692) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401632412) (lf 51133398278171) (lf 62129722695729)) (node (node (lf 11879637129) (lf 125358553464916) (lf 11879637129) (lf 11879637129)) (lf 1613893) (lf 6376054863) (lf 141304224555201))))) (node (node (node (node (node (lf 548883) (lf 1157563659344281824) (lf 548883) (lf 548883)) (node (lf 15637815461) (lf 138552693194836) (lf 15637815461) (lf 15637815461)) (lf 13758931139) (lf 123710025162959)) (node (node (lf 401425) (lf 3162439) (lf 401425) (lf 401425)) (lf 1450033) (lf 1053962173263995074) (lf 495453140528414790)) (node (node (lf 3246879172297385738248) (lf 196615) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 35737953542169) (lf 48933972369477) (lf 68726792478797)) (node (node (lf 87046200935750735069642768) (lf 14227767320) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356211759) (lf 423388948615217178) (lf 508967238280806448))) (node (node (node (lf 303109) (lf 3326217) (lf 303109) (lf 303109)) (node (lf 96218878664867) (lf 125359358771296) (lf 96218878664867) (lf 96218878664867)) (lf 13893165251) (lf 123710025212121)) (node (node (lf 3025491222364862709779) (lf 3178857) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187619) (lf 14832771277) (lf 66527500755045)) (node (node (lf 1946378261) (lf 15033171975) (lf 1946378261) (lf 1946378261)) (lf 33539064487979) (lf 120960776315076) (lf 130307900350669)) (node (node (lf 6644129827) (lf 123157382692916) (lf 6644129827) (lf 6644129827)) (lf 864796144299327662) (lf 53332555767885) (lf 679987))) (node (node (node (lf 237585) (lf 3326229) (lf 237585) (lf 237585)) (node (lf 7315267629) (lf 136355146301546) (lf 7315267629) (lf 7315267629)) (lf 14564335813) (lf 7181475939)) (node (node (lf 117108525670547) (lf 1089560) (lf 117108525670547) (lf 117108525670547)) (lf 270246767524986916) (lf 14966972619) (lf 16175145189)) (node (node (lf 14832378013) (lf 12080021521) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 118761685827734) (lf 1957999)) (node (node (lf 12148121765) (lf 131953610063926) (lf 12148121765) (lf 12148121765)) (lf 141300197744825) (lf 139103322218709) (lf 1153058409375531192))) (node (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (lf 4228259887) (lf 58829174300739) (lf 486445941139456068)) (node (node (lf 118208171532435) (lf 15033475168) (lf 118208171532435) (lf 118208171532435)) (lf 279253966913847318) (lf 15101206733) (lf 495455339820105770)) (node (node (lf 10671579287) (lf 15301640209) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 136903762043093) (lf 132507192090831)) (node (node (lf 15503646887) (lf 119859653066816) (lf 15503646887) (lf 15503646887)) (lf 5033730115) (lf 53332690034719) (lf 17249050845)))) (node (node (node (node (lf 1335429) (lf 1157561459784024256) (lf 1335429) (lf 1335429)) (node (lf 1044936280432230564) (lf 126458199326806) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 125908377182403) (lf 1008928926708973774)) (node (node (lf 1450129) (lf 3195211) (lf 1450129) (lf 1450129)) (lf 11216124826914795126800) (lf 7315497035) (lf 495453140528185382)) (node (node (lf 50031738724379) (lf 12214255623) (lf 50031738724379) (lf 50031738724379)) (lf 11511308769138242387992) (lf 51133264076869) (lf 62129722662957)) (node (node (lf 123708011454621) (lf 15301640216) (lf 123708011454621) (lf 123708011454621)) (lf 4362592287) (lf 14967070875) (lf 132507192107185))) (node (node (node (lf 1351813) (lf 3260685) (lf 1351813) (lf 1351813)) (node (lf 129205167022243) (lf 136354475212896) (lf 129205167022243) (lf 129205167022243)) (lf 15503843527) (lf 141302345490641)) (node (node (lf 84672462880915) (lf 3342701) (lf 84672462880915) (lf 84672462880915)) (lf 3691405331) (lf 15906611405) (lf 1621361844068098148)) (node (node (lf 4093911069) (lf 15435874311) (lf 4093911069) (lf 4093911069)) (lf 279256166205636634) (lf 990910679573102740) (lf 139104396091621)) (node (node (lf 93469629776035) (lf 131953475846196) (lf 93469629776035) (lf 93469629776035)) (lf 860289795624386718) (lf 68725987057693) (lf 8121024600))) (node (node (node (lf 9887797121271134814212) (lf 3244321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (lf 14564237449) (lf 6913024067)) (node (node (lf 954848892909928580) (lf 12214902838) (lf 954848892909928580) (lf 954848892909928580)) (lf 270246767524872212) (lf 16040845519) (lf 1908965)) (node (node (lf 8117414157133615939732) (lf 12482723857) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 53332287348821) (lf 7584211047)) (node (node (lf 8412526040113556504708) (lf 116560715481146) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557105825) (lf 139103053717709) (lf 2072763))) (node (node (node (lf 1433745) (lf 3211569) (lf 1433745) (lf 1433745)) (lf 4058562945784431853606) (lf 12175328513094859710530) (lf 486445941139210276)) (node (node (lf 963857191810515078) (lf 15436128358) (lf 963857191810515078) (lf 963857191810515078)) (lf 104465954168998) (lf 8855446076609906966672) (lf 131407546245323)) (node (node (lf 14966579351) (lf 15704342545) (lf 14966579351) (lf 14966579351)) (lf 139101174472885) (lf 15101272277) (lf 131407411994831)) (node (node (lf 127005875364007) (lf 128655746220096) (lf 127005875364007) (lf 127005875364007)) (lf 6644359235) (lf 6510338127) (lf 141304224653501)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 1044936280432214152) (lf 138552827412566) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 125908377247941) (lf 1004422578034032798)) (node (node (lf 1812111379) (lf 3178833) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 6241755205) (lf 130857454854342)) (node (node (lf 10404368998033204142098) (lf 12885426183) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526455) (lf 414379549934632980) (lf 68726792429613)) (node (node (lf 1335331) (lf 16643981336) (lf 1335331) (lf 1335331)) (lf 4228309023) (lf 53332555817037) (lf 9445818464107210014928))) (node (node (node (lf 188423) (lf 3211535) (lf 188423) (lf 188423)) (node (lf 1053944579064422562) (lf 131956697071716) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023109831) (lf 141302345474257)) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 5436465223) (lf 15638257893)) (node (node (lf 6241624093) (lf 16107044871) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 423386749323591702) (lf 139104396091565)) (node (node (lf 10773132750418740527108) (lf 105565330604086) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 292768064666533920) (lf 123709890978005) (lf 66527433523256))) (node (node (node (lf 1417349) (lf 3227941) (lf 1417349) (lf 1417349)) (lf 15906250925) (lf 972891882010476680) (lf 1876069)) (node (node (lf 30238247673875) (lf 12885991488) (lf 30238247673875) (lf 30238247673875)) (lf 103366442524820) (lf 62128917192781) (lf 2040041)) (node (node (lf 4228128799) (lf 14227767313) (lf 4228128799) (lf 4228128799)) (lf 68723570810925) (lf 53332287348761) (lf 7449960551)) (node (node (lf 56628540203047) (lf 125356808634426) (lf 56628540203047) (lf 56628540203047)) (lf 7121298999747529801888) (lf 9298167940976811344028) (lf 138554170359994))) (node (node (node (lf 1695879) (lf 3277107) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 120410282221763) (lf 129757943210148)) (node (node (lf 31338296188951) (lf 16107217008) (lf 31338296188951) (lf 31338296188951)) (lf 104465886920854) (lf 5704933395) (lf 1941613)) (node (node (lf 35736342749209) (lf 16643981329) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971869) (lf 1117015867454570708) (lf 1080995317913600174)) (node (node (lf 11208532105) (lf 117661971955796) (lf 11208532105) (lf 11208532105)) (lf 13624713411) (lf 52232909938719) (lf 141304224751809)))) (node (node (node (node (lf 873787397950718084) (lf 3326211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831894059) (lf 128657491050586) (lf 58827831894059) (lf 58827831894059)) (lf 56630687883331) (lf 436900847076180000)) (node (node (lf 3422740499) (lf 3277139) (lf 3422740499) (lf 3422740499)) (lf 16174817457) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 120407060603027) (lf 14362001415) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184565) (lf 121510599237829) (lf 139104396091627)) (node (node (lf 2886000675) (lf 105565196386356) (lf 2886000675) (lf 2886000675)) (lf 106115691372719) (lf 68725718605909) (lf 9445818464106941382832))) (node (node (node (lf 1237127) (lf 3326223) (lf 1237127) (lf 1237127)) (node (lf 4094009387) (lf 131956831289446) (lf 4094009387) (lf 4094009387)) (lf 15637995717) (lf 9445746397716005126304)) (node (node (lf 46732801187861) (lf 1187845) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834773) (lf 14027448523) (lf 16712016103)) (node (node (lf 12684861595) (lf 16912449543) (lf 12684861595) (lf 12684861595)) (lf 35738222026781) (lf 122610110881943) (lf 9298240007368016167084)) (node (node (lf 15369281699) (lf 123157516910646) (lf 15369281699) (lf 15369281699)) (lf 106115691421873) (lf 121510733455565) (lf 140754200363224))) (node (node (node (lf 918828892453732484) (lf 3211559) (lf 918828892453732484) (lf 918828892453732484)) (lf 8707709976289488486564) (lf 1044953874766004360) (lf 59930430971973)) (node (node (lf 47832447000599) (lf 14362386518) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 132505178595533) (lf 59930565173323)) (node (node (lf 10805829787) (lf 14630469649) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 66526426865689) (lf 7449960495)) (node (node (lf 12282290339) (lf 136351925076026) (lf 12282290339) (lf 12282290339)) (lf 9445602264933327044768) (lf 1826911) (lf 8389492796))) (node (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 129207314800843) (lf 1892455)) (node (node (lf 48930482233365) (lf 16912523388) (lf 48930482233365) (lf 48930482233365)) (lf 66524279136309) (lf 6107586627) (lf 62129722712109)) (node (node (lf 53328528777241) (lf 12080021528) (lf 53328528777241) (lf 53328528777241)) (lf 9298010295745849426076) (lf 51133398212635) (lf 62129722499121)) (node (node (lf 15637815463) (lf 126458065109076) (lf 15637815463) (lf 15637815463)) (lf 55531042021443) (lf 6376054815) (lf 141303956250849))))) (node (node (node (node (node (lf 548899) (lf 1157563659344281792) (lf 548899) (lf 548899)) (node (lf 12416491657) (lf 119861129461846) (lf 12416491657) (lf 12416491657)) (lf 14295802051) (lf 123710025162911)) (node (node (lf 663569) (lf 3211591) (lf 663569) (lf 663569)) (lf 62126769446959) (lf 1679437) (lf 495453140528414758)) (node (node (lf 3246879176145877778440) (lf 1105944) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 66524816023605) (lf 48933972369429) (lf 68726792478765)) (node (node (lf 87046201075363972919820304) (lf 14362001432) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356211743) (lf 414381199000682522) (lf 508967238012370992))) (node (node (node (lf 565253) (lf 3178765) (lf 565253) (lf 565253)) (node (lf 102815948431523) (lf 126458870415456) (lf 102815948431523) (lf 102815948431523)) (lf 14430036163) (lf 123710025212113)) (node (node (lf 10134659219) (lf 3211625) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 15906513101) (lf 66528037642343)) (node (node (lf 4093878299) (lf 15033491552) (lf 4093878299) (lf 4093878299)) (lf 33539064487963) (lf 120960776315028) (lf 130307900350637)) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (lf 864796144299327646) (lf 68725987057749) (lf 6577340466))) (node (node (node (lf 368657) (lf 3162395) (lf 368657) (lf 368657)) (node (lf 4094009381) (lf 138554169589866) (lf 4094009381) (lf 4094009381)) (lf 15638077637) (lf 6778806339)) (node (node (lf 117110136283283) (lf 12080021509) (lf 117110136283283) (lf 117110136283283)) (lf 270246767524986900) (lf 16040714443) (lf 16175145189)) (node (node (lf 12684861589) (lf 12080783412) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 999917878962077846) (lf 62129856929895)) (node (node (lf 15369347237) (lf 136351656640566) (lf 15369347237) (lf 15369347237)) (lf 141300197744801) (lf 123709890928797) (lf 1153058409375531192))) (node (node (node (lf 647215) (lf 3244331) (lf 647215) (lf 647215)) (lf 3154468903) (lf 58829979639883) (lf 486445941139456036)) (node (node (lf 118209782145171) (lf 15301640197) (lf 118209782145171) (lf 118209782145171)) (lf 279253416822489110) (lf 16174948557) (lf 486447590205374506)) (node (node (lf 12819095707) (lf 15302008932) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 15101272279) (lf 132507192090799)) (node (node (lf 100617059360931) (lf 123158187999296) (lf 100617059360931) (lf 100617059360931)) (lf 6644342851) (lf 53332690001999) (lf 16980484317)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 1044931881714614408) (lf 128657222615126) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14295867589) (lf 1008928926708973726)) (node (node (lf 1712273) (lf 3244363) (lf 1712273) (lf 1712273)) (lf 132503030849709) (lf 5436448837) (lf 495452590436827174)) (node (node (lf 50031738740763) (lf 12214919222) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719541) (lf 51133264076821) (lf 68727060930637)) (node (node (lf 864779649745649808) (lf 15435874328) (lf 864779649745649808) (lf 864779649745649808)) (lf 4228341815) (lf 999920078253801626) (lf 141303419363537))) (node (node (node (lf 1613957) (lf 3293453) (lf 1613957) (lf 1613957)) (node (lf 837765199746654370) (lf 138553498501216) (lf 837765199746654370) (lf 837765199746654370)) (lf 15503909063) (lf 123710025113761)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 8707854109071898132676) (lf 132506789404901)) (node (node (lf 6241394717) (lf 15436144742) (lf 6241394717) (lf 6241394717)) (lf 279256166205571098) (lf 1761367) (lf 132507057823949)) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 68725718556749) (lf 8121024568))) (node (node (node (lf 1286289) (lf 3277089) (lf 1286289) (lf 1286289)) (lf 15906218155) (lf 15637979273) (lf 6913024035)) (node (node (lf 954862087519248516) (lf 12482723845) (lf 954862087519248516) (lf 954862087519248516)) (lf 103916265447573) (lf 8781650092566125297862) (lf 16712081641)) (node (node (lf 1302559) (lf 12483436602) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 66526426882133) (lf 62129856897071)) (node (node (lf 1368103) (lf 117660227125306) (lf 1368103) (lf 1368103)) (lf 141300197728433) (lf 139103053717661) (lf 1925339))) (node (node (node (lf 1695889) (lf 3244337) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 15704342533) (lf 18143619768341) (lf 18143619768341)) (lf 104465954168982) (lf 5839167571) (lf 131407546245291)) (node (node (lf 14966841503) (lf 15704662122) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 136904298930389) (lf 131407411994799)) (node (node (lf 8486322024707295297670) (lf 131954281152576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5570650179) (lf 6510338079) (lf 1153060608667254972)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (lf 8412670172895966150788) (lf 1843297)) (node (node (lf 3422724115) (lf 3211601) (lf 3422724115) (lf 3422724115)) (lf 12953460909) (lf 7315497029) (lf 130857454854310)) (node (node (lf 87421711769747) (lf 12886007872) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184567) (lf 396363501956268052) (lf 110016382146554406048989228)) (node (node (lf 2617548835) (lf 16912449560) (lf 2617548835) (lf 2617548835)) (lf 106115691405495) (lf 68725987057755) (lf 9445818464107210014896))) (node (node (node (lf 319495) (lf 3244303) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 136354743648356) (lf 1417261) (lf 1417261)) (lf 8486466157489704943750) (lf 9445746397716005191888)) (node (node (lf 29139004497941) (lf 1105925) (lf 29139004497941) (lf 29139004497941)) (lf 31339638579237) (lf 6376005711) (lf 136905372803303)) (node (node (lf 3394471143134332141588) (lf 16107233392) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 1548349) (lf 396364601467912214) (lf 139104127590605)) (node (node (lf 10773348923200854310916) (lf 116560447045686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 292768064666468384) (lf 123709890977997) (lf 141303956185305))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 1044949476048404616) (lf 59930430972003)) (node (node (lf 47830433718291) (lf 14227767301) (lf 47830433718291) (lf 47830433718291)) (lf 101167217803412) (lf 12396644407632502292496) (lf 1925227)) (node (node (lf 2080595991) (lf 14228267092) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 66526426882073) (lf 61030076833871)) (node (node (lf 10846928735012479320070) (lf 126456320278586) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9445602264933595545776) (lf 9298167940976811278492) (lf 2072701))) (node (node (node (lf 1433759) (lf 3211577) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 129206375243971) (lf 127558718357668)) (node (node (lf 48930482233367) (lf 16643981317) (lf 48930482233367) (lf 48930482233367)) (lf 1515577) (lf 6107619411) (lf 62129722712165)) (node (node (lf 53328528793625) (lf 16644186232) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808194401697964) (lf 1794139) (lf 1076488969238724782)) (node (node (lf 15637733541) (lf 119860995244116) (lf 15637733541) (lf 15637733541)) (lf 13624729795) (lf 6376087631) (lf 141304224686305)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 131956025983066) (lf 58827831861283) (lf 58827831861283)) (lf 56630687948871) (lf 436900847076114464)) (node (node (lf 5570224147) (lf 3277149) (lf 5570224147) (lf 5570224147)) (lf 8855301943827497320592) (lf 14832738507) (lf 130857387475110)) (node (node (lf 120407194820755) (lf 14362402902) (lf 120407194820755) (lf 120407194820755)) (lf 16711622837) (lf 121510599237781) (lf 132507057873101)) (node (node (lf 3422871587) (lf 116560312827956) (lf 3422871587) (lf 3422871587)) (lf 106115691372703) (lf 51133398294557) (lf 9445818463007429755056))) (node (node (node (lf 1368199) (lf 3178773) (lf 1368199) (lf 1368199)) (node (lf 7315234859) (lf 136354877866086) (lf 7315234859) (lf 7315234859)) (lf 13356277897) (lf 9445746397715736690848)) (node (node (lf 83417800140907063963435012) (lf 1089553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 29140480991253) (lf 14966989007) (lf 16712016103)) (node (node (lf 14832345243) (lf 16912539772) (lf 14832345243) (lf 14832345243)) (lf 68723839311931) (lf 122609976533143) (lf 8855504637150434525356)) (node (node (lf 99517413499043) (lf 125356540198966) (lf 99517413499043) (lf 99517413499043)) (lf 106115691421857) (lf 139103053766869) (lf 140754200363192))) (node (node (node (lf 253969) (lf 3227943) (lf 253969) (lf 253969)) (lf 1433647) (lf 1663051) (lf 59930430971941)) (node (node (lf 47832446984211) (lf 14630469637) (lf 47832446984211) (lf 47832446984211)) (lf 279253966913945638) (lf 15101206735) (lf 59930565173291)) (node (node (lf 10805829783) (lf 14630920282) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 66526963769369) (lf 7449927759)) (node (node (lf 15503515811) (lf 138550948364346) (lf 15503515811) (lf 15503515811)) (lf 9445602263833815416992) (lf 53332690034775) (lf 8389361724))) (node (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 981897982156300482) (lf 57731273482279)) (node (node (lf 48932092846101) (lf 1187847) (lf 48932092846101) (lf 48932092846101)) (lf 35737953558553) (lf 6107586579) (lf 68726792478821)) (node (node (lf 53330676293661) (lf 12214255640) (lf 53330676293661) (lf 53330676293661)) (lf 1564735) (lf 50033349713947) (lf 62129454063665)) (node (node (lf 12416508041) (lf 128657088397396) (lf 12416508041) (lf 12416508041)) (lf 55531042086981) (lf 123710025195735) (lf 141303956250817))))))
set_option maxRecDepth 524288 in
private def p2473924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef259fc1c90d8e1c6c33a4b3b87822daa593c8e311ee0c2c5934b3786362cda57dc31b15f52c66013802316312cce1ad82d2964f2b5c3d84ab986360a741ea483d91c623dc56b83030f61207e034881f1079238e55c88e315ae2c9a598c34506592c9e5938b2d167d2c9e17b87c30d421afc3658aed91d62b6c4734ad195a2233a471cab901ba232c0688ad715da2c9c47188d3062e2bda471cb4103022ddc4714b2796e2232a576c8cb15da238c40087f311a623ec59988c706262cc2576c8cb15da1eec5a0818111a61fd45b988fb119e2c9c4638b3b15fd2bb64658b410302234c3fa831711f62dcc4678b27118e2bb43e14b27804a2aba576c31715fe2acc1e081f705a52ae646d8ab90ad60bdc5974ab991b615ac5a388db0ad62ae45ac88d29573236c2b588db15ae034457688d7164e2ae44714b4386261f0a593c023004206040844aed91b62b5c0688aa50a8a009c0128023004210bc47581090302238c3f987fd0c5223ec47985250826239c32187090cd52b5e07b8b2711b62b5c47b8b4315da234a5a4c72f00b92d160f082f495db2d24068855f11c6157446b80f90a9622f445b8543156e1324303807d085e23ac00f8b4511e613ac14a87af0d421a943cf88e70e5e1cc4576818d00b92d26068855f11c6157446b80f910062d144794b4395ae23dc06888db0abe238c2ae88d70a960ebc5c28b49168623ec068855d11ae03e407b8ab7085e23ac1da87af069e2d4c4634b8591b6034445e88b706fe0e244658ab70a860bd4264860703c201f25a4c8f70abe238c2ae88d70a962d225c1c317165d2b5e56b88cb0a962c2618c8b2e95af03e456b8b09118d2b5e2a58027004a2b8c35086cb0d7e239c56b88ea9703104c33943bd877a1eb256fc7330f3d0ef645e801f0d421a9c3528adf11e6239c1b4836b077a138402e8b7f8e5e1e7a5aec73316b92df63a68b7b8c861a125bcc6430d152dde2b78b2d11ad2dd6321874d0d461a1a5b9c39705dd2dbe0f28696964f037446580d1004a008c2a585570aaa03e447b88e316e220043f98b6f11a623ec1bf8b23164d2dc618c87c096df20043f988d311f60ed41a78b01118d2db6217869496d71eb456fc6a515bd2da613e807c96cf165c30e4b658d6e1ef25b1c3130f812d8618e87c0968b2d1455b4ab99572237c5afc5ff0a852d7639a805c96b70c843e04b598daa2d5e19087c296ab1b3c3de4b538d421a9453088e696a31d543474b4f8b862d36207852496970aa416f4b49804e009455b8543085e18a447585250826239c3528ad6968f1b543de4b45885e29c4475486b90d6211e45988469687152c45e855d0abe235c47185c50a4a149c55b85430872181c3208141031d2d06011802102112cfe2b888d696770c5c1cb88cf0ffe0f044798025155e231c5598b3b05a52cf62b887c2967700940f281c911d6239c38486a315552ce623783f8966f0a741ee4b3585a219e2593cb27118d2cce0128023164d2cc659688d70ade2cbe36a87c2965b009c0118b24965715cc3e04b2983921b3433a4b27869e0b32592c4ef0a2d2c8e18982ee96430cfc3ef4b1f8816149239cc73900b92c7635f8b1b86421efa58cc5a70a352c5e0d48230962b15a4589c8010f792c462b287c09573009c0118ab8961f0c743df4b0d8ad61ef2585c56b15c52c260128023160f0a841644b0586422c0e36a8ae496031b545714aff861e0bba57ec60b0a912bee14e83de95f31fd457bc6d50f7d2bd6012802305992bce1908af1853a084a577c56915610dbe1b7805c95db22f445b801f0ace13ac401879d0c7e19043cf86050c0e1cbc398807d00ba0a040a583da95d70c441784ae98fea1f02573c4190a892b962b587c295c70c7c3e14ae18c961d543424adf95ba239a56dc64315b52b760e482d295b7009c012866895b3165c3ef4ad78c8619a242fc8b110bd2b563fa8ad3862e1efa568c2a3159f009401182c8959b10bc55b4acb88322ada564c41308b92b1e35887bc958b15c43de44bb883e14cc25d868495870c74560c7ff0f7d2afe217869a957b192c3d345f189ee17c420f853295770c3c55a4ab989e2145a55bc5630a892ad61b683de95670c4c1784ab18ffa1ef254cc42f15312abe151834505892ab632684f90f4d2aae32186669553031c2934aa789e21e9a552c5650a852a8e15082c7076a03bc1704aa184c2088254fc88b116621fa54ec6770cea12ac398805c9523132c5484a9b8c8a1bdc3724a998d7e1a6a54bc76900f92a5632286ff0dc52a4e37f8a7895230a0403e4a8f81c2037c5454a8d931602ec4d24a8b83a6075453aca7500112a260578514950f02bc1644a8587fa1992541c0dd05c129f600481b314f920d641a8829809a205640a882895031d1c343480f901e002253fc00914fb013440788b3104d1cae35486668e531cac394805c94f71c2453cc34f0fb929de217854094eb01a440988b5106929ce41a806894e31a9c3d74a6f885e29b60f2869a94d71aa43d74a69949e1ec2533c1bb05ad299618087b094c71a9c3d64a618826297e0e4867694bb26a435389ac94b727f43538a0094b3104c2924a5785fa0c044ce4a5594a628dc51f86a31491294e5298a310d4e28d2529c6a50d5228f2528ca0b0aa62892527ca4f14a227d42a989f894a315642a78a08949f280c509854d1459) (ReplayFast.packedGroup 6 0x22421786bd0ad6116a623c55b1853060430e4c1d839e083c4a181af16c702ec1644ab596c6255c2c886250c5217fc4af84f1156a25dc3e087bd187e0c7c4a386c9183a25ac4b386430d4230a2622c2a10f4d30a63a6808f0112250c05d851918521a12621c74d0d0d30fe35e87bc956b16444ab8b630bfe257c2788ab5187e251a620c71d0eed30fe4a18c318aba2f0a55ac9570c522ad46184c3d811a022c036806b15760eb41ed4ab5987a252c61b808d01160bdc1808ab512a530f655d8c3b92a6250c61cc55d177d30de3d88c358aba250a619c04f1182039c0664abb811a022c55d4c3196c6014c02785db0bfe17625b1c06f00d6184c3128b62985f0c4c4a34c2d8616250a5b1c95716c625dc4a1895b0a9e023404487ad0f621a8417b8309128e1edc10a896b039230144b34c25866e1f7a5b1c95b12ae17742c88c250c52250c5b18947185715445e24b6389de2d8c4a58943184703746114c2987f6309e20c8454984b01bc03586129847154429a4c2189de14d260fc0dd0a6930763678972983713bc2894c19811a022418c837097cb191437b866697c70c64178451f8a3e250a3ddc45707f6145a28fc6610a961eec28f897b17ca2f8c4bb4c17863e1efa5f1c57312c62f8c3ed4c118bd2186a5f5c4ef0a292f8e2d38be297cb25bc32286670d421a944b587b10f6f023404482f706062f1a28fc54b015e1eec5f287b70a3e258c3e5895f17d6255c2908c10982b07ac34d4c11811a023c4b7854b0cc2258c5f589570c8a01bc03686670d421e743bb8c11182715c44bb4c118d42152c047808d01121ec422b82f70d26084a28fc51f0f96257a28fc08f011601bc03585771822147c2b086150c7930462bb80af0a96023c045806f00d6255c27885670c2a18f42c885148f6f2f943db80af0caa152c02980510e7e1fbc3e585910a3e257c4ab84f10a292f964b787bb015e198432287cb12be2f944b187f30fee25dc395897297cb19142a58be512e62fac4ab85710e5625da5f5c4f10b2614523ddc54b12de1bfc37b897b12e61eec5f2c7f10ff225dc4a98bbf86161ec23ddc6f512de1bdc4b9808f011a01bc0368bbe8f6f25bc2a587b712ee2fac37f897b18220b4416787bb17c930463db8977066e02bc3308c1097d71edc4bb8337015e19845f58c11928e0c241664beb92de191416882cf0f76199a5f2c36d12a60c2c3d947bb811a022435082148f6f2fac4b78c110f6e1bd437b8be48f6f0234044804f1182304c3dd87b70ae2085416880ce982719844b7864518261a843334c13809e23042b880cf059e1efa608c0af0a9625ec2b9896317c6303e27785a70a2930361508bdc981703744a14c0985520b82603c08d01120c6410a4c058d4a1eb2601c6a10f59300618783de97ff0bdc3d84bfd89f2203a5fdc0dd17f30e041704bbf977e1e6c35c877697ef2cec4b14bf58fee1fba5f9c18117e30e0c1da4bef89e613d453f4bed8c8a1c041ff866497d715ac4ad4be98d6e1fc43df4be597ca25ca5dfc08f011a1bd437b8bbe97cf1bfc3ee4be5811e0234037806d0fe21e7c3cd86b70eed1a2615487a68cc306bc4b78645011a0224344896b0cc225dc35f820f042a079418f894b128e0a842b5895b0f4e13bc5f1c57112ad2f761c482de8cc31a244b581af12de0234044866117ba085417b8be18a961ec25efc6450dee1aa43324bdd8c8a1a8435d86650dee25ca409c8b5102520d641a80688cc3152c33087ac979f15b44ab468992de191434489730dee1a8c0d7854b0cca2f741fd867d011e0234044806f00da240c2b586d5041e085422b8319179d2f6615082e08d1306bc2a58bd90d122f7c3dd8bdc891b1ba4372848d08d52f7e2a5808d011208543db8bdd8f5a25da5ddc31f04291a2633e808f011a01bc0368bd90d121bd45dd4bdb816e0b1a5ecc1af0a96023404486a10d4a198410a8977063e15c42b5894712ae256c4a18bd781762c92344c1af12de191433283fb0d112f563aa868697a706043104bd186720ed2344c08f011a0224369879d041e115c3a281cf08321a225e7c1ef003610da5e6c30705460ce41624bcb89de17a42994bc98d821a52413c82700992f1e10981e512952f162778bc381761452408c54b0f59203e408880e97830bdc19b83df12a52efe3cf8972977b0d3c3ef4bbb8eee1e6a5dcc0bb058d2ede10d821f0b061604086811108d2118c53f4bb58d722a5c34a4bb38c8a2ec637f8664911722cc445437987ea127420b437786f2015c1bb4baf866e0f7a5bfc4e916fd2eb618a837183ca084a1b7c37106dd2eae3b581e90d2d2ea618a82ec974f1de42178a54974b06342e5863a970f10d45c34ba3895a01742e58742974315ac2b98a08973f12a420b4b9d8ed61e725cdc08b011e256c4b185690c7d2e6650586a314192e5e3e585e314412e560af816b07b52e4e1b682d4972310b434a4b8f8c0a18da54bc76b152d2e3614e83d697170c1c3d84b898f3e09d43ca4b878ed21a525c2c6f50ce52dde2ef861c96e3106434f4b6b839e0b7a5acc8ef0dfe239a5a9c1cf0d2d2d060e782f09677169c3ed4b27877a230a583cb0711952b5e0e486c70ce9238e2b68526877b2b5c47188f7077a20f618487b0877b238c47b883d11962c9c46980d1118e2bfc45e88b7073e0e7403e830f05e22b5c0f288eb1676)) (q (ReplayFast.packedGroup 6 0x17a44a18555185130ce4b78b9b186625ec4b986f918cb16443ed4c338bae115404780890b7216fc4b1895709de15342f48ca49577014c55d4b9b80a619bc55dc04f0ae615c42ed466f8f9611522ebc4550f9619bc2eb897712b6013c02985650ad2176a337c455157618944ad866f1296251c150854301a2250c17d8c3305c119be5cd85d712ee18944ad854315761644632866f0a5130ce1c787d3129d2d863ff8b608cdf25ec18f87c305ae320c3378966973718942eb897712f6023c045804f00a616442ed863f0ffa20044b9895316af3134590896f0fa2253a55dc95b0bae25dc22a86250b222aec30b85b50ad22e6c2a188011866254c4bd8051009e2ef44a3831305aa1f4c1bd4abb92b6175c4bb8625009e014c2c885db0aca150455d897b0aca254c5ab8c4b8f821f0c367880a96af0c4c6364abb8aca0c5c3e087ff16ae31244b9841912d62df463489668baf256c312804f00a62aec65087ad0bae176c625896b1877158c53b45d78c4a023c0458c9508aa16d44ab85d712e6200c61d4ca188aa250c2af855d12c616d44ab4c958ace18fa55dc4550b7e255c4ad85d712e6250c55d87f9189f30e44a94abb88aa16e44b185bf12ae156455d87b098971a944b38563178d175e2eb856308aa1f2c2eb804f00a6159c2ed45d7989e250c2eb8957188315743d645d788aa16d44b1851d8abe1eb222ac625011e022c02780530a3a11544ab85d30bb218fc64a87fb187625da22ac45512ce147431285d70b8a258c6258977188225cc3548ca112d6190c3a687ad0aa6256c34284190a81328653b8ca112b5310628e86251882329c53b895a994f310435c8c4b12ee175c2e289630aa6257c2ef84f70a3a023c0448ca58a66106422d4ca3811e0224481806f08b61174203843698831b4c625897712d611544b386a50bae31043fc8c9912a532862a987ac993330b43d74c5d811e02343a287550f361c744b74c4b8bae312c22a851d193225cc5b286d11883023c046806d00de3174620879e993b190c3d34c9992ce023c0448c3f12d6325c20c8c989897175c22a89670a3a18943f88973193a256c2a08419192e312a64ec5d70b8a258c4af85e30a3a13dc64e84190a66327e2aa8942993b023c0448c998daa116a64bc6a316f9320635e87c28baf11544b3851d0c4a023c045804f00a616444bd85d70c7e325c64088030ffa254c6168976992f1894047851d0116013c02985d70c7e11542c88c9712ee3264350897b08aa259c2c88a6b0d4a25cc4b587db1937023c04686f50dfe1e643b1896e992f25ec64b896699331894047851d0116013c02985d70c7e25ec22a89670b221ebc4bb8c978ffa3202649c1df0d2d322e358869688ab147422a8053009e17643668c9098d31b246484c358e9a25ca5e3c6a119211156645845512e61b1462e445598d2324c4bb851d08aa17143fd895712a62f1c4ad8c4f186a1eb2627c08f01121a843538c4f08b52f1e04680890a9e1eb43d886a10d4e0bdc1808bc712d5115628e804f00a611542e94c6999161474312808f0116013c029863f0ba631a44b9845588aa3242634c08f011a31a222ac6a108aa1acc4b544558e9a023c044841308aa1064342864b0f9225ba649c6c9192532563f9863e9927147402780530f7a1fcc2e98c918826023c044845c9917322c3e4806d00de1dd2647c6b31701322e28e8625011e022c02780530e5a322c2e98c8d8d8a2e02645c7f70c7d32260e486b50ced304e1fd85128a3b1474609857312ed3216362879e98fb19143334837906e01a2609c54b18261ec2638c6af0ce5304e28e8633182631be4a18abb86160c0c184895312962aec4a34c1385ee1474319859112f631dc4a1830b12a514764af804f00a6174c609851d0ac6258c2f1854b12b613dc04780890a661064601845698d31cb43cd4c09871e3022632c06b1206031c0754c4d8df21f6a605c0af058d2eb60d78666962313dc60f4ac998160b8255acbad12d518963128ab500de01ac30985b50c29189655a8c7118fa189458889768c4b31f46388c6f129631a44bd8ab50b2231345648c770c4a254c632896298fb31c4634897b156a164417b8c8512ee158c564cc7d12e629ac564896698fb31f4643c6a10f5d31f6047808d18f92b2604780890f5e1a845644c858aca1ef4365896719071b3c640c97318ff1c243ed4c7380d6240c05380ea98e301bc0358c7296af1a845ab4c6f98d225ec2c8806f00d631bc4bb8c7105ee30b44a98c7318ef02340458c2507bd31c6638897318d225ec63789770b22023c04687b10f5e1a8463b8c7d8f3e31e637a87da98ef31bc4bb862918eb31d44b14c7198d225ec2c88c710c5231e463b4c7b868a1f7a63ccc79062a254a63ccbbd0622251a63bc08d01161f7c3ed83370df20f7c4b789530fa20cfc4a74c7180de01ac6384c758abe250a637cab500de01ac2b28c6f0f8231ce3148c718b161842637cc6912f6164418b831312a631b65de894698d71f0c18b880a98d32ad4037806b0b7e17143084c678e8e192c3424c6598c2250a573c0d115cd318e15082c498c3157c5df4ab580a6013c55a858b0ba5317e2ac87ac98bb023c046879d0fd61e6262dc7f118b31b3c5864c578d521eb262ac56b1611314e18c87c298a31bd43324c4f885e25aa626c3031285312e4b58c49811e) (q (ReplayFast.packedGroup 6 0x33860e784190d3533565c186a112ae23644fe8d4319c20cdc1b0835f06ba281402e8cf91406296c352829d09ce33544fd4cf98d420c8467c8a01053a139c3cf872f0e3e27ec689cbe713fd33e63518ceb13f533866a181fd136e27f45c186a112ae236467c8a0314b61a9414e89fb07b6335c4c28ce11a9933e65c186a116351f1667c867a87970f2c5c186a112ae23643e989f71636280c689835f06ba017469c8b6d0d2a27d420c84f70be61f142994d3994b60a746a84d138f9a28145c186a107962c6c501891b12ae344c14e82911402296c68686970d2a27e40fc842d1a920f62689c1fd136e0f2c5c186a107ae0bdc190831b140626144cf8d390d42296c66c8d4c8797344c1e5829d14020a5c5c186a11a7a280c35489fb0fa21f3434b81f10cee19d420887409a7f104433b4a6994d2280a69ec3cb053a34fa689c3cb053a28045c18a5b1a7a280a66bc2f705fa344a1e5cb830d42352c19b836107960f445028cd714021f4467e89fe9aa31a844ab88d913fa296c35284e713f61cf43cc4d4b9a822e0c3508d431a96200c4fc87d30d2a27dc20c842f0bc627d45278d169a9f157c41e4d4b9a862e0c35081fd136e352c18d89851a72267a6a6cd3113f1352e6a18d4117061a8448d895707aa1f3434b8695100a078c2168d49831601f26a3c7c50f6135160e386749a8735045018b8314b6200c4fc8d3303fa26dc5c189fd0d4a27ec668899f05fa34bc4fc4d418ffe34fe5008d3d8fea28144008d0d13f134ee1908af69a731a5c34a81cf085e34044fa4d3793ea34d62ab87b09a670bdc6974d318abe1ec2697c7b11a5b157c4c24d2b88120fe2694c4110cf5349e27b89f49a4b1c7c390805c906720cc0344d23849e08c2690c5ad1a3f0d5c3ef4d1d816e0d5c1634d1b82660b1a417c04d114620ba68cc5f31a2f13dc2994d158b2e27da689ccd1133d344614282149a1f058c1ee4d01854203746804d0d8fa61f444fb89ff0b2e3132672c95711b23392685c64313f5204e409800897072e0c1908a031a130bdc3d748158516013440a886c910322c44404d0784ca098c16f4ce38f4a307a5c1c1fd136e338c4c28b831406155c18187b297072e0c57b4d058dee27fa681c44d0ced340617d82e299ff165c3ed4cf9835e0b12621c0dd13092e0e671852f170633e40fe89b719c6200462189f9130a17a43e98b1113ed2e0e5c18a0299fb1be43ee4cfb866e1f72621c54b0f852df63848b7d110222c45558c430fba1e0c43781d5048e0a2a67ccce30daa280c2978b8299ef0f5c1ee835f02c606425dac42f07aa2ed40b1854899eb074c327868699e7255c46c833706c20d7c1ae82c5140a01740d784110fba1bd433d4ce5866e0d841af835d140a017427387dd0dea1e7a671c98503fa26dc6718ce5140533c6204867299df073c1094ce989d61e7a672c3030f5d338e58189f496fb1d34321866516fa1e0424783e308013386275818d19a933760ae81390321334e2ab87ac97071eb43e2ccdf140507f618a895705da07944fe8cd3140607f467186a1170633ac3e289fb0d4628042b9829d19b92e0e67089f5062a2dcc6698a0317063392671cce113ea0c545b98cd314060bb45c181e513fa073c0688ce319d633a45008ced8da21efa675c6cb0f7d33a618a82ed039e07944fe8c4313f5339e38487dc83fb33844fa831516e6334c5018b8302be07f435087bf062a2dcc672c0d1100227e42f485350fa6336a0fecce113ea0c545b98cd314060bb45c181e513fa073c0688ce307ba07f43df4ce38ffe200450089f90e9a17a429a87a10d0d338618a8cd31606280a66ec3dd07ae050c0c84b838a962e0a669c31505da07740f08b7319a6337466fc9f50aae261266ec54b1236255c46c80e901ce261403e801d0abe10c44fc86050a81336e27b89f699b3200c275879c99af255c46c83dd07aa1fe419b835f06ba28143ee805d0dea139c3cc4cd3862a0bb40f289fd0f5a1a944fd8cd3133e20f44c24cd58e7a1e7a669c31519a30d6c56e4ccf882219ca5a4c2f705fa267c1ad83d48e7b1cc45a4473b8e76016c39e488591662212621c643188533360f282ec99970aa41c7832c999307ac17a4cc780b2015c39f43a7885a1a6a1d2c3a700ee0e92662c3a31521330e13d82309983173c2e6805c997f17242e5805c997b179c31084b50a6532ee0b783a89973153460d4cb78d4a1eba65ac2d705a6051c0664cb393b20cfc4f64cb185520e0416f4caf8da2305a656c1bd0ce92da601f8b68995700ac017852899531b0c33d4ca785460a844d94ca18aca149a641c6430c8a28ea419c8b3106531b61fa848098d315c45104c27805600bc2954b9b85460b1255dc70d0ccd013e2eb804f08aa16fc4ab85b912c617a42c884ef0a9a145429a861d01de250a2edc0ef17d5013e02785710bb625cc2eb8b9b009e14bc481c6cf194518ce37f87da8bb7175c5cd896b12f6013c55d852f0c6630cc4b386430e12240c2ed83fb0cc9240e5cd896b0bae013c55d852f16fa18ce3508ca28bb7023c0448c2680a71a8c332404f92f61894047808b009e014c2ed86330ae618fa319c5d7173614bc0478089120601bc2c886330ffa25cc6348c7f12cd31a6364845d08b6102421b4c338ae231a25cdcb9b0f9e11525cdc6bd1736175c2c887bd18661ff43ff896312a6) (ReplayFast.packedGroup 6 0x23c646e890e9183236448548bb91aa241a45bc8cd120122d647e88b69167239445a48b191f222ca457c8f1116122a646488ae91472314454489d91da228a44dc8e911392246468889a911b2384448407d918201f243ec8bf111900ee014803a806322e40184081803e21f2021c0810066010a03ec8bb00f9005600a807c8027004c03e4011802201f200ec9370039243e48f801c9217246c00e4907922e0072480c90f003922de49f801c916b249c00e48b392760072458c933003922be485801c9153241c00e48a3925e007244ec92b0039226e489801c9123248c00e488d92020072039c073003901c6038801c8083010400e403f807e007201dc03b003900c6018801c90fb22dc00e407580ea007201ec03d0039013643e804c801321f4004487390fa21ca42cc87d10b1209643e8824908b21f44224069914601a240dc8a3103521d64518890905b22bc416481d915e207240cc8af1031205e458881690cb22c4454485591622152420c8b11081208e458882290c722d4446485b916a2192429c8b510a520c64598830907722cc43148399166216a280c89d0a0120c644d8500856721d41594069907601a2416c83900d10136418804c905720ac026481d905a0132004c81d0011206e40d8008903320640044817902e002267cc6a114c133de209867695470bec5514a8f806a2a3a545c037151530f61b68c3c920715c44814b518c962d42662c041198933763658b1a974b1fec5d24b8b8aa62e2a146c0850519060e0418182830f020c0c3418581060612060c02301810a2e042828a836b00940da41b7804a06da0ecc03703b1075e01b81d6884300e421044238072108a201c02708051006013840089af021c26b44d9810e1362021c021008502fe01180be99ab1b245724cd1863a2cca636c31b19a1306635f8c18973f00bc5cf4437808210da276c08f09d9032e01580ca819b00ac066418f8116063a0c9c08b03252a8611c8aa08323022c0c84a9180822a42075c03d01d503b601e80ec819f00ac067429f811a0a7a0f7c03f03dd105e0178416839b00b40e64bb5811633725c1c49d18d90de6017837896fb1b2c3e14a978aae307a534c181060a0ed23e2c5530f610f2e17e87b083fb0a841e541fb83f6246c4ab8399073601f40fe8a690f8a0a7454b86bb09c21e723e2c1fd03f60e5c4db891b12ae0e641cd807d06fe1f1417b832107860c6c5018985133e0a8469889f909be344a3e2ca011706280c53481fb072e26dc48d895707320e6c03e837f0f8a33544fd4a6994d227f40fe81fb072e26dc48d895707320e6c03e837f16fa27e42718bb5140633e467b83c3063626144cf82a11a270b843d880dd0a9627d4302863e99ef33e448d895703f60e641cd807d053a33dc3d7895711b21a843528cd70e7a27ea67cc1fb072e0f461e889b699ef0d7c0c683de976b0c846764b7d96fa0bdc1908bb496fb27f40fd8397136e33dc5018b7d19f133de53481fd19d9339626684bf0f39335e3cb84c10f3d29a65c18a0313fa29a45004b839a7607f60fd8b8303fa1aec4ab891b07362a5c1cc8b9100f92e0e0fd83c51a82280c0fe891b12ae0e641cd807d072e26dc1bf8b8319ab1ad46688cd7133e0a842168b6b96d61a6a5c1c9fb1a8228040fd8397136e280c3e2c3d114d507f60fd8397136e07f450187c513f6335c5c1880313f22ed66978a029707296c3d747c583fa27f43e2880313f22df65018d2d18091f164fe81fb140207f43e28a0294d307ec3e2c397136e29c41e8c303130907f64fe81fb078a0e5c4db837f075e255446b87ff0fea280450281fd13f61b2c668899f05422b944fa83cb930a0f2617d8a8283fb1d343518b7c83f72ed453483c905220a741ad899f03fa26dc150835d12ae23641af805d066e0f4466a83cb17061a8467289fb19d6104450182fd03f6132c3ba87250f8907ee208869b03f607c467b4ce594d20a7450083d119aa2e0c3548b1d140529a65da83d119aa2e0c3508b1d140629a44fd86a919ca2802534c3d119aa2c745da835d12ae23641af805d06b6267c5c186a103fa10445348985136e280c17e8d13085e34da689c4110d3607cc0ff8cf78cf6129c22b4a6987a2335458e8a69176a0d6c4cf81fd136e280c17e835d12ae23641af805d19aa2e0c35084e51a7233ce217856708a529a61e883dd19aa2c745da835b133e07f44db8a0305fa0d7c4ab8a69085e064467b815f0a912ed666a83cb17061a846798bb5053a0a440fc83a70fa21dd25dac3cb19aa0f441ed8b830d422c7467982f71a2628045da87d11a79344e48d8957152e2e540b18d391a1b10bc2a44bb593f21f345da4cf392ae2e0c3508cd507a22c7450181fd136e246c46c83d707b20a74148829714021aa44fd8cd719e606340c5805d00fa1044272842d08a6159c69c4cf387a20f5c14e89f90f9a28045dacd0d14092d260fa845687a32ed45c183cb19aa0cdc1e78361140a35040fe89b714060f445a48d1313f60d6c4cf82a10d4233ca689ca030d5228043b18d12976b35045018d47100627e46998a0312ae246c66a83cb152e0a740fe89b707aa057c4c28bb5060629a26a3cd41140633541e58b830d4207f44db8a010d5227ec66b87d10f9a201469ecd3d0eea10b42668d391a87159c2a04d3d84fe2afc69ccd47140533e64fd8cd71a5d)))) (q (q (ReplayFast.packedGroup 6 0x29d2765c37306ea0172764c5931785397e27785511cbd3b1e275845a886f0fcc21b4ec58aaa179c6a34ec384ce06741104ec1839219d275fc2e11d5a0e1c4194ebd8cce1e8c162416382c6063a75dc48908013ae60e487270e4a0b4c16b814700b922ce4b18013002222ca53ec1b114f93ade1aa8eb58e2a1f72759c649054a1e9a758c31305d92b6e3a686a30c861c24555866515b62dd43ed87dd0e721e0c1238197092a098c09a8829105e21b442b828b14f206d2757c345058d3ab6170826b05c53aae0f2831904213aa605882a7058d38163ff8e049503192c5404ea7881e3902752c013002a00f2751c7630d2d3a86015802f0a592e3e2718b8e9d3f15bc7004e9d87f6149274dc6b90f293a6620a8c709d2f17cc5054e9589d61902749c4e90c813a362ee8e8c9d2313c42c14e8f814e032a746c4eb0c6d3a2e26687768477066411d82229d1315cc73f4e878aba20f2742c19b036d3a0e3a68738826f043409b4e818c9a1e9a73fc8011c0139f6088810d018139ee1828bb89cf316d42934e7789e22af273ac54f0f5939ce30386051b691ce604380850f0d1cde39b87389cdb050432046258c4a39b2738c02b005e23642e2852c8c4b022c04786250c8139be2e285269cdb022c047863e91c31f2c4704e6b807200d429b4df1809a22621a1c2a3068637c2734c6451ccf1bdc3324e6593d630ec4f14e638ace39862e28a589cbf02ec28b4e5d8ada396e2da8a5894ef159c53b4e598d6e1f0a72bce511caa209c2d5870f0fb539562d68e5386921f7a728c3471c9f1c443ee45db8bb63082726c5a71c1f2fac7078c209c971c1c3ee4e4985620cb267bc6c919ed391e411882a9c8b13c42894e43882639062b18524950f06bc5434dfb8b7e149a0d2c1a51bf538fe36486749c7b1b3c3e14e3b89f214ca718caa51942029c7184d4b810e352a71cc54d1c6f13bc2994e358ad629da719c57114b138c62b28ca10a4a388c06583f30b1e01643e784c3090138be38d86729c5b21040604e2b89aa186a714c6af0e5a19d2713c5991c4d357e5228645146d060e30e861b02a6060c26a8d5e95972b2c3424e27821a160a5b8c1cf16e1389631084910c39079e0f382ec9c4704ec05480ca9a370a8c68d4e218d662db268dc3431a35387e6a5862097b70a8c1a18bda9c3b021c04186229c370d1c3ee8e19847e0caa70bc75f19e938561c9839114e5384e1c18de3867e378a708c9470022005400988a89c1f03bc30e4d158b4e3452706c59d18f5382e2cb8c7a82af055c04d81149c13227c094832c913f16cc40e889e9c0f004c4584e058d862b4a701c755147d380618b87c09bff17a46b54dfd8aca261a6fdc6df044537e60118021077a04126fbc4130cf537d620985289be713ec04d85349be302f41654def8bf614d26f6c5fb0a6537ae2d38c7a9bd319144d54de793561d244d64de581a20b826f1c1810769378635c8b6c9bbf17a46104ddd944e1d545144ddb94561d245144dd9870637326ebcda71786375627984f51025374e2778c1e9ba306ac1174dcf902e055c42481149b9b0ce45344dcb89ea02d428a4dc98ad630fa6e3ca350e9228ca6e2c54d09de14cc01c83ec9b8727b43a489ee9b8319145074dbf862e25fa6dec4f31b7719443d34db989de1e9a6dbc16307b536d600a8011007d36ce209852a9b631abc33a470b8e1613543c04daf94961d345204d6d815e35b26d6c7630d2936ae2c98da989e22f0a6d3c5a90b4a20a26d2c5590f61142e16487a10a1619a26d1c56b1b0d368627984f5101d367e4f486b113d52f0e2ad8bc29b3b03445524d9b89fe205a6ccc5650f79365e4b4892d106936563288d9389fa1e9a6c8c339058d363e0d78bcc9b1b1c6c6464d8b98762b345b684cd02da18426c4c88510fd361e36487bc87db153427783ed0f4d36163d68a209b0713dc55e4d818a2e0b246bfc3fb035e19da6bec33914d2265a6bdc6b10d2935e620683f89aef0e4c1c888349aeb0a8c6b9c4f70f4d35c60608819108535be0888a7e9adb0bdc1634d6b810e020c3104d698c8a1e9a6b0c5710f81257e4af80150022004c44643ed8a660fb430d44b588060026004888287db0fb425a85150a2602d42478d609acf0a8c3d34d65902e21226b1c6430c9235726b0c40310fe2214407864f0845222632486470c8600e45f580b51111357e40e884e9abb00e425c8889884600244444d5b8b4a35661ff85129aaf27e44fb85df13e935566aa8a170be628226aac5e30bd2281a5cbcb971459354e51685971441354625f84c908b535361c0833f0765352e26a84d310693526064836b05a9351e06e85389a83270c37f89be9a7b058c0c84d3b882a19e269cc27b04fe06b20f4c1e90d3d34de51b8be7148934ce36286729a5f1ae434a44c5899213141fc4d2d808200f42a24bd58c962f52689c383071e26d2607c7470dc52ec66418bb0927f19143324937926e290c37f8a34927701dc309460f805a00ac16b460d8c1e01e43064917923e245a49bc6f90e1228ca499ca25125f157c4c6492b931203744dd491f923e28242ab898a924f14a40a485249247039c177491f8aa6157c4c3491b98f61f6c38489a6922f28b450985551329244e4d289a10aa626ba487c0590241242e020803f0d3d241e2b88c80920315c45be48fd8a9a303a00ec8f50039) (q (ReplayFast.packedGroup 6 0x6042f4861d0b2215c47504ef98be614d2773c00f00160034016c02d1161300e2f1861c91a313dc2ef8534805b1ec4014c00f001a002c0148ee7113900a617b800f001a002c46888c11e6222c40158029005a300a773c00f001a002c46888c11e6222c478d8c0511d123b678d88e9001e003400587f51dcd2346006800b001e0bdc30788a911a2235418288c491a33be4006800b001e0bdc47688f90c1e22a478d88e900560e5c4688f49116a0d1463d8be70b3a22bc3e7888c9e930bdc57c4ef9805623b447c82f71e3623a4007800d0016333436a889d1df2007402a8adb116a3d1e3fa87be9df30bdc77c88d5001e0034005860f0f7e22a43fe87f111ca3bec45a4eab805600a401686bf1d5523b617b8f1b11d200ac014802d180a23b4601c1e5180608427a2c4ef0a6d3d06139829e9e7f1bd453c468d8e9a1a3279cc00f001a002c2a588a30aba3cfa464c31105ad09ae13588c8919b067c0cb82c49193098c1d9477d855a13d43d344b78c4612dc26c43cb812629fa015c00f001a002c79c88b107962354466802b0a96299203ec77d077500ae03e88c9005600b416b8f41063e23e27a1c0dd05c93d061e588d5001e003400588a318723cfe65588c09e7b16743ef4f3b89e2167428a4f3980fa2324015802d063e0b5a79bc7fd16c901f603e88c49e670d2c1628f0d84820eca77dc5a7177939c642a81b69c3f0a041d54d318b3a2ef25e8c2a105f20e1c07082e097730be41c08bd0805f00bc01486d31df501f6005800d001e01f44588bb91d0e23625dcc3cb11aa23341c4850317722394007800d001601f445888cd0796235417c8aa3069e1ec445a854b1ce12ee6007800d001601f46a788b080fb23341e588d5071201f245fc34f177101f61e588d500160034007807d116a0d3c78688e50302233417c83b480fb002c007800d1a6223c42b583cb11aa233478688e50016003c0068d3111e23c7c46c8f37168e29a41a6834b0fe200742ad81811e66034406c807d0c3a17742a1407d917e22e4007800d003e002c2c9888d0a8a150c26485dd0c1601f412f8e1e9e6f0f2c46a838911993cce78688e50016003c0068d3111e23c7c46c855b01760f2c46a8181119a0be40814d319e1a2394466800f001a002c2aa8f33118234c444684f70bbe307a799c8cd01ba15541e588d503020be405d81029e1b233415083cb11aa0be47998ee501760b1c1e58f0d11a93cce2b983cb11aa002c006800f116a3ccc79ac59117793cce1e588d5069e233415082f9005e00ac2968bb911b13c36007800d00160d3c19c88b50f9a224247ac56911c31fcc5a343cb801e003400588e11e1a0034005800f079623e447a88c11e6315c46554f2f801e003400586cf0d7a3b8a47ac3cb11f223d4474802f005a1b2433b4f2d8bd23b4a795c7ff0d9e1f1a47ac3cb11f223d4476800f001a002c19086bf1df2007438487db0b4e2394794c8011e4f15cc3e348f595b623d41908f258da23be21e5c8e1005600b41e588c906b60b62791c74915353c863ad88329c9f0d547274395872a036417043cb919a00bc014800d005a3c8414e83cb11ca1b4c275820f19b2115c13f869303dd0f2e1e5855f11893c8617e800f001a002c00e8a6b11d23c6e017802d1e0d3c363e688b49a6300bc01585bf0a55309e0218108971b1fe45c648e1919a234461388e11a622312785c54f0f6134c6007800d001622c445a838f05520c0c78688c11a62239473885611e153c36005800d001e22d4786800f001a002c4588e87115134c6007800d00163c346a788a891c3002c006800f184e22d44668f0d115234c447288e1118a0bec78d88f11b56230478fc56519552386005800d001e309c47088b49e3b1fd45ad4f1b91a23c5e1c782a915053c4e3e5888c9a630034005800f1e1a22a4468838f055234c478b8f130f4e0034005800f0fea3c6c3e488ae9e37191432588e9158e23b278bcee509e22382772c00f001a002c460856f1ce1309e4688c27119a3b9478b88c89e3316bc3ed4f17805600b478ac31b05ad3b96154800f001a002c1a28d311dca22c43d882c718f6152c007800d001616442878ea111813b96698838f0552003c006800b1dca3c4e2b488dd1506228a772c80106423b92785ca8311b93b963e386cf001e00340058ee49a630bec4624c2791a2003c006800b11ca34c44548c2718f534c6015800f001a002c0168f0b05ae22c417b8d3111453c461f2846a9e1f1aa462f487b81c214d21acc81d10f60d62785c02b005a3c2a786c02b005a0db416c4f0b863a0b5a784c2f704153c1e36686769e0b1b045b74f0383c20e741794c27801e003400585910b4e309c4604eff9dfe1f6a780c7631bc13bfe3d386590a253bf63d888b09df300a40168ef89df713ac22e4ef9853a0852673c33f19cd3bde3238649101d015602a8029005a3bd6108821504e20a7a586c6d516193bce007800d001620043fe88d514f60072771cee300393bc61a782c49ddf0d3c1634eed8ffa3bae3678ee98ae61ef2773cadb11693b9600e86cb0d7e23a4771cadb11393b862778c229dbf17cc60f4bc58a9a2f1276ec6bd0d2d3b6e56d801c9db3169c5904ed787fe0ff453f4ed58b4e1f7a769c54d1ba531f62b085268e4f06cc63e47258e4e1c9402e4ed180b2015c3a14ecf8d9e1172766c41d083e) (ReplayFast.packedGroup 6 0x15cc3e14f7586323dce2b98b7c9ed302ec1664ca5862a3332627c943194a25cc3fe8803189e25da652ca9d1286154465286a10f5a25dc36486bd12ce3dd44b54ca5953a13bc4a18551011e02245ab8977009e15cc7b98ca496af1ec43d687b70d4e25aa54ecbcf12f6023c045806d00d601bc4ad85d7153a25dc2b48f690c7220043fe85ff12a625cc4af859d16ad2e165c28512953b250c54e89671f260c2c4a98bcf12f6175c4ad808b00da01ac03785671e26396c4b9895f18df1c247bc4a9d92862a746378f938aba1ec254ec95b153a159c3124a9d928615744ad85030f62250c17b830906160c0c4a38953129607241e0892315393e4619f87dc98df250c17b830915ba251a5e7cc6f0fe62f3c4bb4f8987122a0a637cf8912ee31bc7c4897717c21892536c6b514d93e262b98624979f1fdc5e74e5b811e022c72d8638979f3e444b38bcf1285396e2ff8f88979f1fec4a98bcf12b630e47318956979f1fec4a98e5b18722f3a7c8c9730ff6254c3548c9880fb01f43104f8f85ae029c54e4f8d8d4a317a0bbc1770c393e2e12283b29f13396c4ad4f8786121eba7c2c1c90d9a08527c1c7b112ed3e0638987da9eff1bfc3334df19be213627bec89709b13dee07d861c9ef316743ed4f778eee1e627bac7f315b625ea7b6c5a718993da62b486249cb73da472d4f6b85423bba159c81905652e161fd8b850fb5396e72d86a11ed5396e72d896b1eda1ec27b9c08f011617742f4863912c53db63db89429cb714bc047808b00d601bc7b9854f0aa6255c4b18f6d12ce396c30a84550c713dce29787ad0cfa023c044806f0d423dc622d843708b93dbe3fd880312f62b6c4b94f6d8d4a3dae3d68f698aae250a58bc397061e015c7b3813b02820cd41ea87d104de2c5c1694f67861e0b527b2c29d0f2d3d8e3688f6186321efa7afc6f70dc53d7600c80cc9eab0b5c16981471ea93d6e1698f5986c60d9402e4f5785ae0b4c33a8677028e12ac7aac25b00b93d4e35f8ae29e9b1f6c3ef870f0692209a7a5c281075a01e43ba4d9b8aca14920a5c4ad029601725d5c4fd1b352e762c787d302ba04e4090469d89d61ae44a5842f0ace33cc7a68b9d1e962eac20b837909561a747a88f250c0e18e40af85469ea31da430284ce8d3b1dac138c69d04e21e625d5c94b0d7210bc2b38f4b173a2b3461d816d0c0a3c945d588b71e9f029c2934b9d9e9a252c35c842f0ace13ac6798f4b09522e7c2e38acd187601740b686290c0a3c941478b9c9e9b252c35c842f0ace13ac7a5845b1c422e1c34d876b1e4a181c2a380e503be00ea7a5c01b0d2a150434d876b1b693d263f7852b0ce20b6279cc4eb0ada18da798c6bb1e5f078c34b4f259296004c0088015116d3c7e61d8acd02da03aa78dc7f9053a1e7a789c4eb10061902784c8c3128220ba77ec77d0556205a77cc04d115a1c5a451c9430026005400888a29d970a8464e4eb985420be416f4ea589aa16946084e7382fe16a430e4e3b851220d26ebc3e31c75002e0058eca9b6b002c7394d2d80163a9239bc00b0e6d1c9600587249a4b002c75c4cc1801636d2039c00b00e501c60058070807b002c01e4075801601d201fc00b007d32fe0058d2c8083002c020490b8016242a65ac00b19811cf6005873c9747002c65f4b5d8016349254ec00b196923fe0058ba2917b002c5ae436f80160dba45cc00b15390176005805c8e53002c394407f91fe01fc45e88218176060402a88b90212375c41080429de715c45a34ee7893a11fa772c253053d04f609e81209dc71aa4771422f849a08ba771c1c911353aae1b683c302820b52750c31b07ad3a7e3e683ac9ac305140c84cab860232da595cf090f5d29f61808a6a91db0c7c16a48e587fe0ff453e48c581b617f429a48b1862a0e5c666405583620a94164402f862a0bca015c573187d007e2b98f2a801f03a4177400d90023a7a005c00f001a002c01588b11e72007a015cb2b003e152c015800f001a002c46288e51d560c6444e802f0daa007402a88ed0f8d23162ad88c496831b445584b2b8016003c00688c1003e152c65548f98e2a0d443ee48e982ca03b246ec78b0c7923663b188d58d762dba016c7f31dd1007e007800d001600ac00f8319005922e61a581b3059917d606d85f5184100a61ab80b70599007e45c801f0052003c006800b1dfa3c6c474800f001a002c7558f251dc522e600f8029001e003400588b511723d1c77e48b991721b5447c48b98d4200a43da48a989ee3be2307c0d11681007e014800f001a002c00f8efc82070604081401f801e0034005801f11ca183c45a87f31655183e00f88e5001a002c007860f1152235446c87fd1172007246cc01f11ca3c6c47485731e5e1f1a45ccf1b14f623a200fcaf7118a3b9446e85e91ac22364007800d00163a8445a87f1003a183c45488d5005202ec0c08bc50b521884081800f0016003430788a9005600a406880db05de0dfc0c088b9003e29a41dc834b050e352a772c8d5001e002c00688a30302358446c860f115202ec772800b001a003c75088b51ac223642c98f129dcb00a430e85dd0ad6150c06881029d430034005800f0c1e22a46b088d91df623526b0cee71ac23b9475088e49dcb0034005800f0c1e22a42818f1b11d23b9477988b49d43003c006800b11aa3b9c4518f1f11ba))) (q (ReplayFast.packedGroup 6 0x7ba639c45512c61564037806d00d61edc70887b10612250a631c04f1702259a3dbc7b705ee013c4b3808d01123e122ebc52f0bae013c721896694df0e3c5a547b78f6e29bc7c14c498b4e32e23dbc04f12ce11544b187b712ee30f661989570ab6250a61ac5a7185f13bc5c24c19869e2ffe17c8c628197005c0654bf7809e259c37a872d011625ea5f2c6c917092f1e2f483ec977703445434ac9986e255a3ddc0bb05f60b1a045c08b12ae11545fb408b809e259c04587ba956b0e245514a6f809e259c365808d011229ba045c45500de01b40358ab50116384255ac04f12ce11544b189430abe2ad45e387ac956b11544b189430abe013c4b381c9156a14845ff82d6956b013c4b381c91e0d29be0e48bba92df0d143ee496b8392251e18d82d292070e2475c47bb986625da337c1dd05d919862af8c0484cb0ed41dd82650519192615082e28a3f19240cb866680a31aa45f2404f80de01b403580511c22013c4bb84550117258c6a7894280a3013c4bb87b70116252c02887ac87930d1c75a4051809e25dc0288953011a022435086a51569022e035806d00de0f244bd845512c6147c2cb895f009e25dc028895301160b743e987cf075a25bc3308be70d520cdc55c89728cc30f244bd896f0dfe191433789570a3e164433386650cc23a7228fc04f12ee1edc1e4897b0a3e1f6a3dbc45518e9147e3848973009e25dc3d68c050a3d19be1e4897b009e25dc22a89630ab2169c63f89730f5a30143ed851f8d42326c4b543c9809e25dc22a896300a2254c046808b06da0f244ab85590a3e2ffc1ea451f80a2254c3db804f12ee01444a9836d0cde1fbc3e487f9078a25bc4b982d30c8a1bdc3548bac879301444a9836d0cde1eec48183c90f920fec28f852a920701443db89528f7701444a9836d0cde14941fd83c90f6f1f343f18c3c879319bc027897700a2254c3f787c90ff225bc5ef8972811f0a841e4407f8032032a027c07f12ae013c02889530ae2023c4b587b712e62b6c4bd87f51c02251c6cc8ca11b3631cc21e8ab68f6f1ffc62c8902811f01fc4ab857100a2254c22a8963011e022462489070d7a256c18b845b0bd2252c4a184190aaa351a03fc45512c601fc4b587b712f62b2459d47b780fe25ac028895306e31fd458e407f80a2254c190805112a601fc57c897a80ff01444a9845512c62b6c2d389730ffe0c8463b4051811e023403f80510e8a1eec3db895b06e230644b5874d0c8625cc3688799180e1bd45d647b78a5e1eec028807f0f6e306461a47b788aa258c4a181810bd201fc02887bb185e255c22a8963183225ac3db8a6f12f53266767843708b530be22a8963193e30ba61ac96b120630d2617c54b08aa258c036806b00de256c624896b0e9a1d543db897312de25ec3e887cf0d9e253c4af87c31c1630ba3ddc9770f7632644b544938932124c3114c998d4a32623ddc97700a21d1403f87bb19313176121828c8f771a845b7405180fe11544b187bb06e2256c02889770aa62efc4a1405180fe306403f845512c61eec1b8895b0bd21a8432a805112d61a8c4b98319180e240c0d38957039a153465787f1128625ec0c08a6f8b4e18721b8c6a10caa01441b88a6f12ee0c6460381a7039929be35086a514de25aa1b8c6a1011a022462e89770d4a25ac188837098bb1a841898ae4979f190c34349478ae21b5465147bb993225dc5e7896b0c8601fc4a18687039e251c3e687bb12f5251e22a8963075e01b4035894f075237647588946985b178c2ad8c1d8b2618725e7c07f183232644bb4ac98e1225cc35b8c9a950f15346ef4a7d8dfe19145f38667066e06bc16947bb88aa258c036806b00de1f443e9896f12be165c31947b78e9a25cc3f88c5c834f02340448215034e084a03fc94b08aa258c047808900fe25dc18087af0f621a84352854b0aa625ac22d842f12b501fe03f89730da2252c1c4808d011201b456487b7128e0c7c10a8213037607bc62487bb12b51ede027808d01120be41508eb90f6e29f40e7895712b6083c5438ca095931b441c4845512c601b4035806f0bba17a42f1895b12be2b2470882f905421edc1708d9d12ad2b26368845512c632bc57187f10aca1f4c4bd89571db2253a53ec2f905422b223ddcae31286152c17f8ce315051ede046808905f20a8460e8eb88c4b2d8c4a1407f929601fc53e897680ff250c3db862512ae252c17f845512c6156c03f86d50ad62b8c4a347b78c4a255c4a5845512c6256c2f484ef0a9a307c4a146258ef2013c4a58389075e1154036806b00de15c458086d51c221ef417c82a11016250c541895b194231cc55287cb0c2111565e7897b0f76255c312856d08aa25dc40087fd1866254c4b9896714f62c044a3445588aa1eec4ab856d0c4a29644b38e5b185a254c7b7896b12861b043db4e5b8f76255c2b684550116023c31c806f00d6396c30a8a5912ce3e6c2178cb712d53e6e3dd89570ada023c0448c8708b518963dd89570ada189222ac7bb12ae16d422a4f9986a638ee2d887de989f0c041724bc1850e38ea54ec6b10f7d1eee54e808f0116313c5e0863d0bba189427789430aa214d429984190ae613bc4a18551011e02244bb87b10f5a03c435087ba97832f3c4bd8a9d189e250c2a8808d01161644027897718721ec45e087de9f2f0bfc1508f889f2b) (q (ReplayFast.packedGroup 6 0x28045ef8a02a007284c5058a1117be283a7ffcfff200226142aa89f8a00315342a8898a9fff28244fa855b130d3ff62d3851294af295c4d74ffb860e29aa52bc999135a269c52b8a6a89231f6c3c08491113d3b6e76d889a9ff329042ce8a1a9fef016402d837c9d27200c7494ff5853a1aec1094ff383220f6a605cc0b0a553fc63638794880b101422b849b07f1301e0dd8c069fdf1b1c7814fed8ada3f9a7f0c3fb1fc13fae0ef8fda9fd3071416d4d6f821a35ba7dbc42f1f6d3f9e3598df09fcb0d1467e4fe38ac634b27f0c5910a493f7e6e6898e9fbb10cc0204fdb8d6a1a6a7ecc0e9073e0bd27ebc3151f5d3f560f283150d76258c6524fd384e61e6a7e8c14103213f3e22f83f89f9b0e7c037830f073a25dc1784fcb8ede1db44bb4fc990aa20aa7e3c31119993f160a1818e91e30054008801311e13f0e1888fae9f8311bc26784a307f13efe0a480cc853f084c1088251053d3ef618889669f7710542924fb98d2e07b40454fb78d821a627dac42b0a8d3ece3b382930f313c863ae8f209f631aec78d4faf83ca0bc27d6c30913193eae1b5836900b9327e1a7826b058a3ccc0ec8c9f036d0f2e1c4864d07953ea63ff8c589f4f15942a04fa58daa15c46294f5586223d527d1cfa313060c044bf4fa386160c0c4da4fa193220c2c4f641638c82058c31b43cb869e0be415082df05c22ef453c8f33058e2334099849907953e7e35e8f469f3b171c5ae4b6783022d9a7cdc1bb05a53e2e2b88b2e9f13309416943258f4e0c94372435d86be0d7402e4f858d66022a7c1c463106934ee39b8d3a9eff06f433b4f0d84963e2a123c2471e19052e51685931441013e027814a9eab013c7aa4f5b809e3d6a7abc04f1ead002e027800a9b6b013c6da4737809e1cda392c04f0e4934960278d248027013c0094011809e004200ac04f002932d60278cb48e7b013c39e4cc5809e33125d1c04f17452d760278b5c91ff013c47f48bd809e22f21b7c04f06dd22e602788b89523013c548405d809e0172394c04f0e510d6612583589edf1ae43b4842d0d313da632186a50cc93d7e1838a709eb319147bf4f5184ae0732798c3051d513cae12c82d89c0f013c00a8e069e0f013c65a87409e07013c0e48f569dfb0e244f74ecf86021eba766c7fd18b13aee0278f5891bb1e2446e4eb5809e002c3968cce92c7013c178869b12c61a5a74cc0a701d5396e02785c30b8e0172448c04f0026004400a88909c17153461a4df1809e104c52c86730cee249c256825900b911fe26183f708fd2afe3608abe9bbf039c17a4dd1837a34e26cec01901d902ae0b280aa8c7718ec3c986389b2f10d42718f509ac71be44d54d5d8d661a5a6a3c6a5135134b621585409a2b2f7c4d54cc186062662651c8031ec9327e41c8850993720ec4134c998da61e7a648c0e500e131de2d385e90a9a13bc60d8beb0a661f6c3ef8c1107fe04c420f87151be131d61048c9898e70e3c15482e698c72b6c4d6462f809e18bc0c68b5d0f3530f60f08ba8986f02840894c339f22266a603c1df04212fe62b4854097ef169c3194bcb8a9a2f2a5d8c75513552e462b98b8b86423caa5b4c99b055226625abc2f917f12c962d38c7e9593276c38489d4815702ac090497b933a26644be899b05fe0e046f14977809e004469640538c86014a4b9cd1513f2167450b496783c20bb2081c0bb060a040a45ac04f0026005400888b492c705ac548495b84fe01b24abc0e90a8501b6027806c8ee70bfc7c447718dae2ec2393c7030e4d17563b8807b0ee517462e880590ba9060e6b5818292a71e8c77e494f8aaa307a472c02511c9252e01c8ecc8bb715442ed494391d6365a485c6451ebd22fe18288be8beb15442fa48e98e5e3a621f4c3e91ab90fc61f88d6291771dac798489d862a3c0a3dbc5611cdd0f961f28eba834b08fc0d2462584ee3742117c1a9045d175e02780130022005444e4455809e004c00880151175022e5c8808a834f02ac474408b809e004400a8013121502260b682f480df013c5b4406d80263302035ca05150e2852027c04f12ce1b34044806f00da01ac3db8e1101160c144a1408b809e259c22a89771866255c037806d00d61edc70889430176069c04582cc88ab0224037806d00d61edc708845512c630dc4ab85d71716256a045c08900de01b403587b71c220ce44a7808b0f9a25ea0d3c1a7129618944bb494b835e301a312c04f12ce06bc33b84131591069e044806f00da01ac3db8e1112960be40d3897717c2069c027896719220224037806d00d61edc708894b05f22b244bb41a79286013c4b3894b0c4a06bc33b83fb034e01bc036806b0f6e384461989570176254c2b58b2512b5254e0278967129618940d78675011625ec3f18d868c4b01bc036806b0f6e384402789671866255c150808905f218920d3c45512c6013c61e89668117022c37a8c6312ae11544b185a700de01b403587b71c222ef4044408d869e0c147b44089809e259c04689771866255c364895308aa258c1908cd512b61534277808915a61fd44bd85a7170902260278967011a25dc619895712a60c8466a895b09de01bc036806b0f6e384422a896301122c743fa897b1286169c5e1408d809e259c3668c7312ae3244631854b12862fdc5ab89728113013c4b386cd011a02240368213034e) (ReplayFast.packedGroup 6 0x62c789507b868a0cc283cc545014e32fa5b4cca716d141de1c789b6a0eb18243058545124625dc0f38cbea0e728b44ca855b140541c64ef838f139141be4ea838313d141b64ef838313e5406680c87df0c6632ca6becd7d136125ee4bd89a4a0d741ac3a68749147541ae51e875514853d3e3608f4ea0d326fc17e89a69b833704505506793861be44e2506593ba31ec4d7505d8b76017282dca0509de285282ccc7b135a31344d543ad80f20eb2829c9cf01ba2602090c6cd024141362ae854f130d41161548abc82431f3c0904ac995921f6a814c345067e267280cc9d520272c844f4500f9f560b527e9c2811fa50eb603d83ac9ffb28bc2a98a1482431f2c09083fb0b221a847fe900f0da6401a807c5910fb61b4c49b4ffd8d9e1af47a7cc831bf3406468ad0410fb52ece75d82d882431f3c0904aa9946e4114526492f937e0c0c4c647c188220172336c8cd193d16364ee8a45149a29247f289ae889f1f7c2d389ff19fa28021e3c9d9205a2af44eb43c5949e1eb47fe41218d9a04821e1cf8f05e10de66fc88c284170a8c19c832c82431f4c3e58379201e048481486d3078e0eb45d9820b078a15bc40087c1088e0f0a1e2d04107f61a84809844b080e01cc5549007078a19b481382c1135e34544d3420ba01e0f1c1d6807b0c26082c82e8ca08417403c1e383ad00f6184c225900f078e0eb4139827d07f61a84227840700e6163481f820b035e24ba2c6cf4f15990f1e80783fb073a0f1c826800d0b1941361e3900f209a0fec36a86a10d822942826c39d20b641621e3d04d0896403c8298b83097a0f1a831c561207541361ce900f07f61a84360904d0daa2946641877120321eb449b866514a1414e829858e97632ec44d45061939226c450a905f811e265a82ec43d080e2adc0538072a0b7152c1ce86090aca00447e68e11114620f47034e018ffe380282cc60920af00540088cbea09b112c81dc5430a8225dc0738431008140a61bc900f02420fec35083a9074a0a0413e8bb32052415c2ff843d207615bc34f8c83209a149c55980c701d940ee21e83fb0d42401c34f8c832076112c2038527018e01ca82bc07b0c2610f42038ab701ce01ca82ac9db1d5e26b2829cfa70a4d40fe17b83c4a0531b3c1bc900f07520e9413e812107f61a8435c8771078a0bdc81488110a4d40a617880a7080e01ca807c079207d2ece1bc807b00ee2e0c2c78fa70896149a595ca470eaa2902487c9d513ba29ac4ed43798fa60de22c6c6010b1922be008801c8b1b00540088e07115e226c5ef801c878b1ebc5d943798f962cac223843d06f20f140b3858d121e133c369900e921f0054008890f082d0f16595837902420fec350858f02de0eb41d483c5089640a21e2c16f07f61a84829801500222304457889b0896191465f86d30789414e3048601149e1eb45018a37148a29345fb8a2c9ccf320c1e2d0031cea28dc5228e6714910f0e1e283c29f4f02a47d3504b8272063a821c4ef15793ff65278a03149a284c2778ffc96571b5459543c387861902813c9370fb92cae3e5843d04fa0a0434f8273088e0fec35086d30896113c8218771204e06bc5955045947e2b6c524502799061dc482590450cd2401481385ff0ab22892825c7710a821eb41e38a4ea08709f4140869f19061f2c13986a1074a410c81d9006a0871a843b88c830622082c0d7904b20864112825c5412095414602c805b06f504863e98120a09b406481dc9370cca1f740f4c9e9069e269a090d03b024240fc009841303d140fe0b781670b1e1f3c5c141e98f9e1b540f4427990161f020f4c12100ee09f413c844b035a005c81d8b83207e07a41fd904c925f1dc4641892ea09b1a843e581af19061dc482686691416409c827c557131941363e58771035e320c821c5ff125f19a4512892f204d40fe81f858e83d30a0421e81e8a08324dc8208a388cdb24dc33687dd13aa0d144d341218fa60482115c22b0359410652386f7149540567d187ae82431b3481d843d00360fec20b83792086016482080170242163c3e79014a0971a84822501580260a043e586d5002607a40d786a1202a41166419044a093200c3cd5015990606bc35085ff0da640143b88669144a156480a50478df23e42822c66913f6282c813854f0ee14106820904382de059c2c75041802601bc13c81aca0771f4c225843d00f201ec1d6903b075140fe7d38526a07701e481f8609207540fe2a0903aa07b27544eb8adb13b540ee00b81dd062a03b41784fa782760482718ce311f4d2cc61518b30878f18dc1e38638a073192c3434fdf944e275c4f58fdf135140de4ed89ef135a28ac6e68992a06b28042778a10a06727fc32589fca0633eac817c30f05a540b64e784ef139940ae225843d0a8140a636786bd0f9e1f2c7008c831002406449b86650fb6402e80589fa9767291451b8bb314991dc65228a370ee22932813cc832029380e7018a44a04b28cc3aa8a30a02b19a480a5023863e0b4a810c7490dc5407e50a85e9145d40368068a0aa03b289c2f48a0ca03728442f48a2a9907320c519864b146140665258a471cce28e27feca031ffa28b280bca130bd228b280ac7ad146d404e521893f1469404656d8a26a01f1b042ea500d8bd22892805c5a71449402663b8a2aa00f292c5268a4717be28e2802c9fb13fe))))) (q (q (q (ReplayFast.packedGroup 6 0x28cc8058c4ca013441c8848adb11e625c48045085940a27844e689ff210a27ea83bd077139945be3aa89fea2db094412b83daa1cf0abc873516b870237328b4cdb91425459e4f0899d16c6260a8b2c9d3139a266c4e581031301458e2638480a2c328a40c08990a2bf0724464515d93f627f43a3890aa2b726f44db8999178625fa870c49521c145664d386431351455e0e2909ca2ab27bc19c89aca2a7132c26383f900e91bc637881aca2a3424c4d0514f989a28ea692c31b1a49303e3258c0ea29b1074547487590ea0a2a8a5c31b03760b6a807c31b201d452681a86891389451e14b83d4a28b281450a8c2b1361226e00980151135450e0908a46a0334064853900b02421bfc7c889e117ee279a8a0c18d0c7944fe81487dc90d70454435828ca27b2854856913b93c62c844e742638e9e2f3c13187828307060c610502b8f9640aa43ac87510e144e6509913789de359a412c825110544d6620897ca26726a44c78e8713f944c61848a6aa25f3a1c4c9512d8abe15744fc512b934a157c4be512993360c244c051279326353c51540198b7e006429251258716352a891c9eb060e26a2890c91f0f59447e18587aea22f27bc500910f9872264a875c1c500b940ae81586cd221e1b4c55486a121d5443e369902b0d9a443c5545111a22228ba889d113144d413e51589ad1a9e264a815c6d30d9a2aa435091172056282c82787aca16b15042138315124619bc85a502b8d4240ac4fd87ad223b15744c65117a22e1b343698aa9223a283435087ad0aae263a88ec6a1205627f488c87aca2370c244c751198aba263a88bc6d30d9a2aa435091170f5a265c2ae8a052056265c2ab9106a22f446488b502ba056433288cc0192199445e56d86d30d9a2aa435091090f5a15744c9422d845a06b288ac9e90f5e0c2c4c6510f8d42443c51387ad2227157c4c7510fa21e28bc35087ad2223157c4cb510f95b628ac56d86611325443651e8a31148227f48038c7ea21705040a182d4a213280456d8a04a20f284456d8a149b6f05bc6db462f852a1d9c31748b3802a22ca285c50b0f4d441600b80cca13f0c543378923213d440e19c8307076544064e782a3134143fe4e982a3134943f615f8516a1f70a7418d88031f560f5a114c721045143e61b18a50a1ef26ac1a289d8a1eb3adc41350f390062bea878c9d7164227aa114c363053208a40e2825ca1df1d7c20f8684a1db0e8c1d08e06a1d724cc3d650e98abe2502873c2b11295439604180850771394e2d88e52a1c70d4c3ef50e18932199286fc6f50ccd1a2e01c80370d1538ee1ab8e3a9f0316ac7c050cd8ada4332825c3ff0e2619920aec15d2095437627585670c6d436e76186e8864b0c9467e50519f9a0bba7aacf5520a2427286cc0c70a55435e2f489e2a1ab16c42d788269a4b07246928678a1a7193434250d1868a0a8c19550cf884e0fe2703c0111c0d41762db905ca19b16d42924e4b86aa392a6fcc6c100331f2c36680190b220fec35087cf190637e2865c9f1069e26ba6fcc6d31bf142de4ee8b2113e13e9e4d58bbd13d9399e37f89e8973b28bc4e98b2113cd04f67d3813d11d9111e2668774878b26f42d389b6824342dc51440198daa04841fd86a11cce1f2c00c84070789006600c83f5173a111a842c6ff1f21401614e831507a9399e3e5812107f61b4c2048e67080e1b043e790849ccf10243e783fb0bfe101c80286c10d420fec3e78e66a19326741c48998a18f271c1c489f08507078414144bf897e13343cd50c59456284450089c51da6264a861c9c3071227b2860c7490f0542fe11381aca17b0a8455e4efd9dfa2712855d0ab140142ee1a78cfc82431f4c09050b993d21bfc4f650b78b4e27fa115c22b002524ee03d893aa16b01cc03a8071116942ce56d89d483db07b417641218daa0482858c9eb07022702857d00713f942b68478a14a157292c2d38a2aa00f401c52050a98fbe40a44cd8bbd1395112e814844b133540ae2ff902a9ac7358c4d650a793be274c2d389cca14b275c1c189eaa14726f42f489b8a1430e244e5509f807a00fc017509d86220b4a684cd0907b904863668120a1370cac0ac8114a133283460f898ea12f307c4c8504d99be284c50185511329337e8268cdea12b0cc419682690445424e4e7908f18f5112e1a789ca888f112c2238638a11b42344e650919ad62582847ca090b4e27d2846c345133d04863e58120a1173f240da503fa07e26da844c2a9138d421e0ea80df129541d6053803ca07f0e044f0407d830201f2090c7cf0241401e2d38a269e9f27ec8438a049db70bf4184897e916b004445a85d700263b6a3b8ca15140a26c45eb89968923276c63d89ac887b1c244b741218da604841fd86a1087a16447a7443d8ee2140c82083fb0d4215dc21e86170d82320c803906b1bf219943ee88e712ca275451a8135068e1242528c1c505a510f63b883fb0d42112c21e86c10a4e29442a08ab70c163a6481f907494a31a845285003937e2b6c4e24e7595b627ba3b8c6c1190641041fd86a1210a1dc42ff90052006199473a8a368ee31b04641844b087a41041fd86a10a821dc48448665147142263d6904d13f6421e5008adb13f942163509005200e1dc462f9011944a40445155083898e2e0a1e2d02b078942064e58389136541fe1548db8a0fb) (q (ReplayFast.packedGroup 6 0x42d62f48e0e9c0b026c8c183c715a620047029059939a274c853902d2321381604d918300aa0f1c56988011c0a195482c87cf054646d485a50afa15e31ea8dac34518f633f409050b5945623cc49a90ab20360fb282cc34513f2113e3e7844e878f026c85a83c69e4f200479343c7878e3f9650a89b1139241c482f4bc79c16273a1e3c0550caa3e543e78b69078e46d47f288eb125a27f48578bc7144d3f9682c899f14023f944ff505989de2af48a19058978f2f1c4d451b993a6429c81691b79786266a83bc4450f3d07f64cf89b720ee07f28dad0ad18f626827cac055013604ee3ff8cdc8137460c04d813b13be28544f991b5236e3e544e451b797f6265a8dac13b13e628144ef89b123670a8c8d8c3391cf6265a7cac3131f2904ee8c180550276411e18f8f029b9f1bd47604bd7817615445eb8d7f059904ee8c1809b02760c647ca413b8f9e04ea390c97f118624144a083cb0f4d04ee5b483c716d204ec4f589e113c6410c4f6413b8e4204ec5089047141d32ce4d69047135504ee6e7813b19651c8604d91830e4146be5b489f5139e278c4d090291cf6261a8d6d01105fe25f26e7cb691b9e266c8d5c9b31f2e26026e7d0291966373c4cc8e7b12fd373e2778bfb157a2642659c99f136e261406e9196813732cc5028a1509de407c04d8dcf1391026e04d8055230646a28d3c4ef1b9f308c4cb409b9966281450a84ef148227cc517893d11f6277c02a86550aee26c4151901f20da0fb43d385a900d61934327820b0136373a89ec33921e132ce19780552306469c8d58cb313a6429c4e7854d205a2e12617c54d185d32ce8c18055234e46a46594c2f8b4e30bc4f14cb3a30601548d391ab1966202c60b4cb3a07e32cc50489e717f626f2659ccb30e363b02659c5a7227a1f7c59084ef196641144da51ab939a2e448d4c3131e05469e8cd91a5a14e42a28cdd03d207e42148c0d0ff22eb40a44f38e7b134940fe4c58ed9130540f64fc89e1133e378e6ec898497f32fec4c54b91a07e26dc4f0898505fe1c464fc89e11bc6261202ac0550e222e445fc84190ad228e452091831562325c5254b918e22281450a84ef148228e432189df00aa460c6b3857315c626c2390c7fd0ae61c843e3471180aa460c388856916262e4481e917513d23e443e78936a2eb2e448ba871100aa15a42a180d11722460c6298adb13de27148c08992a32f0aa45ab518185fe3022388c0550e2242d640091831e4f15cc19087c68e23015479390b5141615cc2778a3113aa27a419f8b91146a259447391830aee41bc7c88b210e1e1c442d8881d105e212c434918118a626fa8c0c2a919961e9c1958157034a075463950b5972242d481e517786261efa85acb91216a45d651e8ce713d543c61518e7a97f70aa417f8bfaa16b01542b9918318a6190c5c89176a0bb13bc5b487a69e4f2e447a74c75883213442294b9180aa2e4402a87fd230631d42b487bc98eb015479390b50e43460c3fe84eb0c7e18dc0a2905d031e01e403b8c750f3e1e743908776a16b15cc02a4f2780aa1ff48c18f26a0230be417d89829c13386c7044d7d917e260209dc9a92346263a02ac13b00aa0c841978321043235f4190831f0632462c56d918880ab460c09d821900aa202c3df4219a02228ba02ac0550276443202ac13b043243c44ef88fb127a25e45028a39149645fc4d886430d460a8c4cb80bb216a272417d87a70a1601545ed81b30e162fba85aca050276277c85a9109a26e2852878c219027642cc0a785a70923246c24850b58ad6150c2a090b501d210ac213839d1169086609d821921e2277c5028a39142a292c32184ef0f4e01ac5ba82a922e943c609d814f1ffe4024809c5a7141626348068e0e829f44244fd413b8276053c8098a2f13f2274c4f3833f063e269487f8e7b1315404e0a7813b202635f64ef89f320da0c7c6be5013829e04ec18f9013210b169c8544ac1a1fe1e9a0a7c14f145e04ec3e79018829f086409d832f029e2b044ef8a05147228548c089b080cf27344fd89e123360cfc2d685ab1f221c54033414f8276053c197ca41215e43c20a7d18315ca053a10cd18315c9053e09d85771582277c47d893d12f2281451c8a15203e27cc83686430a9a13bc3d38d5b00d614cc15482af056239cc068841d083e27245918ab31032205c13e884b10560ea40ab833b029e0cbc10c8836958304ec56085a720271f3c842406791ae25540268899105e21c44f090ad0bd20e0c2a58985030218841db84d900ce0a32560c13b0ef2466c80988cf129a465c4e7413b8642460c56040a9815204ec0664a898f4a2a2416a51a3854622fa8d0c9b1164226728cfd0a913bd466e8cd89cca33b407c8cacdd3132d404e8098b21232a278a8cdca0523332c844f0519798ee27528cac8d312a231da252c4ad094a1e7a8c9c9f9134a2824615898aa3232f0c4c0518f939e28244f18dcd130d463619c8aa2a3173bf481b518993d227544d38a251bb226328c3c25905a546163218688a3071b5481551818c8644da8bfc74d149545f64ef8a2f132e27cc4d8917ba0da37328a2d145132d45e62da856f0a4922be00988ae84a72acc0e78a8084a3094412982d8a2ef2b6c8a4517581a2073c55989c891fb284450088fd1455226e008889aa2e706bc05782d6a16742cc4ed5171946a) (ReplayFast.packedGroup 6 0x44e4004d1bf0012224408e89d70c961f3c4ec411da0b21f2c3d186010c06185c2bb81fd023a23ac4b485d713d6290412f90a516423e442d785b11c36434441788690349047632185770bba185c0fe82b506ee1e8c3d086010ae635c436a87210c6218a4316891b023a46c44f9411d856a0d1489f86f50ce619d42088437081206bc0e381bd08b60b2c02e803b015e04740a6491b8c9e193432187a3056a28e483789651252239c51a891b068a38ec70d91c08e431b542b982b50f8e0bdc18c8f3f0e4246bc50a4721a1260d145eb872113053cfe51c83451c1135c63258d711e7e1bd438d8a471f2227b279fc5730ffa1b3c3e384eb0f3e080433a4d718c8628e44f491a313190f2e1e58bdc912335c48df80090c02180c81e89cf11223cfc81685731cfe329c3d34f3f939a1f2c4e589df069e15cc79f90b30d922df44c082f717ad3cfe4e589df1e7e2e2281ec7cb20793a562b98e94a07b002481e90598daa3c9a81ec2a30c2e15dc0fe913712b2236c48e89e3142a2c841c183390b5e16c43d384f509e6142470d832b059620ac0cc881697131ff436784eb171138264f48e7b131907f615189e112aa235c502833916420e0c7c884991c1100268df81fd0f9600244eb90af148100263d185dd0c861f2c0048911139e233c4e689d3214e0fb2004d067207a190c325903f20b2193c32687a30bba00243b8c7cf1451002615a8fff1bd623ec49e899707da16943b88a870806035c0045059a0b227e281fc6cf1a1f1ffc190829d19ca184c0b78d0ea07b190c3d185dd056a40f481f8911139e233c4e983ed0f96429a81fc7cb056a40f43d182b5236640fc8a89174a07b40f44e65151856a4212849c9971dc227226b8ca0d13fa13bc6b389d683fb0ad46b881fd22a21f2c50a41fd83fa424c4c091d70fea474c79451d793a613bc8538bc2a12744dc0fec1fd139a27e43e59059940a0d1422741fd8f96416415a87cb212607f28eac7ff23371b3c5695093a26e419e8498a1483fb1ffc4fa8f6303f935c66b8919b0f96277a6b8cd71056a419a8d9d1b313e535c615a903c97ff0be45ff82c7036235c28e9c6d51ec1469625384eca3371f5c15a919b234947263eb90ad1642278a8cdc2b5233546fe02a8a3f237e470e32587cf148947062d788271056203c42a80b5036e0b2a8dfc0552273280c89c89dc95bf139c56f51bd8e1a06cc5554f4d9ca23d3275ac6c51d692c5e1b28b1690430c1441043cb806e0f2a6f6c41f1bd9098e3518262916b005445a4ea58a9a3a92317c6310c5d040e2ad81029d5f0a8c757507b854641ea8d6c6a50f653c1e2568f06a29b0ebc8d64c3d873a30f2788c30f17253b9e2448f1087eb0fd4773404f84b6013a3a7c829104e29cc3a7880ea133020c04283ba8e9f1d3c0e88686a06b1d3c13586869cd70a341db4d6b812a42525f7cfff173227f4506901d138213bc84c4b998e9a3ffc68990351ad6236c4ac891d13c628244dc8b991416470c1548cf50e16190c19d833d17de1e9a6b5c74d237a35ac4c191c9136935ae8df84ef1cd61d342f48a871d4a16a46b58533164e107c20e914d03022fec46280d7137e190c35187a7055e252c40b828704c620ac12583b6a0cf0a8c83391c0a31f463c4ed51d18706082a8e7cd67133947363258d66a397072481151c997f6037454389e6a38f072418f91c585a61fb63f68d290015470e4f18a091372261c17f8bf2a06b27d44f0898517f626da4a7ca2b206a28444c9901b129e27128e0d13713c546f68de89e7237f2fe44de51bd89de17a45438c111ad618742998b2709a645340c08c1f136945364c7897f131a1a8c8a68bcea0cf0e0c833518f93de0e0c81b50679b7232ca02ac7cb00a93ca64e689d3139e40b44c089b30bd2308a659d18f1341310e4fc89e1133e37344c24b57933226f46e6897e8137310c4fa4055a306026c02a85690f860c7c04d918300aa15a43e18319013601542b4854301a2460c3de87fd0f862c543e782f716ae277c4f989b120da265c8c689c896af2da45ab89cb1336276c85d89d896af46046598f9116ae419a02ac0550642015418f8f28a30330244da50299b9e27344fc89e1130a40a45f94f29813615ac8be80550136150c06883191b9e27344f0899f232e26da02ac09b19aa01521e7c3cf042934464e689f913c2261419f838303020edc0e48d109b9f42144e9918113150f1e10f848c8137460c04d83c7063a3ca48c18055078e026c6e78a2f142a407c03580d1237a272456991b5164546f650284ef145e46ee2a68f95983e265a6e7d18300aa0f1c7ca90ad1b9e1f6a7cad18300aa026c1e38f95186b0c743e1854b1eae13bc3e7906b215630d451489d3144e192c192c6f9064930d63e1854b186942ae51590ab2036383c4c951b5878246460e4909c9eaf27f4500874d13ea27e448c895511ae273472b87cf13fe40cc37c86e5043e0c945fec4fb17f91a0e0e18f56830739442d3854d0bd22c6472a81828a6f13bc7ff853713a626cc4c085e9183d14de7ff84ef0a6e270480e90988a6f3ffc29b82a912fe26f41e290b48a6f13bc3d38b851c160f144c5838f01ba14dc34182e6878f0f1c4ef8a41140a28544d882a309de2af4702c7cf148d0f1e04d9183078e2b4c40091510136460c1e38ad3062e1f0c2a588011c0a267c4d2897d0b4e))) (q (ReplayFast.packedGroup 6 0x2c2a62dc7d31b9e052462d8b989b9f45f46e7902913c22614182899e96af169c5ab48bf871222fa6fcc6ff135535960748976985f1f7c3ee91430dfe402a5fbc29304252d5e7d38bf713d21f6c5de8fa70dfe269a45fc985140a267c3bfc34f1545141e15088be89db156c0c086210efe0ee2123c45b08b2128c27641499cea1f4c5cc856b0daa2c045b4918b0682091c8c4814905ee1f0a123c7d31cea2e642b58b0100aa177466a8d8705ee091c405414996d23ac40a48c97083215140688df906f30b8460490a0848f2da4123834193a627e44f3898b134a0ce473d42478caa462c2bb87c91d6205245b482470ab626044c1897d13220ce455e8507058d091e1bc8b691aca091c4e58915136a27b44ce918122ce344c16f8dbd0f7603540e9880f068221440db424797de42441bc8b690302389431084d3048e344c6ec8b57077224241ca8bc0848f060431084d31c4a2fbc848837916d224444cd89d9136645945b18c2f1b7a192c1c4839501aa091c3a74d6586f22da44c0898312fa24144bf89911a260ce46658b4b232e39cc6de8abd02ae028c0e98d649db327844c282ff136d3ac64f08985136e267c8b589cc829305244f54bf186722fc273acc5517310526852898f135237344eb40cf8292033a726c31919d520862ad882092cf0e844b34bd985f22f6271ec1c70cf53816150897c9bf326644da89bd020625fa6e9c03d007e0bc26b8c3dd07ae050c0c84d118ffe2b4a687c9bd09de308c4c549538f4e144c1fe8952997715344df900d1ba6263247ec8fd149532a61568816853f0c7c36a829e8e83016402b874098ef1cbc66744b58d96411a1f6c6791bf219d21c2cdcb07da375c15284b4850f0e1414383b8986b30ac72f80d71869318e20e90d2904b010c4128402986b169425a43cb85420be41e58c44985f0c140c086210efe0eec1dc834b069a0e348924bef8b5205f430e4be5850e1e0a5e8c9a9134e318c4d84b998f521f4c0334b2385f22f4475c82e1210e14ca3b8d107141518c680189c8823b015408e899b205a27343b886310bba273c527c9b3184626023b8c7cb13ae277c85985378d9e14da318c3131ee514de3fe8573063e1f1a08ec11d086f15cc58043779cea27a20c1c54b160104764d4811d0c961f3c4d5411d80aa180c3008e1104be26844d485dd133e13bc4a288c712fa15443d38533118a439a033c0671406284c51f8a2d205604743218a370f96382c526411d80ce284c50184ef13ba293c08e89af0306405c5168377086e0db429b830f15b914de4e38c1f132910de50184ef149a1a242d389c7061e1c821bbca03147e28dc0a78a13145a25d447b832f95b631da0f7c6cd1e05060e03389dd13e2280c5168ed9029f1f2c5264067823a019c0a787a10f461f2c0c18a2713fa28348038a410a9a3bfc6248b3b14620fec37a86730d861f3c8a78a3c8307019c08e814f0f96192c702811d00ce060c21b80670ffe466c08e8067029e0cbc32187a100aa17740f78a0b137e28942a68c1f13190cbe3e790328307053c3e587a11342267c4d29159136215342d38be4829f053c4fe8a0d135213bc3e58a4103064754318910c83070ddc4eb414f83061f2c197814f139e277c31890b2829f1f2c197814f086e28bc525806b01a22c8c55981cf16ea28e48da8c2e886f1f2c21b85370c631f2c3648c348a6f3d5c3e582190a9a404c56d90aa829f1f2c02a85dd029e28545028a2f139213bc8dd414f865e1f2c0a78437942242b43ed86f90f9e283a0a7c32f0f96053c7ab86c90a6d053e804814f20fe26fa197d03f00a907be3618d0e83070ebc02a85dd133626844cf89a509de40fc4d681830fea1e9c8e98b688307267c2a689b11c9a060a033c32f03de1e843218067139e27344e989d50a9a1b243e589df214e2e12033c1ef023a2e6421b87cb00aa190c2ee880b00ce2fbc3188c2f0ee2279c4f986c91c1530be36491768ee3192c3b88ed921252e6621b87cb00ce2e645f7d1c914292e6632186310d862e644f38c2f13e52e6632186310d86192c76086f50e363e445234631947227a476c8a24886f267c3e5843683df015408e81ef144e27f450689d7135213bc49d8cbb150e034459183778d122702197c7cb065d07be02a811d03de273c4cd89cd13a60ddc49d8cbb17310dde4e789cd13a6153481680550bba26cc60f898083df015408e83770c6224ec65d81ef17de26845088eb10e9a073c34386a122ee1f2c4054bef8c62015449d8cbb17de177418c8ca91d622c8c0e780d11a222dd45128b7d0a963082688c0d109de17742a68534995324ec65d8319134a2a1c06882ee97df26b45158b9997762c8a0f7c11d06ee18c45cc89a1142207bc5f74b99823a0ddc318905d173207be18f805512761b240e4868303de083477282d2973304741bb8631173245225c8c31f15ed246e4c68c1f137d1c863d38c25151118c602a87cb127632ec2ee84370c622c8c0688721112301ac517472196460c4c8e484ef01a21b3c3e1854b0a6918c62ee8fff0c6228548ca89c88c6347242778689136a0f145904437934a26c42d391a086ef04744cf87cb00cf2814033880b029e1b248bb8b9080cf019c4fd86c3140a07f418987c31a2207242268f55195107f65c88a0480cf1de450289f90caa019c0a6c31f1c7904760048a3f2386) (q (ReplayFast.packedGroup 6 0x451c66d5243930e282461489e2a47327cc2ce89e0a3030d9419a4f1f8302300a71ec7d323012a962b28aa5015e149c6cdc59121512a968be8b6912f61fae163834f068a272a072c5651de61fcc36a87c30632039455284130daa3bcc6cd8cb50fd638f2552c6d50aca2b8c3e183191de60bdc3f987f51e3e490c55b8aa5083217743e48c830f9a48fc91c924520d602bc07780f30a4e491c2c890b10c3a1a1451586a31449491692390b1248a269c64b89aca48f276c4ea8c9713ad491691c8b69216236444f48c9713dd490692089bca487034436a856515c61f0c18c82f71de61fcc3fa87cd247f2da491f8379248326644bf8dd9936a37644d9523f934a279c91d89bca47b3bf44f789ad17b2271291dc38917b148e64c7898d192e264a91bca5100b936461828d909e3f1b443f88d989bf703742aa88d081cb3c7c5668c3b014e03946fd86111aa213340ff8fb6a46b15bc8b2523383960172918c1e5157d48be1f1842084832aac3c1851f0482422a0a5c14b140548b64b98a23145e164c5024fb58c0a3ed2915cef70ca21c5a914ceb3054a1c5c913c6530f4d45be35f916ea2e745cc28b4481823a12025b7cb6f14da0e7c54852258852102422b4ccf80ba1cdc6674b77940a2854511859316ed488e3848cfea4433014505521f93f6487660289fca3cb47944ee514789e213bc5034b9f973e18e2870cfab228e017283bc1f10d353fa621684db08ad3d667d58fe900b9218666681e512c51c9e7ac81b10e4e19143198be721c20aec1ab87a710bb20ac5d5889e8bcf1304266863e883741dc339406983b22174430881300d213e42f3841b0a65486e1d782b52151484e4d9896f133148364ee8eaf135d21d63fb8f38829f21d40a751a7839e1a6243ad20d10ea177490985ff1cba1f2c4e48a05234e2852909d2130f9627245178a050ab2485e90b87b0a4330db44b54155a25a1eb20a9c15502a60b82909c8750f96272490c86a71482104c9058c89242548663d792178606265a90ad21513323b6c3d852158f62484e17e830312f948162a58fe690eb053c90283af0aee1f2c5238a4b147246ac43a5211a4221ec243ac7491cd2191437b90c10cce242c54d8781048212cc773826110e948461818992a41f0884373520d8f96292a902d2050f9629344e489f30602483c2ff8a151e164832907c301145e3694906ca0524171ebc3d886a10a9637c2904c9e30a9e278266fccdf0f61481e43081d890b3066425984d7036a216444c52058f9629344e489f323563b3a8fbc9b513060aa48fb520385fe2652457c015115d479e4bb806d23cd480635a8ec0a3ff26043dd899aa3fb1c14383882a9e331c3c78c4b53838619d2439cb5305bd0a2e26b828b10e622628fdc21f065547e635f8c16a3ef2a0c4f151f58d5e1a52896d12d130a15644c550b1a1623f7a86ac11503320cc27a6ce5121aa3d328f9c115066147c65138c05144909361268230a3df0a2437e87829abb07946ae4f45807200d47a2891c995727f44f089b7195627ea8f6c1c505b1363e6c789a8a3d70aa477f487b9172071c02e45eb8bd621ea8f4c33b1051479e5758e1082870f5c1ee835d1f56096c0a1837ca29345244ed41fd83fa27325b8c2df16e238da8f2c689138d465e3609196a3c727e45f58a08a3c335841ed51df980a20f44c651dd8d7240aa8edc28f0da6076c0dc820c85070a4c1414f2b809e3caa7bfc6cd1efd330676d8cc112f947660e3820c9eab1acc7aa4a9f87ca2a7c773448f892a123c30d51d7948e191451c51c988520fe28e1c9ad0d52269a8e0c6c1041946fe137822ea377107c76251b597fa1e9a8d9c26f0f3146c614c81c5042907060e08674a35f3e8c3d851ab94961aa451c51a19496291c4858a38a337291451b86ff1499465e0f18698a32b05fc1da43f787ee1a528c5cbfd104d46065048bf9937a2fe44e951758ae22c02562c6c915893cbe3b78f2ea2df079418c916792c633328b2c7f30f79434e1d3842d09be434a8acc99b2356272a8a8c11d07ee130a527c9cf139a40b45275029a05227828a7c6f50ce6410289cc9db16962712109c31f0425449637a8db0a21b27cc1c489c8a20f26c448189f2899313242668694a1cf1f6c3ef870903d109de13b827b0d2d434e2b9845b03fe1f0a15fc66b057e1e9a774c7fd0d6e3ba2861c801005542be517854d142942ae0f28698a043191481050a1898601bc5488696a10f0a043ba507f8e92242a01fc03f00821a6a65dc9fb19762892837c69b0d2a09fc3ba506794021d244ff505f93422f0c4c3505d93c2278c4f389b51e5a260a109c7c30886084a261c69b12b61a5208ec4c709861a5202ac31912cd00265cc80090bfe1f4c02a400997321ea43e980090239411e7ab8996a00f387c80383aaa07f192c372503d8ae62c22814c9e3136a3b844c14e679a82430c1c48e66839b09640e6501381ba260a804d05f1361401e139879ca0073d5433984a100b91dc63b88a0c8f770a843dd4f57931e264c56d898c86ef0ddc4f54f558cee096433946318c62270279fc32119a93b9605d82ca9ae30a541ce8d709d6345bc4fe48ef91de24c44b688349ceb239c494896510692e665cc8b050291373e4d889c9054226c44e4899716c70bec5b14ced8642316e3ff8cec96170a4c0f082128293052462d8b990da2) (ReplayFast.packedGroup 6 0x204c6ea83e30a2d22ce27b84f113c6158c4f048af9aba33240f28a6d152205ac17848a389e2359a44dc035006e1924486488d8aa6187243ec6cd17011ee618f89008d0f0ebc15a85690ade2fa44dc45d7938a26fc35189c0891f15a48b244559ae626821d5c91b14150bf62558524853f01ec1d540818b26300a036c31305a9010604d88a8807f263c50689fd13823cb4513403b9aa2091a018cd0513f5007638287da8033123c28940118022381c3dc82fd0022381c3dc87b0802b0a743698cd88027004470387b915e1004600a8013002200747088019115e00ec036829e803b36ec79288a3003211541c48a99011e23c200cc01920b222ca00cc01300220054457801d007e175c3a68a990c2e00440098015115e00fc2eb88f10bd200743dc80310d46226c4af80191146307c792403f8d7a00fa018c6170cfa00c400cca9911e222bc00980150022010401d84ef09ee23044468571048e1b2400c88b480632a644788c630bd2004c00880150f7221f4040897700da37b429a80310d0e2a3c5f188b692bf25dc0368ab31c22185c4578013002a0044020803b0d92091c4518571118200246d5895e8063185c54c88f1115e1ee400980150022010401d8081006225dc03686430c9e226c36482470ae2228c4608c1f186a22dc5598e10953315ac0099056915f2bcc45788f117a6228a457c013002a0044020803b115e25dc0368a990ad60024308854697a7004c00a801115e62304020803b115e22cc6dd8f2d1e492bce00980150022010401d88af11661b3c57984550f7215c465f845b11e213442f48bd311453b1e2f4924e95e701b400a8013002200ec3688af29ba715c45c54dbb8632374a65fc565197d22be2b98dba8f73228c3dc88af0022004c00a854b16ca32fc4788041007615546dd88b29ba7005400980111ba5361e17c8f6a8f731de46c38b650a96004c00a8011008200ec7638ee30f7211641239165082600fc45a4ee39b0e3bcc5b24ec78ef22d9436a8b651b0e2404483854b00260054008804100761f1c12387f31169361e0098015002223046c388f10aa2228a730c389077136ee3678ec69b0f00542a58011002632fa5b2ce070a96004c00a8011008225dc2a288f10aae228a578c7b105fa2d9422a42fd8f5a1a8417b80150026004401d806d05fa175c5318af1115d0bf635082f7002a004c008803b12ee01b47fa8211003a3b8c70882fd1f5e22da5b2c015002600443d88a65060e479c45b44618ada39821a5c4f91b75027e04f827900121f4c7a9917c84f328bc91691f681b3202c6e4409f813e0c7c0a68278813f027c6c3880b0d8637c204fc09f1482320435f87bd16ca202a04fca390c8627244d889f3145e265c8be8323220e074c0ea87d305420e244bc893d11f6288c61187a724762a8c04f8bab01b20d2c1a68849106e20ac089859508c21612883d10713912d964e48ced063e27cc4d88b65159a034491d4b6599da496c5b292510ffa28ba92dc56f24b328bc928c617142a265c2aa9250a4af159c2178546a4ab128c254863ca4a722f406487b6a45714fc0b684c2a4531324261816d0a8947a618f8b029bbf1e9418482c6999329b421981e50d6a0e9c6ae8ddf007e33246e88d649ee33dc403c8d51227718dc31f8145031d3afe265845a9cb3209c75f82a10556422a71ec31916f91d5e23387570dc5372e18d90f8892f13c479e87db0a26092c0988497104e20740268843110622b471e80bf057a372c91587a69c7b001404b8eff0805372e28984971b9648a44074cbb8bc6186a624c56f1cf12fa64bf89b5133226dc2a891a30176456479d87d31375196618f80558cb201525cec33d23d101565f48ee900aa1adc56181fd18922e742f48ee917d2015480f86b7158607f489d8c4980aa396477487d30ad63552611c5e314453076614898480ab1adc5618ee903fa396402a854b248619662b58e5880ab2fa435b8e590a9607f47748ac3184601544f38b2113a63ba425a8a2503fa18cc3e88a2880ab1adc56181fd1cb2152c48380551306383c4f040558d6e2b0c25a8ee903fa2fa472c854b120e19642978055183a25fa02ac6b715863ba40fe8be91cb2152c611861d03022c844c08fc703ca3ebc02a83a31ede25da611c997145e30a44f946598a5e0b7465d8659132e38f44f9465985ba14bc611902919c61f6c4c28c4909de19643904c238a5e262c4fc914718454946928899697f32fe44f3525193e638f44e441fd83fa0c4c35b886083fb1adc571856b03f946761e289c883fb0c7c5f48ee903fa27248ba83c483fb3ba418f8be903fa45d43e9922c9c7b407c67141fd8d6e2b0c774831f17d238f4571854b22ea42b40fe85a7233938f6571854b13ce26f44c58a0901ba22a471e8a16a49f1554671cce30ee549364f0898517e627328fbc99713e628145118dc18302156c6014c1d9ffe30a25b8cb711aaa3ffc6898c1d139e307c4d94c1d9ffe47dc6aa8dc1183e30744db4dc193720aa43448dc10ec621ca60ec181183e30744dd4b719aaa3ffc689897f130226144c6898713120aa46b9864516e21d8c4c85147941213bc4fc5081936e27d404d88a913ed336e66d914713e9344e6899080a49727544ef8be713b135066a089c8a4932d2c82982e4a48f286451186ff143924ae4958a06a48b26ec1c489e499b7)))) (q (q (ReplayFast.packedGroup 6 0x47a41008b69068108063e6820089db4534808899c840335ec8f4820124c61b2c24787c901c60394689903700122c0c17b856b16d248fc94180d10a8615142ee84191fbe2af4570924d09e213b44f242018d9603949318ed9091e08044cf528789e23112942c0d102054a0e5149281932228746d589aaa4ff077c55f4d7b885e38d46bd527d93a227344c08dab133542164f989e1210a279a7c1c4671f05038e36780e2a4f7286c27889fca49b261427889889dd73a642944cb3937213dc4dd47f19a2632ca071c7f10f7a15c40714b1b8b263912100c9e113f2273419c924c81c71fc465787f10f9a1f2c1008eeb0f7a15ac2a58b1b1ec6038a84bd097138547fe03c80770eed469e4f2838313a102b605680709dbf26cc8ff89cc9bd337a44d343ab8832469a071ccdb075500f6071803c87570eac76f527796d2327274bce971431080693b86c30e5a19d43f882010f7d49e64e689b720661a2293bc72d0d861fc420d87bc9dbf25f44d189a11dbe266271ac56b0d7a10bc71a84cd220d35c603b8d7098ef1b1463b5275895a09645ae873d0e8549ce3ef8583066e042c19a4bf58b8a2fd2938c36d24df1fec3f7526d8bd2268277ac31f0392480410a825503923bd201dc03b0a8149ae3658c16a4d330a44f7526783e63f6a061c0c300e1499606888a88c27133430952638fea3372930c5251706163a92fc16d0025459e0f286bb22cd46fe2b88df087eb1e543cb84e307ea46fc379525d8eca1d9c009508b82c2057c17a4f198d820c643df87c31cb315cc4054def85fe1c242a88a831bde3e6478c88f90f460aac1568ed71cb219aa81ac993138a28447a0c0dd0aa222a214fc079053d325e53c89e498b31a9480a4bb782de004a5b9cc591ffd1ce618a8b72875301e403d83a88427015436a8fc31f8e07947c7816b038a0ea47a0828104261a62236c64307fa0ffc01384f116ea1d3464b87a70d16067c74885810e72028425c881710ce223c23686f721822a6c5db8aa0856f067c35186430b36167c120882b1dae217c334908b05760ada120c6a3237a1c3412042b7833e422c15082b7206a075a92dc99d0bc64946623897ca49f30744fc4ed393c626d47698982a48327e42f189f68ba31f4c3e685d0818b03140384b6385422d8a91bd10b032145064019140a4531f3c23f86f29b2719346c9520988263dfa902c42923ef101c22950b7a16e29328f3c9930aae28428a9c433225b150430291078a8a48ac2a050d98c0e150c0af8638a0ef481477150738cea19cc0e5841500b9415e06485c70a4d40a63a489909fd7264c2ae8a008e7f3de452644a7894e1cfa7e5d12d20e53b8e360854b1dc641347b5d2290a813d2e5268b71152d130e26484c29e4b1ad47814bc9a09a152c77185450a8205b47e58bc89dc710bc8264dd59baa2862732ca4b143e3cec5004205840a41da708c69503ee1a7a1cdc39b00252e4e51185f314291f8e7ee869522a641ba394ca1311522882148c36d06361f8c7088b9305a6030c0538729117a3f5c3e686c11cca3b8c1eb829103e20e9e34b83a70ee93b8e0b083ad214139961ef83d903e23d2c34b4e118d821f8c039836d06361f2416a8f03019a331c8858afa9c0f26ec2c989bc9b2f24cc6cb4dd58d52287a6ddcc571b2f24bc3d84c358d7e3542039c31b00ea12ac25084ad21b201cc1b68c3505a535463fa8b0e9a0b1d2452446ef80a2287a039c075095612b486c8c89063601cc0ef81bb035a32fc39d86ef0a4a1b0410884430d3132fe35d829d041901ce03a84ab094201ca1e7c31b0d7e0f3c5874ca79f9a3f1a61ac1bb00e74724038c07100e501d618d8d491f5648da039c07500e6004a5f4c9951442271c5098b118be62c425e9c76300b61c7c3cc849b0fa22f4c3794be386ba0e6c1ed4bd38c4a3a8a5b8ca030b3a28825b3c76b0ed2004a579c4eb0c792bc63fd836f07b12a662168d2e8757336c6aa8fff0756329c15a87a7068240a43219241007e453435f8b70952f1f7c5264a91943e28444c98a2b149615542ef8b66951f465c009497793f61aa4500491b939e0aa44dc48f18a4a149c20780c900b9230653589e88a6315b452c437986f227bc7d18a6b14e21ec43d789e913d6152c35088f11fce278c4f08b6d085e2afc6d28feb0a8209fc6da89e686f33e8c4da853113c60de446089e50f9e1f4c48d48c186f214c44f18fa3136a23044f987c90f9a246e4f689cb1a260aa448d842f0d722daa48dcabd13d5230648d89ed0a62278c4608f0113d523067d188c112bf32dc4f448c1923627b438d88c09237246c36b87d70aee14c44f185912472165c4f385610a4a0fec52c840f080e27a424286ff12be3da44f5495f959a30ec35c8d972455246e31987db13d21bd4460cc8d13c23e8c3d888b38aba260a1bcc5311f460de44e587d313ca13c44f089e3116623044f58e65159a1ae4264922a91831ebc35086a51be227a21bcc3230a62278c7d187af0f621a842a5837913c237c44f486a513d639945668b8724550de62a587a50a62278c7d189b509e215644f289e716be03441bc45319f4626d446089e50fa6272c154891b0f6214c41bc491b936a23044f287d313960aa43e789ed1f462af43d389eb0c8a27a43d888f18a5e152c7f39208918313dc2f989b5152e260a45bd10b031d22d63968ad687c7) (q (ReplayFast.packedGroup 6 0x293434591a113ba1f445228a490f9a45e47f38fe0a34327743e88a4514921f4c8bc87cd149a2aa4345917ca33b27743e88a45149245e43e68a4d0df246748d08fe118ca29628d0ca4913ba45e48ce87d1148a1f3452686f90d4237c455487dd1162218418890ca8d171be43458a20a33b27743e98a210fa229143e68a4d0df21a2e2b6868a8e9f45e44ee87d1148a1f3452485630e9e3f848bec6cd1be13f865268fe1146d1d3e2b186a11be21d3a7f0ce691fc218ca8bcc9dd0fa61f4452287cd149a29245b88c4c8e9f1f34554842f149229343e88a450df21f4c51086a120de132453b868b99fe28b2120c68b0e9d012e025824084273e941094d9185463642858d0b113ad2226596888897df17a429c4b738a062dca1a0d0ff06811d5e325875690eb156c5f7411b8d4646f2063c5c510e901c60638070822f046c03840eb822e01c2073c0e700e102460488070802f005c07540ed802e03b28b8c98513123cf44cb5159a4722792884c1bd0d9a0832856c1730c71423626f842b08a50dae18d836aa06b33fc4d250238d9646fa810c59d1855141e52589ad132627144f78507140140664f284f113c1403e51789f30302265a548ca9113dd1c46502871113993fe67fc87da9fbb3fe44fe4f9593923e5450a4fbf940240d450f4fb594c62902797c51b1afe2d8a045cf2f01153c664cd89d31a9e260276eca271d8b353c4c74923924619bc0384e5985ee3c0a71acf0b1421366e7f587b08edb29344d7896f13b9022e009876d011530ce2b38fb4980f15b42924b6b8f4a156428a4b2b8bc6160a58ec2d3038a2e8a12ac31b14a1051625683d907ae051412a805c9543185c80d4a678d6a0a44760412d825a04d44464835821e20d2527cbbd13dd25ee2cb8bbc91fb1af4476c42f16d50dae1b583d48fd705bc85047e38daa2c0c30b82b506420c644c989ef138a1f8c1fb8a01231e1f4c6d58a1e8fc73e5c50843f781ca0fda2f2c87f110620ec419880f009a2a842f284ff1c4d162e2b88c4a89db12a4368811f014e1f2c595875509da289c2b78c490ffa2e2c0578f630f8e27ac4e0831f1b0e2ec2276c11f204a1f2c59586ff0eaa12a40538dd313d6162c50684ed14f22ec22c5c11f0eaa029c7d289c11d8e263a276c565029912a636a87cb014e047c27682f7063e0c8418c8bd10c620a842c58c4922f202bc1fd84a90fa61faa2c5c7cb023e13b418c831f17a20c84053904107ee496453c837689db2cf405344a9948e28e45258a410d4639a2228c5b50ade17fc5718e3087ef15946cc81938f8605c6190880a823f029c2b8811e827b2d9c34c412189da25fc4cc83051369047e08f86bf0f7a1f2c64083210242202c3c7813d03fe1a4c22d413d8d7e029c08f87bd0f963204190812110161e4418c809f05ee3d4c34d87d31b361494293843f015e1f4c10781af16d20b244bd4121823e029c35f87bd19020c6419082f70f963d4c62491790b6a1ff40578e232106163c82087d3088e180c2ff84c31a262da40f18275087e083c0d782c908a2418208fc0a719020c6419082f70f963d4c35f87bd024204f400980cd0d2e1a540e781df03f210a4038811f02e216d4301926082e31ef43e5809f101605c421c87990dea1f4c6899249242505c6038811f0a4a14a4493907503261f4c2c583a502e104f6216869903fe116c26f84e1101504860f18edc819b38d45b640a7819a33b43e580a7019a00243e98ee9203245f2066c0a700121f4c3e58121027a3c6482080cd07ed1146619899c827b0484004813d089b17fc53b413d8f9603640044121864204f440080a700121f4c3e5916f160604821fbd1d708a2277a09ecb1d0011048647e812123ae28144ef910913610486820908d02420d1459d89a4824346e44c040cda27e45644e740a780121afc32c8f53063e029c06684c920de110c2148c0700e1033605380cd0f96002432c86bf182e1134405831f0fa604f42c78fbf14ce006c43082d5201e0cdc25487e311f9033600486590d7e0fdc0908059019a299a09ec0a70152299c05480a7089a002435f831f0cb21f4c3e5801b10c20b5409e833700f223f47ee906e889b00241e7c5731ea5048623a83f6814f00247a985730012293c47680a71f861f4c3e583cf024227644ea89df214e18ca1e7c7cb139246744e18633137d04860048a4f11da029c7e183cf035e02443e58659063e19f42bb8b03129e04848eb844c824341048b887db215a048432287491e464084192866b043e451c277802707d226147628a9e949f1f2c00486590d7e305c405831f0fa60cdc1e08fc7160623f682091a1149e409c8eb84519392113682d8688879f39640048f530a961afc60b87cb0cb2410418f87d320460b5c19b80af028e0dec02e8801079e1144581844d11fa46863ee901e91fb23f439d91a108be12bc2c891e3204e187450289970bb628528d0d02723421d245234e5980123d4c35f8c170cb21f2c02d81c520463eac72c4d6187be0f5c0b08d60a47f1914344516b863232028b1c7f30055454650789911e5a270a533c071063e299a1fbd15107ee12028a8c4c70eea458c03b9150a29b25cc5de437786ee27ca81bc997145e2f0c502501193c2279c5e189829db33b645144fdf93e6265c4e489b1145e45ac4ef4ed9a50227fa100c0e524c61b2c24787cd18aa) (ReplayFast.packedGroup 6 0x7f457489cd0b2226cc28987f31002277c68989cb194a266c6c380af18fa414c5ec4ca5856e2ba44e681fd0ade3d4a289c2b7005607f657489cd0ae232944d9851313b6038c4ef8ae9139a0adc0fe899b0d6e16443de85270ffe02bc6c389ca994b0adc28989db0d6e2ba44e68d110b2207f44e980e313be165c4e887cf1c66277c225924a98b715c461f45138a26272c57489cd18a70adc603c321120d144e3bc89d315d2273415b86bd13023e941fb851313652ba62818ae90c2e164c5a390a697931af40664ae9856e274c1e782b70d7a274c15b8ae92186272a574c57322ca277c584899b16d235f215bc2b715d2273400489d10d922f242ce859313be2f5e01689d297932ba400489d1139a26045e489cb17ae37044e94bd7856e1b242b98ae31792272c15b86c913022ba44e6899b1856273c2478bbd13bd2f2682c8ae90012274c5e4831d24f92f2657489cd1302274c2ad82b7001233544e78d551c1d2e9e3648b8095631b0c5584ae995d20c7c4cd8ba7139e03944ef832108963e944c089cb1366344c5514ba79f4a2ba418f8b6913020c844e5877313652ba648082b68c1f15943e1450b8a72183c5a842b795d226cc5d389cf0a160adc5e489d30ade1ff43688b8b0f8e272c4c0831f1f2e266a5e4cae9174e142c15b85711366273c5c589cb1d8e26025d3c50b01c60adc2b28ba713a22f247008ecd17ad2fa618c8c4a97af2f5c189858a97af277c4e9859721512f2628580e313be0adc552c56501c6053467686d102422bbc5524ba7856e142c5d3856501c6277c0a68ced0da204842288aa4974f0adc2b2850b0da2314a285c9d72166277c2858b478f962742574cfa5056d144e76389ce8a17275c85989df0a16144c15b89d32166277c4c0855501ca273a285c9d72166277c28589d30a270adc3f9856f168d142e4eb90b313be0adc28587f50ae22d6a285c5e313ae42cc4ef82b71396260407289cf19c60b0e7d289b2856f273400489d113020b0c28589d30b26178c574800913a2142c4e989cd056e0b0c4d989d7062e27542368c5b13b511b62f1859309e21a8c23685128a170adc81e89b28587152c28582b7930200244e689d113aa0b745d382b70a962c0476f90590daa112c8b289de856f275c00489d113aa27344c08ba709e2190c467894d12222f2415b80e3003e277c4e5859d0fb63e6447c871312a620aa15bc981139a13c44ea8643119e253448889db0d461d3416189cb0f4e1df45ba8cf5056e145428980b900963b5a5e4c2dd13ae13c493b42c38ae60b0a00fc31d003d2e9e4e989d70c86233c488855b0bc6164c27889530efa2124748887502ee044a574cc291395142e58489b2876306c42858eb286b3079417a42c3863a2ba485989de826304c41d882c306b1004614e84eb0da600543cf871d0e5a1cd445e88ff228206342668db707b60a0400841778bde05da57ec6b516de329224bc4971e75142e3d087a50a1521ce4df86a913891cfe203852489031c94839423d8ac637c2108c4092391052e350823d149212045018211146e29540a58a130e7e271c430874f062227c44ca913d135d1cfe27782a90e7e28843e787cb148a29343a4864506491cfe6b986450cae29143e4873e829710bc9188abf0eda271c0e78a2d05520e3c16f8c7301a215142a4854b132a177426180f515fa052c30e476d885e159c89642118902280c350823d0646084443987c90f9e29345b890b70eda229618d81ee90e728fc11e8a450c9622940f78ec106360c4437a89f1138e3e4415488731499229651f8a450c9608f419189af0b1a0a8c439c7cb154e2882108c6550902280c350823d064623dc49c867d04221a6c34a8a6d039e078c4e382a9071e0b7c17b8c731e0603443b68a45088e16346de85490f96284c5108d7301be194c40788a50d551db63e487cf149a2dc48324211890208f410886a106461db43e78bc9085e2fa23b6c7c9149a1f3c430874f0622112c7a542118cfa19542408a030d4208f447b8939148a10bc3558a13114a13bc10889c710c21d3c17b831113e226544d7833917ad084641c8429085a0aa41c78dbd0f4e194c407876d01220bdc7bf81bd03be10fc108476d8cfa21cc16f877504be0762240c481148a1f3c3e48a4d0d4208f4191876d1be2104c2b686771aa6072483240eb807a03ac056476d890229143e787c9149a08f41918a49146e1c247c889f10eda1f6c03a85911aa6103c603474f862a2182240c6a1047a1b5c5d38a130e9e177480b85f30ada28846f887cb1cf243342da8a55149a410420784071f2212044f8858f00ea388a5d3c6a11492158c6f88a55174e30ec264906e8e9f1a843a789c71ca237c4209854b0cee072436b823d064626bc2c682a30f96288427b853308322af45368a3e9ca31b5c350823d064628dc52a864510c20c444d7858d05461f2c6b98a208e9f29243a486d70d4208f419188f7127225d4154874f14421f2c526858d0df233e451b87db1ca21f743228f23152a0d243d3821f0916462a3a7c2dd0a5e15dc3458a371be2152c5f4468b89ee48fa11ec8f7127229244ba89dd0f9a1f443e98a4d148a28843a486f922f21d3c50984f7233a271c7f086a10d1637c451b87db0fba19147918a950b46168411e87a708d220ac15681a3102d3f864ee87d1148a29243e991790f9a))) (q (ReplayFast.packedGroup 6 0xf045b2825f052607843cc828104f6184c1c6838305ea00a416281af035a039a0bdc42723ed00a64d9893714661c1c00f902512ca24a408090b919062d6459c8779054a0a9c0bd81b7005233dc413883b101e088423286e882f7215c42a882f10de05ec1324613876a04bc07e882b058e0b3442a82a5036d0f063028fe2857b181c4ab4255820207a45648a330e0e007c4b28929217209c46418b5916721f5c6a08e671bf231143ef812f03a621720d3c10121721ebc0bec30b136504b63fe8f6282031f5c080919b025a374c49b412d99d21f5c080919b025a0c745a3801f0012491c278859d126e1ffc6418b730e4104b656487d70202466c49b8ce918a61b3c3eb81012336007c0049247168e24dc3ff8c8309e216743ef87a71b560a8415e8dbf1e76152c3e3410184e2069c3528ce91b2e04b45e38271062a09543d891df1592040458790511f7a3592080c9b304e2069c3528a33126e007c14e86a1025a2f1c3eb8ce918a62ce437a807b096213843cc84cd1fc62d1c80583c102fa02e479d8b6b0a36491c6de88251dbe034408043c199d209c40d386a520162d1c519896518a62d6459c91fd11020f0407d8b6b0a3636f420143c1967224dc3bc8b5904e2069c3528a330e0e2594414889709b233a4805862318a5095613881a70d4a33a449941a799d2314c7a587ac825b33a462985530f5a33a46358c530aa609c45ac8b39126e1de4352829d1466259438387c505ee365c0d383370fb204b4608888d105205cc44b83d509b212c458741a78fae007c67482710d4a314c6cb8937053a1a8429786f50fbe16442cb924704aa1e648ff8613187a1ddc263858f034e0f0212acb5904e21a945198707167225946748c530fae31ac3ef85ad1052209c2cb9247003e1f146cb82f712521a842a989370dea134427084e70c4205cc679878f04aa2c3c80280d106ba14d429c89d90f4a2ff420f8e1523f533ce14e8f651cfe0a041ee4ce98dea24dc64cc803053a29962758c988997168c68f42719bde007e3eb82712336047c3eb924714ca42e44d987d704e2466c49b87ff0d6e132c6a0801f15d236646298dfb178d007e3eb82712336132c00f4a658fae132c6a0838914ca2b241a78aa3136529963eb893704e219648cd412f86a61f7c09783b484e333a42658f2318a642e43eb8d41060224dc37a8a651d9e152c35089b31a6a30e45e38b4704e22e7e3028c3a84e313ac8a9842f19e62e7c3038b6704e2004a5cfc4eb1bc2495c61d8b6702be2e7a674cce918a63c8e7a58f2899d324dc79186f510060a746744f298fae132c7948d409e97157c4d94f3789c2004a794c7b1060626ca791c6b9126d27664ec86ff13a92ce6389870514651a7e175869e96171814303801295d71aec85544cb899648c45e344cb926e1f5c37a82730632466c4d982f71a6909ce0f28f6f0d7233347d7816b00262d9c1398b0b232e11043cc445780ea30f418a8aff0cde03a407380130862102c59c43c184aa1f5c6298315113a3b7c5e389b30aaa1ddc26084cb126e0a7437a91831cfe1ffc8cd883d15922bfc57583c105a607d422d845700ea15d222bc45b08ae103c2ba4255913a24dc14e87d70dea3c8c8cd902b1cfe1e644018c531366157c18a893709ce1384587883d15923eac55c825522160172791cdd3014d3b7e3bb84cb0c12152273fc79719ae1dda6f7ca310dfe28ea00fc7d71a82007c5a3893718a61ffc6e489b31e5a2f1a00fcdef126e1f5c4d98e7f168e0024923801f159202ec79d854b1715007e00f89369cff24dc728c56f171537e64f487d71a82399c75c4def926e200c0154d7d8556489a65fc1bb197d314e6298a2499ef33dc519871511dd33de38386ff1ce931ae29785e9201a314e37f8a28978f283c37f8a0a968f27fc37f89fa961f0e741cf8012959337e44d349b393221bfc4c648cf90063eac1ec83d7031a0a6c02e42c38d7213843ca42b7853232620fec2b713be07f45878c5315910ade15b9163168e274c5e382c3119e26cc2bb831324f92f1e4e98577056e260435e87c31e8e15ac4e58d55058627340fe8c46961f233c4d982c3139a07f415b8981178e31ac3f989d3161e266c67b8da913a133de3e58bc698d7260415b86bd1b9233dc4e74bc793be233c4d982b70d7a314c16189cd1afa274c61f856b178d30fe35e8c6b187d35f64ef88cf13660adc35e81fd0ae62b8c73f90a899ef233c4d982c3139a07f415b91770056266c5e289d2961f1ac48d448cf856e1af44678cf71afa2c3a67bc2c3139a260467b89cf03fa30ac4cd4d7d99ee414c4e788cf058627344008a8713a533de46782b719c715ac5ebc3211901244637a8cfe919f0adc06682c3139a26044e7855120a60b748168c5317ae277c4e589db03fa233c4a689111a2637bc5c289d497af272c4c08ce3139e3b1c5eb4ce399c6314c15b848f0ad610bc01d81ff157d338e16e82c30f861efc3f9856b1e51314e6718c531395338e5c582c30ad640b40fe89810ae6274c4e682b70d6e314c4e58ac3236d314e07189df03fa0adc1d7865921512ba62b78f368587314c57482c313be266c4e581fd24350b0e15b86bf18a6272c4c080e5139e48d44e98ec705852c4e2b78b12994b06bc67b4387870e05d41dc4ae9863e241c15b451382d603b20fec2b715d227340fe856f22d6) (q (ReplayFast.packedGroup 6 0x3ce17280f30a3121be65c854d07f6186c63a8e36870b32e42a68b2d1d4a0e12036c0af00d92136274886e830b21340c2486f8b86058a42fc07b00ee18523f1cf9103f91eee2ce8c4c8f1f0fa42c04751863e2df2276cac502e224021d5c0db01ae29d20ecc5711fcd02de3a88993016e292c3e5886f03b227141d584ed16222842276c3ab0ea202dc52587cb10de264c3dd848f1bb6178c27690670b261f8c6f38d5124d113b63a880b714961eec24783f687571d4405b8a4b13261eec2a591651bb6156c2aa906707ee28420ecd06b22d615c43dd8751016e292c56a87cb10de264c83381d922ee2b8c3f9854b1bb6164c2f1926883b3379c3a880b714961f2c437906709e2264c83591631d92376a05bc0b720ce1d444c981d91bce41ac1d584ed138a1e3c3e9886f0b3a30ac6718a108f1f264c17d82a101764152276c0b720ce1d444c981d91bce02ec3eb8a4320d61d148b58d5d0a9613b473243ab816e419c3a8899303b2379c6e191a3069e276c3e98f3d10dd076605b875120d61d140ec83ab1916073c3c78dc310be1f4c7108fbe90bf264c4e282ff1dfa44e23c7c7bb07560c7478143ab8ea2264c0ec89c523d2284406e80b720ce15446e383ab0fa622a443743ab948619148a441d98f762b8c2b587bb20d61d148558751016e28443dd8ae320ce10645e58573145502de83580b71b86076418e890683b31d443dd906b016e370c5898ddb03b2284480d8de7120e264c2aa874505ee0c5c4e280dd0c920eac29c41d9a0d602dc6718dc2816f02dc6f387bb15c602dc6f383af0fae1d444c987bb0aca15bc5088ddb10163b1c8bb89c4816f0ebc3eb87510f7602dc2b2856f1522202c3e9878f0f7d02de3a88993060a0d3c1d78a430eba25c4479906b0cfa1eec3e18319138a3bf46c38eb9016e23340ec8a7910be47f23a8c74920d61d4451483cf112e419c3a48751145240a443f8a471bce255c2ce8a1d0fa607f487b90f11b8612a44008cdc92af1d2443f8a471f4e1d243a88a2910fe291c835880112ae2b1c68a49578e921d442b98a28912f1eec3a48751145215bc3e1831f0f761d243a88a291626370c6f3874910fe291c1a7906b14f2409c37a8c8e8ea31d2443f8a4712ae379c81486170ea21d4c44b90672286156c05d90b502ee283c62a89c305f61f7c4d9835706aa1c3c47749b39ef23abc24b8a1c912f40a444b8dc3180e41aa4abd0290f76225c6e1831d0f86152c30b874910fe15ac2b88a0f20ce450c85a48978c2e1d2443f906b0f760ebc40588971bce45dc4e18ec71b92283a44bc74910fe185c1d7880b148e29ec77d8dc7158a419a43fc7490f7621fc6e18897246a376c8148fa513863b1c1fb8a0e926f106468c48978f9621bc833887f1b861d2481488970fe6376c8b08c2c912f40a43e5886f20ce1d2483587bb0f7e225c49b9163145124de507859322a22f141898de6912f3724835487f8f9621bc3a4906b0f761fd456987bd0a9621fc833889719c6283a44bc4f10be6425a43fc7bb0fea2b4c3de854b0f9621bc91a8d991aaa283c27b909690df287c3a48a1c90db45cc334485d93ca165c4f947bb8d7a41aa3d5ca530f5d08ae1a287ba83b701ec0ed822a8f1f07f415182b513de264c17b8eef0632271491e80ef1771184e06080031ad5128e65a8373196a072c16c8cb50396173c39b85230cf1125e3e981fc88cb287c4c98dab1359032e03f80cb20f10e1e02e8e5b0c6e128c292428d8316004a138c59d164109564c480bb13ed08266e982090da22cf2110c7fd0ade1f1a104c31f133226d40f4c02914f1040643f83e4805326cc3eb8029233607a45a3810122ea2b22080c7d7020242e41048d411cce1dfa0f4c7d703d200a48cd89370ab615446298ecd178d08260f4854b126e1f5c014919b0d9e08245a3855b18a61ff418c87c684131f5c0148fa5233507a649b87d70052466c3678101217207a45a3857104121ff46298181044209542ee85e3248e2b8c5648f351c6109563eb8029233615c449b86cf0f860bdc6298101217218743ec8fa51cce0ed2110c7d70052466c49b81e9168e08243fe8c53020242e45e38ec71f4a3502104c7d70052466c49b857116a907a649b87d70052466c367801f0dea07a42b582210ffa13ac5c487c70f3e1e541048ebf0eed08863eb80292336040485c801f0a060024923859d1e3e314a0f4c10121721f5c014919b003e140c00492470b3a24dc5e385f303d21ff46148c5283d32f1c08090b90fae00a48cd801f0a06002449b86cf0dea069c629914d1e5a2b248bb8d40834f1b3c27585730f3e1f1c1048f7082fb167424b40f7a1b62d42014c101217200a45a38c39136500a608090b9005205f43d84029834e09c435289330f56152c13886a5003e1a8408090b90f5224dc37a84eb1366155c5e3802903d2399c07b91ff0c0e1e6414282990772396c85640f7926e13ac4d98557178e03dc1e0801281ef2d6413886a512ca2ce45198707020242e43d58e67025e20a443687d71a821a8449b87790dea097c149828d0f320e1c1d983b91a9a387c13d8cf7066e1f6407b89d9066a0b843e9810b0f4a491c2fb858283d313ac2a582bd07822d941498fbd05021e62014c54b126e13ac4d98557178e05ec30b8a330e0e259428187a9020242e45ac8b390dea2b240f48255057a) (ReplayFast.packedGroup 6 0x2e6c0ab8a4907230c244c9426982ae00341a282a312de1f7c67e8e4f0dea126438483910a06219c2d1826917360b2c011881d105e210c43486130612294a134c867068a33f472787df12de126400685a3004a20bc43482690af6215c15183f10f4d219e433815712de1bd4384839114a721f451b4391801a055c54e88f714063d3441d88471c76294c1a287df12de0a8c557839105952a76529886792de1c24727834519fa1f7c54e8aaf025241ec13481991ce2219a557c02512de1c241a287df0932393c67e800d0546207441784c91096215c43487a7036e09a405181992135088e71d83450fbe25bc1518509016a1e9c08a815904452a761a287df12de12647278cfd001a0a8c5cd82cb0612008c099881d105e212c42188690c260e4628480b50f4e088c0d2c391072606948f94223a1a22cc411181a494a70d140ab87df12de12647278cfd001a0a8c2bb8f3d0b462dc446b8919103a20bc415884310d21b0c5cd82cb0612184a361c3450fbe168c4b78499001a0a8c3618a5294eb08ec8684269868a0a8c196907b04d208ea529c4c90f4d1ade4b785030e0e0d145f387df0932185c00682a3159e2abc68d889f23fa215435b8001036d1ade24c800d068a0a8c35b86c30f4d1ade32987070d6d25b61eb8ff7028523ce49c88f714e920d63638f648fd7055c47b8939001a4344598821d021a20d23e1c6c71bed1ade6ca86df0d6d1b0e2bd8bab033241ea35bcd6f066113261248fc907e10d0e26487ea83f30c845be415782ae07e440083430d6315bc5ad41f98d620d0c0ab856f03f20ad44f7896f0e121bd44f4896d1c7a0482358c34302ae07e435886b7093627a235bc15706862ba40fc86b113d60d1415186430f4e1ff42b782b50da23d8c6cc812113c60b1c27b80af1cf22792358c1571ca20d0a24dc56f1561055e1a181f902ae126c6e989e68937055c4b786f509361b0c35881af0ce91ac624d834506862e6c17b890089370d1456c8157068607e42278dd313c9113e4b784038f9e00a21f6c2fb1811055e1a1800d068a25bc3ef849902ae10f475b8be71456264c4798ad90b5a20bc40e8fa510d2212c4e28ccb071e0bec8688aaf1d5208ec111c0650229055e3eb834302ae13b4512415787da1f5c1a184ed068a1f7c2d68ad90686003451888e7146a33f47278e57108e20ec7d28345137e332c1c7815721a231cc0e981d504450fb61a283ed15b2100c50c87cf204d100e3eb84ed06850fb64b786f5068a28943588675035e262c5cd82fb22de26f21a1c34505460ad41a1849b0806113c6f58a2512de1bd41f681af151a0b2a227c3430caa126c1a287d70d6d100e24d840306860d143eb89f9089e195435bc7cf185d113e1a2896f0dea00244fd86b10cea06bc5cd82f7153a1ffc227449b88060d0c861800888070d0c00481f9068a1f5c15182b5064642144f08403087a27bc35b87fd0ae61f1c17b82c70176260a201c0090cfa0d144f48d9f12de1bd433a81af17360bdc7b9434383f21f5c1a1915918f50d0e24d90c303f20d0c20189f71432279424d8801131208ac37fce4d1375126e3eb922d18f5100e0fc83451c1a27843eb87df20b248b21a1c3450fae100c47589fd125a286c7ee927b0fc21bfc3898715001a0d141518d671d66191c32d8d6f212a0d0c64d440383f20a8c56d86430f4e336c80c84031f52287a201c4f114023ea466d41f9854629e41c18bbd0dea434459882170806294c32a802915a607e424d89fd0012190c59a89f689370a8c5de859108060d1436885710f8635b429341f98fae1adc3b18ea31b5a1bcc3e7922917a6126c3ca87fd03f2241c9164ad3868a0a8c2818e7b0f9e0d143eb917094a729e415183831c362ef424c800d166204a45298acf105e2abc86888571671294e5de8a790806294c18282f90ef20e0c5988129093243441518e1b001a25fc7848905130a26344618e3d1156209c6fe8717043e1b7c8da4a53860a0be41d78345054637ac4bf8e0913161ff47264403977a0e0c598812914f2126486882a31c3600341a2840300460254417882b104e215c4348841108e294c5698a7b16722e6c18280c104e2142408a8065034a1e9a59cc199036d2b4e5008e7b1325294e53c8bbd09320e0c59881290546386c006834521a2100c011882b108220bc42b8827012a02bc2c88503194203041828aaf033206dc1f88709126a46d45084403858e0b2c18280250332264c4178a7b14a500360068951010a020c1a28383076d0036201895515a625d46e98ad312ea100c4aa8971001a25244b88ad312ea25bc37a870912ca2ce44b6caaf035e38fa006c345001a258456c8cfd12ba1f3c4b64b3985f62502569c34505462b4c0578489058d2cd62bd87a6965b1aec7b24ad3880625541a287df0b22149c5f0848986122502201cc7b0b3a257420189751282140c004822b22de2522201ce8712810fc632d8e8487cf0f9c2c08e3709120fc425c84031b12108a564c40700fe14a2563c6af2055178626985e10c35005e61d8acd02da005a562c7ef1e92032439b4a918826128c29580c90e6e2cd43f74a5390ae06da507c257028e01724ecce97131a26fc7708a0a936728144f989971392285406e85511152288c5fd849692af2b6c3848ff8919b190c3904897941a2af4507487f9326280450f90211421)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12402f806100c6011473a861f12c212dc4a28489072e2c3c4a685df1286190c538897109c6000c6b3897908061814300895909ee2572201c8030a9618dc20189408bbf12247ea89710bbe1eba361c0470092017c0308063008a39d424487b3235a177c4b48fd512e1187e24490e90f6114262448a6a896f12dc264c4890f6107be18881ee896f12242a589410abe15742ab896112aa256415e83c100263ef41bf8b0f21ca2542244c4890a110fd61fa8958891312244b884b70c3e1322309c1c9093912de25b90e912c1122630984891289184e4a083031292184c4b486b783ca3dbc653461385ee12dc4a083031292184c4bc896121d21ea4031806100be012402280470d6e165c4ae91dd1e06198473a46b7896e38744b04613853a3c441b687f9171a0f7c1cf8fd0896f132425b8085010e2504184830b128a254430986b712e2177c3c346b780c6018402f8049008a011c14e8803002a1eb4350865b12861a944b281c916fe40c232dc769194d193e3638b7e8c271d14309801512e119365d1818d117a49c230fc5df0f59184e3a2874d1e0a25a22efc6a90d4e259457e8968896f12dc284c95106162502264c9490606250225bc9410a960c242ae894512aa2d3c03a44b18aae250224ec36d205d12666d5895488ff165c2ef861e889f0d3c84c44038abe15744b085c512a90fd62f4862087e32d9c710439387124392198c54b12c242442f4856b12b109a63b187cf0de6127423f8dac8493288c68c8a14844712dc30e41a586362cca0acc1590b46168441741598fbe1f6c1a98713105d04ce14b805c8253017472d8b4c822b1fcc3df40c18cb2202c8fc40a39932013c04cc56d1e25000e060834500021f7c0018d1b001b0c241838982800700044b783450fbe126404c8249004a0034151881d0992212c3d3811507260e0c48a81a50146000c86a4115868a1f7c04c90d11662066408a40c182ae00044b783450fbe126404c8249004a09a400682a313e20e0c8688b31033204a441788ab01821e9c08ac57b01450306124865b0dbe1c5a051c09912de09241a287df09320034012882f10d220ac42a881d10960a8c0db8be7212a028c08a806502b229d2000c26902ae0004524893513260694743813280030d1400080c104460b2c56c892503490b2e4c48d4f142d088e00080c1068a1f7c4b786f5013206bc2bb844f05961f0c11142cb8b4e3a1c4c54223930a04ce4b783450fbe126404c8249004a003415183091a3a353c44f40c182ae1f5c000896f068a1f7c24c809904921bd401281af001a0a8c6a98a2d23ba37ac6908a03105e21a426487a71bee28dc8cd81b117ce088c84a400182ae00044ca81330fae0ad419180c1138e0bec16540c190060c5406042cb868a0a8c0ab8001132a0b1c05d8a03047e1f842c880af11c508fe37a8c98800304cc1a287d706461f7c11f8d1b000108fe40182b505ee030476d40018546003404c8025068a1f7c4b7849909921e9c124882f10d2185c1638509113e06942bd800112321adc84a41a5813225bc12483450fbe1264012800d059504ce40184e3026608fc0ab8939096201e404c8025001a0d144b787df0dea126412481a51442168c6bb87eb148a497414e879a847f02640128157001a0d144b787df093209240d2823f120a2624165c5a30d8620aa11fc6a11f0d069656384028267138c4018099035e0d144b787df0dea164466b879505361d942668029228203fe3e0867a81830a74587896d193102c62718cd70f3a339402788dc81330a8c1a282cb00462e6c134800d12de1f7c24c81330162195404c80c1103a3be4425884301fe0c243d386df06560cc40ac80950c26045207fc00d04d20d143ef896f09320a8c16580230162195409980c11df202640ab81a5138e1e9c1c780fe834b055c0068269068a1f7c4b7849905460b2c01180b10caa04cc0608ef901321bd41f88b9b05ee2af41398a3e81ff1b7c86840c185460d144b780c11dca140c38387d713221f3c8b840c185460d14165896f047e0cc404a810b1c36056438380b10fbe04cc37a83f1015e2e6c07f8bcd0612030441f8847022a15dc56c8edb130a1b1c19186750ce606f420680ad007a262c4c8898324ba200c1fa40ff82ae280c1f8896f0dea3234058409981620a8c1a282cb0fbe04cc4b786f507e22e6c0ab800d0a12026407f823f1c360cc40ac857b022a212442080c10612280c51091dd170103fe04c85090266164424c80af0046207442180c1061236cc50140b185460d1416587df026616444b7849907e202bc0118b9b02ae003401486d70162142404c81a501820c2417d80ff01e224e451b8a03138e3adc46c882f147e21a4111832d20f642546bb8007033a19342bb8d5318fa1ca2326c75f104e1e84418841f0d1d088e2bd87cf144106961a287df12de126400682a3107e210c423881d047e386c19883930af60452058c2a3068a0b2c3ef813312de12640118b9b02ae00343d381a5061202c449c8a371dee43d20d2c2a30f4e25bc01486d7068a0b2c3ef813309320fc40118b9b04d2055c00682b5044628dc4948ef920d208fc70d88d9066228c404a864f0c9a206440d884b108621a40d286139e7a0302111c3450fbe04cc4b78499004600341518eb71d662074417884b108621a430990950b3a088a1f8c269068a) (q (ReplayFast.packedGroup 6 0x12c449a4489837a24242448929120a457c05784030c1e24e401980350abe0412244c403127200dc01c84888787100c49c80370072122448a84031272154c49487c1121a142420189390fae20243d781bd121211fc48e86a10ace0724188868307863e3c0f08db50a851f062018939122a1a3601b80350d191e1e201875f8f5e24e2284c4031272183c65b850912511a361c48c4e8c1f245449c855386162412284c403241624e20dec403127206f4260c309120912c601b80390d4e1a320dec1bd122a142449a8803124a100c49c8d4f120906f62018939006e00e418384b1124a130428489350fee06f45a889308a13100c5388938837b100c49c8307075e201c2018939196e24a438d847f123a1ec43d7854b0d4238bc33a81bd09d610247d980e7057a30cc00944c1880624e4183889a89630ebc2018617101212c43e48930896300dc01c8b50880700dc201892909622dd449a44b18962100c49487ff122a00dc01c8b7908fe247401a86a115ca0c6491d890c896311fc258891c880711fc48e8403096347a4484440388fe2474100893d0cfa100c48c8009124216742588f3f122912c61008bbd1279100e36585650c1e38f420144999bee071c65a447f88fe248427b8035007217cc29d447f806a00e423f8939093224942a98bee893311fc49c852f093224642a78f44893311fc49c80370072397449484898d4a2de223fc67d001211fc2b785b5091224d43e5893d15b6296449444898ffa00242da8c490ade13ac74a814120b2058a23fc9250bd200d401c85390aaa2412227cb791251100e17b889a87eb152c1fa891d0a9e154c48c8fed12490fd6359842f16da114c260910687270aac6544331936e153c4dc411583ca021e7e3831112c5021693689a481071a843398a5480c71b4c7b24061943e038c5104049a45a336c7ff804922b645140fd82a11dfe276202fd22313b101260fe81571fc9011e2d78d58808745d45e84021808a00847238042808b011c022804900be0184031839312ea02144a1840312f2020c4ae8009010e15bc36a8e5d089e0fd2043c941022a25644b085e90aaa4242041c40312f204544ac8083010e0cc423f896086630e4c4ba85730932100c4bc805f00c2011c0318045009202144a183310b2216744aa844f12e22b6c52c8964889f0e4c227897486630e4c4ba8499066225542448971089f2e2c3fe822112a23d8c18f844e89130e4c4ba840312f212c4244831f12a22ef44a24499872625d435086d109310cc61c98975080625e402f8061008e018c0228049010a250c2848949063238f43e38e750ffa0cc2284c941022a3d044ac444f9292113c4a244b1880625e402f8061008e018c0228049010a250c1c984b112e9126624c897089632b6c4808964889f113c201c94108060e4c4ba80e312e204544ac805f00c2011c0318045009202144a184990d4615c47d28965129207e43a880dd12a248ec4a2449980be01840238063008a01240428e83128512261c9905912e9100e1c98975010a002408a8cdb00be01840238063008a01244a187cd129a100c4b087f30f9223bc325868923a62522201c955022a25644a08551072625d4042800912ba020c0404115810a0e4c4ba8403063e25144a0811512f20394004895d093223d44b04115872625d4201831f128a0bdc08a84b087eb39d4198cadb12e104561c98b0512e902161c989750d7e02144a28ae306620e4c4ba8085079e2512042c39312ea02144a4916b0ae60e4c4ba808512920cc48b54085872625d435f848912a20c840428b13022902160428979072625d44aa83f512ba1f4c0ab894c87eb0fd44ac808512f21674615894089130214227c44f12f10fd60428979072625d435f83f512c215a48b58ae3128a12244aa8b13024212c2244c39312ea0fd44b0856922d6252435f8ae3128a02144bc84890b3a25745af87d301a22c546898bd912a112261c989750d7e0fd44b0856915c625140428979162a2ef44a843f5872625d42b5839312ea0fd45eb895087eb02144bc839312ea1afc1fa916b15c625244a2844f85f2113a1fac3af0c2e25e41c989750aca25540608efb1289045664089610a9637fc5818958810b0e4c4ba80851902152c35f811512c2020c04383f508070e4c5818974810b0e4c4ba808501060bdc190831912a239844a443938a12011c024805f00c2018c022875f1cea1e1c35489710d4a25a424484eb07262544401801508062d9a3c3c4890f5d1d7e24487b112821b342a5855d1be22552394c78b17c2190238bc5630826249a361c4e319ca18da30fc5c31d251326251852b082a002c16c4403831625043d8854b0aae18fc30389588727100c4a48489072512de72d8a5880233264008873306dd12c622789508807100c4a884b7091212c44a68945089e1f344bc44b18806254425b894509120ce484c44038992100c25889588807100c284c61f12c1100e18a840312f2142433782ef05da039c07481e11b6a004c2188d428a1312dc4a2839700022532201c05f00c2011c03180450092100c18a88af128612dc4a287cb0f9225743e688ef129a192c1518509154e25522efc72d193114267318403808e012402f806100c6011473a861f12c21b0c20185df0a1225c22efc54b062a25042ae855712aa256436984eb02f6248a201c6c3008e) (ReplayFast.packedGroup 6 0x27dc77d8a16904b26243658109063e1d448ba8f7315ca152c50b922d1aaa30a2084c6ff02121b2c8e3477f83924712084c20113461ea450386ff0fe6355450b86550efe26ec71e8989060a06042a58c6913ee09545e28e5f021216946eb88248eff1bfc3f98a07142e3b1c4c446ff99ba279437f82dd07121dfc100926b12562f644d1497193123e5c6c38a071b3209523bfccdd13ca288c37f8989071249ac3bf89a284db067c0d1826c92df349420a807492db0dbc93749699bc230ec56686b90ed248aa4b2d25317e9258610e821b11dd25760af83d492b31bdc4f444998d9a173c24c47178d9a390c38b84998e6e12624aac0710a4d254e4ce863f933218fc4d0495186da0a443f785cd00e92396472881e852f105414b409f8f7a1ff404f494d8d8e252e1888f02929348cc818417982f221221d5c21d043e0eaa4a2c7cd13a112e6325874d0d0a12e46074931816e24c2397c55d132112260e4831109123d6a14bc72f0cf506e60dc82970419250e0dd81a49283263c2ab8a0c927b26342ab8a0a927304d44144935980a365a498cd05148924b617881cf179d24a638387050d19249e2c48585106616643af492593d23b1c51249218b2621ba444c8891b89085616882cf042924761a691948203203c08049199a1627f248ac15703f924364cf809b24752426407868c920b206434642218da20c7c1104393942a361c4d0415986ba0f5a019c03307250116022815891e7011447948f5808a3be21c2c033070905f6019804502f90eae01980450755179601980450bc923be02280331f0504c602281308097011402543e380660f8a472c0451739237601980451dad01a6019804500d11c9e02280330e4d22be02291fc915700cc5fe489f808a2c8a44dc03317fd09060228240902b011440a48678066254a1e5c0450795212601980451781208601980451041210e01980451add21060198ef6906f00cc0228f20865f0114197483380662eaa418c033008a2392417c045129520b60198da0905701146d34829808a227a413c0331a95206e019881a902700cc40948178066205a407c033101d207e019804514e520760198045106d206602280331065201e0198045103d1fae019804510591f06022881c8f0f0114417404d808a01323afc04510551ade02288288d1b01144134683808a2a2a31fcec712f9175e86b89e68aa715342364513938a232c4df85d7008a00cc321874d0f4e3acc08d8c63054e1c2c53f44c1899a1852159c033056512c601487da88ff1ae43b6447b85e2144c176444f86f227c21face5b0ada23c21e1d08913b906f6369845282d3277451f8a37230a271a083c9cf1e162732045c6c10115028e643876c810705a419a40398f52020c3d7403598fe26fa019c033127200d401c844f121900e601c8107014600d417b803312720f0c48a81bd125a01cc57e82731252315c49a4107806a00cc49c84c11211028e0198939014624742ab8904814700d40198939120a0c0c083890c806b00cc49c8039037a24b401a847b124a028c49a86a907ea1ec2051c0390ada0f0c48a81bd125a0a7440184eb002a2d9c0c580a31b6e18fa23dc03312721ec42af890487eb24a420983f4878700cc49c83c30d1a24321e1c107120a24740198939061634d2083c1bd246224b201cc03312722464482855d00722efc48a4039837a24b408389290d6a00e2083c107126a24640198939120a157462b4107923200cc49c89050aba06f44968e870f62242418186b71219040e18a88ae807324640198939120a157474387b11cb2242201bcb671f7100d63af80338066245482c8925006624540de892d006a242418e8907006e246201ac3c3123a24942f48033122a00e401a8e39123100de1e1891d0bd200e471c4035878624740de892d006e316c6e985710fea30fc4828d01121900ce1e1891d0206243423d8925120a00cc01a818105fe1554083447b820624342b9847b1602242223dc0371205040e0de892d0206100e2b9916a82070ebc0de892d124a040c484831301821f3410941039f4a246401a810312090f0e0de892d1b920f0c3fa8915037a24b401a856b23d2242491d916b12190f0e1e1893d037a24b423d89350ffe196448a8909080624843e7811e8807100c4bd892488f706f4496847b19c6245223dc77908060ebc4054403878624a43fe87f3100215a449a893d122a1c240de892d1ea629e448443c3837a35ec49641bd878606f423f8b0d12390f0e49c83c3121a100c49a8a71089f0c0c4824403878624344828303006e32dc49483c3121a00d417286490712113c48443c3920a0f0c4848309196e20f4494854b0aba45f448c43c38786100c5318c050f6224d4494830b089f183c48a440388fe24742af855d124a24640f783c112523f3465b830b12290f0e188847f123a0bbc7de866f01d2004c073847f123a10c401b803916a224c423d83f907862de4204892887870c4435086a51e0624a20dec403127212c42a980370072113c1e18935037a2424307c31b15ba142636381c90a11154e1e181bd1212100c49c86a10d4e1a9449a892903920c6c56e85099f5612263978d28878706f44848403127224541e1893d091224341808cb71252142435388b51269142648a84031272122448683010f0d12261e1893d080624e424489250fee))) (q (ReplayFast.packedGroup 6 0x1e1426b86170b26403c30e41938e8a1a52002c249142a023c82d8a0500d628e447d8005000e0ff4323819307c503be0358a39011e281450a802d024a416c5c980f10492292c44380ef0e1a012c21183fd0c8e145c0c9cc1b057e48b421b89b08097292c47d917f00962dd2092c3ff0b36306a078c59f0a2a04942c140ef942a00b445489f3011e416c5258a0500d628e447d89970d1a231406b8849103e21043a9838b0f4e09b446e851701e203bc1dc413b83ba08b204fd16f0011023e09d808f0ae2374c367809e8277023c09d8eed145d04ee2b8808f1c02185c5f4408f82762f240c9856f142a04ec4cb86bf1ea645ac58989b113924434047419382761afc0a4880b1ec2496209dc13b005a01ac51c8a4b14821a8c3218daf029227cc2b88fa50086272488682a11ae628545ec8ae716f505261908f8a827715c409d8ef30daa064a09dd17520b23e9436a910d08a24182053c0a713e50426577809f0aca002413c406b8d9201ac2b58df100d6368c2b581f90276202c4f986c915ca0bdc32a88fb140a0c6418f89c9221a26c415083e502120524278859f0b363ccc6e7875f10aa06dc0cd87a687cb113400441498d9201ac5728319063e26c45028997017615ac0fc89f3021213c428c8d7f1b9d033636480cd029104ee03586c902760c64572413b80d61b242b581f9013d01ae035813b0ae62ac209dc06b027633b492c406b87ca04ec4e4806b142a1b244cb80dd091e3c9c448448fa21a123c83043e583b201aa09dc31900d62bf44f98997142a241c7b98a05145e12d44d88bc5245a029e3e9917b03f901ae50a86c900d6265c09d83171e4e07e44808a2f203e152c0048a05014e176c5bb413b80d63dd44cb8a15145e403c2aa813b0ae200245bb413b97d201ae4e48a150d92265c06e813b1e4e28bc0fc857100d504ee4e48a15132e03744f989b30f7248ec4d840a78b2238cc9164001814e000425a8084800335543e981fd00020f92053c497098612ec1f28d550276029a261c3e51ba61f5c27684978976125c80644bb8f9e355224bd01b15b6407408f8d5487cb0f946aa448f83921afc5718d031de902d605a80bd12110f961f287d710161f4c0fe84970cb2123a24bc7d303fa123c8ba800887cb355424b83e5195e123e0ab80848877206c90343e5891e0f943f185d687cb0f9437a84bb14561c2451287bf0f7a19d43398d55174e2e6421d926689771bd42eb8aa10e1217a4505848f03fa2e9c8478b20891f1f4c6aa43e59aaa1af48c142d799820b3212ac4151815069e61d842f0c16130a080c101034e247c5fa8240834f247c0d387f7020209020d3c101123e17142a581a7048324f453591e6834f13ac73688bc8203247c2e2854b14b1036e2e788bc817310b4270845a816706c408040618e8e303c81f870b0f0617941f2403b8d9e2b0a016c0b913ee00b40308a1700760c6458188251f5d00ee06d898900c2285c01686bf01c602e44fb89bb1e5a281c2b58b03085e151401d854102da07fc30884cd1f6d0186016916301b500b606d86d5005a286c3d480db00c21d3450b80b913ee26242ad81a713ca02cc2d486ff14321a8c32188df1042268c18f87cd160607f466d8b750f4e0abc158886d009623720d3c0db03070c8457c40db817202cc91680db1436430c05c80b3245a036c50d8183079e268a0c1c9e50306287c37f8a1914f6288a0c1c0b9016648b42b980db143619644d180b9016648b43fe86bf144645ac5c589bb12e2279206dc0b9016648b451189f70dfe286456d8a1f0da21ff460b8989134602ec06d8a070ad62e2c3e389e506320b5a06dc0b9016648b451186ff14322b6c50f87fd0da2305c4d1867d0a5e41640d386f5192d02e64c48ef3017245d44d140b98482281c06d81831f4a0c8405c424181b6185c059859101ca15946508a23015e095450d8241143e1ffc4f28be905af361c4dd4255a2d632044dd83211b0e279206dc6ff1432285c2b78ef30ffa1fcc4008a1f144627943848adb14363d4c12a40b3816627dc06d8ef2817302e44f240db81b6268c16b80e30ffe25ec51142d7816627dc4bc8a230fe603943fa8a17140e27944c480b313ee3b1c4dd83190305090637f8adb1431060e3d48c69165d036e059917513ed02ce4c4848f1346233451180b3142e1fcc5c840b3891e268c4668a230f9a0c7c0598c81186a27942b58213140e02e676389ba8167123c4d1831f017202cc30b852f1aa902ce50d87a9119a288c03086ff1432123c4d18183063e02cc05ccb03140d02ce351864311be13bc65c8beb1842356c25d83fd015e02cc05c80db05ae09040d78aba919b123c4d186ff1432233450d865912e9233624789a3160215ac2818cdb03060c7c37f88cd1431123e36a8a531446123c1908f46891f27945298a230daa1bfc50c88df1856281c2478821142d294e6158a0716060c844bdc7df069e27924bcc6ff143225d663f8a1e8dff1bfc08489e50fea20044ba89f7245a25e41908c6d13462c0c4c48c2b140d25e64bc86ff021227943fa880112ea48b45118c2512d525e60fe86ff021227943fa880112ea48b45118c7b134525d637f810913ca20043fa87ff09d920965dd8a0684ab29e44d141098212288c4c4882513460c144ba89bb0542361c7788ca504a925d641289a30212288c18c8fa51ee6) (q (ReplayFast.packedGroup 6 0x1f72159c1c71bed09e6136802b0fae279c4f082790566278c1c28aa5057e00ac4f086cf070a08f455287d109610e1601589e10fae15c45f442bf8fa6217200ec5ab00390ace01589e10fae09b42b88be904da00ac4f089eb13ce1f5c2c582f7136a0a842f488d31306155406e8aad072a192460f91bb09f61a0a13cc7d70056278413684ed06ed09b613681250ade1f5c5a0902306ed09b6136834f024a15bc3eb8b41161218c455a8f5684db049479a8e3282eb05d41c683b48493361c0578526824b049401589e1005609247ba89b6849300ac15a87d7117d066e36582b500561ff45588f6315de24343434125805627841a787d71e9e26140968109956a26da06cc817111d024e04982e0819b428413b8334806b004c302913a8057140c01a8573005607e45848b01019a00b43e983e503fa055c4ce89a112fa2fec4cc40cd8fae00d42b9802b03f22ac42818b011612141c2ce90a9189a1f447d3409f9a62260a015c0351dda00d42b98b01005607f404f80cd134e26b4673899c819b00ac48a409fa0b200d2015c0350ae61f5c3e9809f1dda2c04066880100563a2406c402b80562f4206cc02d0a0621fc63789d8819b00d4776857316021f4c016859d019a293c4d640cd8b3a439a04fc0351d9a1f5c01a84370fa600b42ce9059013e1b543b6409f97a22ef41bb406d9326311c4f7404990860aca01ac0cd006a47540668779006a1f5c036809f01b200b409283130212178c2d38b1900910496036809f01b200b42f185a70fbe0d3c92840d980da169c3e98b2103f9027e01a850301b2027c01640d980da13c401a87d70b4e1f7c19b80d9133a0c4c16a80af0a2a04262a58c4a81b301b42d3850309e24042066c06d0a06033400080d9021200240cd812508ca3db43e88ed883371f5c5e887710a0600243eb85a708ca255c1c241258a060334084800919b6036403685a7215207e4365854b1709042603685a7006a03643eb831903ca2bdc4058ba9116207f435f8b6f0921036601a80d90d7e045206cc035062603643658f0281b30334000806d0b4e1f5c3b8854d1c1e411a066cc550069017e05d817c809318740c0817c807f00a467f4035806a017c092805f0a0600fc3e98035056a03343eb804880bf01b401f87d3005a13c401a80cd0b4e15ac02f8dab177a3d5c5c589eb136a3b2c4f4405f806a0ad4066806d0fae03647808ced16ad00fe48a8035819a140c036803f00121f4c0fe8bc900023ffc01a8ced0cb2254a01ac5a700be13bc01a897f23d6263202fca11164a282a01ac5a71dc200d44e2403f819a1b54036802d007e33b41908ae50a06017c4a7403f805a1b5403685a70fae496c60b880b00da00b406686d50cb22b8c18f854b0ad613c42d38503007e1c8432189d8819b01b4281810919da066c12480cd04da00b2066c0cd096a254a136c5a70bc63cf46238337239625f2124cced00da140c4c189b5133a156c32c800923d2336c0008c1f13c5066e03685030b4e0494066802d09e23bec808412580da169c000812482131f5c03685a70212202c6d18b910002254c092cbbd1da5042636a806d0a06169c0fc83210a9615ac00081090012336c5c241098a06064c86281090249064e56e8c8908223eaa092ce0b1341042632a85a702120e144dc41098caa169c08480bb070a261a084c5a702122fac4c341098b4e3cba036c503024a1b240c989a513162a3403689bd05420bec6c389e703f23cfc2a591471b0101b6092806d0fae3934084880a83270494364806d0fae49ac0e4831f15ba202c69f8faa82132bf4084412580da1f5c10c8125005a01b45158c6f1449049603687d701b2140c5048001013e343a036c6cf00da2b9418c86cf00da2b94092831f134904960368fa913ce26f415a8a8d1b0d01b60928503001225cc367898b1ffe01b4561919280db140c4b9802d1412279c8a687df1152269419b80dd137a01b48f14125941240040cd89e70326196409289a48337064c01686cf15862a3479d41938fa619640fe815713490496281914c8213262c2818009005a16740fc8ba118561f7c4d2833712d503be15191d10f4e13c42bf907f13fd029e2b48de50a89023e234846304362422035c0050ae62382002c00500d63ba44cb80ef145e0014047806b0cb226c450280a7005a48b46d440ef800a023c03586cf140a1ffc4cb8dc9142a3ba480f8ee11a222722035c0051dda023c502806b215e28540048a2f184648b4077406b8212023c004922d140a00b4278806a821315ac00286cf13622d0c5b0810880d7023c81b4005800a049403580d999c60362035c0050ad62c044d8819313920a840478a0500d628e452080090c862a9c016419398aa0012092c0050ad62c24002856b160226c482c89f3011e28141f2802d09e201ac51c89c9221a0a8417c8c9d11fa2902002c125011e001450a809f0fa641c44e4857316024022092c08f000a416c50290af203e027c7ca40ef811e281430e85db132d001650a808f149628140358a39005a2e4c0029059064228bc857846d1482424c0478a0517763eba025d2651259001650a808f140a00142a88996800b28541248005083e2904047916f136500160358a39011e281450a802d024a416c5c980f1049210644f98a4b11f603bc35b870d0512012c52086bd000a108c44288950326) (ReplayFast.packedGroup 6 0x286c3d78779005a28842aa8dd4830f15440168a2104e629c20a9c153030d155618d81928aa3288c2a88a23243206bc50c87c9143a00b451086ef06da43cc0e2864c8aa30db44a3454d98762b3463e86071d3113263d882738986153413984c913ee12d44f280750aa2170c29082f7037633ec169455184e613242b689f68a9b153450f84c3099227dc25a89e50e121be450c896f143915362618273099227dc25a89e505ee00b45108989060626ec2b684d780ea170c1c588031d2618dc26b83bf0cde148658f89548a270b4429344d780ea0a741eb8b0f05fa12fa264c02d1442132428389ba8993130c0168a2109920bac26b8a1915fa286c3078a63143d135e2648273098600b45108513143e200c14e838b09ae1a84352879d0cb6286a289c02d18ae2882264c02d144208ac4f2427384e6144c4dd42738986132450c82730fae48b40e48c252139132626182f7005a288426486a10d4a286c28989bb1f8e07e47e14513805a2884283c303131113260168a21142e09cc62f89f684e7130c0168a1705ee28844c4855f06160c0c4f289bb03de28642648a1f04e6286c35284d684e701cc13944d7805a3612264c02d1442130c4c48303137607bc50b855f0ef237543d644c3805a28844d184bd86122622160c66705821f7225dc02d1442281c25a84b79a6a262225ac02d04562882227c4cd03ca1dbc92f82f4885b00b4510855f13110df61be802d14420c1c5358f5f1432286c03f83d993ee3a1c4c4437d864600b451083af234e04ae19c82a3060e0b1c195820b076a3ccc1d9812b04c2054404a886a86871a9450c42eb805a288416bc55d13110a7e0168a2104ef1ebc115c30b1311081e09087111fbe00ac7e581210f6208aa0a7c02b000901fe13b814f0d662e0403f87250e4637c42b8854b0dea081a13bc6b3170201fc38d841323921bb41754207a412031425e8db2829f01fc3598b810dd6357203fd209082632243598df10ae219dc0d78f5517021bd425d8f071b6602bc711814f00fe031483a8ccf040e0d6412383370fba293416b89b0848f09dc19a42078d6637c42b8841319123d545c084bb1e0e36cc904807f018a333c0a787d31fda08f42a586f506fe081c8438d5d20c21f6c90a8d52840f1acc11e8df10ae201fc7f684bb08263d545c08f071b6648240628ccf19120dfc402805d0cee1bd403c842d1fd2064453682070406418414f8baf0fb901fe0a786b3082632245c08f5509763c1c6d98e232412472403f82eb096a330c26390870669053e3598b8108263d5425d8f071b664824123814f0d660d0c2098c8917023d5425d8f071b66388c8018ccf0b1e1f52175c6b3082619dc21482eb03ea1a620a7c6b31702104c7aa84bb1e0e36cc904814f048f01643a080c50f9612dc8e4414f8d6637c42098c8917023d5425d8f071b66388c2b88fed047a19dc37a9003199e3a3c1be8359029d07ce3d8920c829f1f54402858f048e053c49d8d3d1f220e9c22781f307b112f62c887db091d12ee3598b810e7a12d4209872d11d248247aa8277117612ec25e84c3085203146d985c10fa9130e35984130cee2e048fa8fdb0f162d2225ec7d3096e47240628117015a05ac19a44bb96ce3e1225bc11d090512d60a3804f1b6509de13b823085d73fb420986b3170248948e484bd2349091e78c89dc8413247c3d841f985d6258a0ecc31b1e05060e3b1879882e31494293840f018a017208fc4c90a4219e206bc29d17a601d205bc29d07ae2bec7b2816116cd022e4bf818303f226f410490a31372155404589c501c6196467689c9133226d40158181136e18742cb802d1bb21f440ec811e811725fc0fc89bd041226e42aa81830d7e1de40b889c9096a3e2c2b887cb137602dc0458079126e091c0ff869a816f05c44e484b5030625fc0fc89bd041226e48ba89990f9626ec65985711fce26fc3bc85550cfa232c4e180b71152035c7598d1907d2242a25ac1f9137a25fc0c1817113920dc44da8209214626dc62387cb1c0d05c63bc802b136e1f5c0fc8f8b02e23bca104c183096a271407189c9005626dc2b28fe701c6272401589b703063c0410444b583f2060c35f877907ee26dc01589c9096a0dc44da44b5896a47a44cc44b583f2060c35f877907ee26dc01589c9040226fc0fc89bd12fe232c41041f983061afc035802b136e2c4c2b78f53133226d457489c503f229ec4df41f9830601ac01589b70ade3f9a0c1c183096a26f4035856f16821f5c31881f90ea209b44cc44b58306052425a8183096e45d42b8899909760afc4e444bb9332164471989b91382038c3e589bb1966166428944b78306039426144b5896e12ec25a84c38306159426189c8896b25fc25d84b4898745d415f8998896f12dc25dc149030512de4bf818301ca12d64dc85550c2e428c61489b4830726dc00489bb005601ac7038183136a26f46e0897e830726dc01581831391125e607875708d20182248c9c114c624d430789c4891f293490b89c888db10c47e044659cee280a228c567085e1ae460a915301ce1512115c9c7132a2774501822b135d11361808389086f1ec430c83b488470a8475643e5838e0f8e2b684b6871b118c2cd858087170c3c27484e3161e233a15fc26d0fae09e41a7802b17d20afc1c2c10913090afe13c834f02ae07f481187d10052)))) (q (q (ReplayFast.packedGroup 6 0x21c0c389a284ef065c0db413d86b60c6c16a4087853e00b4510813d010e1f344e88277137626244958303181109de13b86a10229021e0168a21003e04f448f8086853f00b4510801f027a448213ec8ab10a104f609e802d1442007c50b842d0a0e1ec213bca1b005a09dc5104273861e2bfc1ea80e9246d04f6139802d144204f450d827784fa1a9c50f413d827a07944dd413d937609dc13982551fb2287c3508b0f04fa10d409e427d805a0bac510427384e6262213bc9890ef212f4139c01f142e00b428e8a2084ab0c3c1764187803e0b2a043c4c91445020e27585672275007e0c3802d1442007c12a89e4803f021c50d801f010505c639f81708107287c01680831441031e36682b2803f27dc2b6801f14321b1452c8e5b07ca1cc46fb401f803e27dc0638a2304e600b45108087196e286a043c9f7003e061c4f2807f04ee021c06386b9144623649238a79022a268a043c27713ee09f40c389e50d8207943e689d106fa021c4d1427d805a288403f8dd5098509de4fb89bb030e27940168a210602007c61d84b7140d08ae778865f14f1085e39f8954803f061c4f2802d144208ac10b802d1442007c50385571311085e01687b11441020e3538216803f2c2c13b8a23003e287c139802d14421ebc53885e50979007e13b8a2304e600b4510818713ca2c2c00f827d0d42020c922829f06a60d444c48c3905ae0a4c37a813885af27dc0168a210c2e237c3ed85911052390c2a6849514323da450d429f8fba0ecc37a828502731e5c3168798810709f4350818713ca00b45108b0b0106007c5a2853f0a7a04e44c48a191be230e44fb427d84ee0d0c51142779616020c13b89bb04fa3ef44d1427d830e09f44f24277830e279413b89a304fb0df44a24277805a28840c389e5060209dc00f87cd13a232c43d781cf053e22d450c4277830e27940168a211616020c13b89d106fa268c7de89bb060232c40e7855084ef0c8c4a2408382de020c03d827d04ee185425e821684ef020c13e807b02de007c0c389e50c2a085c14f8a1904ee27441d2837d03de268a14fc02d14421a947db8a1a84ef00b4510818713ca020c0b7807b0c2a085c1d086a109d6401c3148e4313ee095661c898881072c2c0414217830e0a7c4f24139805a28843528aeb1435020e0c384bb13c9007e2668679030e27940168a21003e020c4e891a70272288c13987af067e3e441d986f5050a1dec5328a1e827300b4510818713ca020c4e8837d134604e43e4821713760c0465881cf116a111c42f84bd2029085e7e388b50ba904e60168a21030e279404189d106fa268c50c813913763f1c50d86a504ed04e60168a211432061c4f282dd060230247678dd50d4a286c23f892a810709544dd839b010604e43e48a228273061c4f2802d14420c043d882d714361d8c2278dd48107007c12a89bb0e8a061c4f2802d14420e6c18084cd143a04e43e68a230f62113c50c92471baa2f9c32286e516ce0cdc10b8082889f00b483b43d9869e3ae4150866c873700b451081871d9e279209cc02d1442061c4f28301143617543bb827504f63b3c0c389e5005a28843528a190f9a299451186f50e7a1f6c53c859113461ca409c918084ab00b451084cd0f9a288c13987af0d421ec42a5839b04aa0f6450d91ff0eee1a942608a19168a3744275853f01ce102422943d983ca02245b3439b85ae113c50d42d784e600b4510818713ca29c450f8767161612ea12ac02d144217542238dd51992217a00fc745030e279430b802d1442237c12a87f7144609cc3d782d714321a9447c8a1b16ce1d8c00f8607143a12c43ee8a07152a122c785893885af00b451087f7144609cc3d88629030e279425d8e4305ae27da12ac02d144218a4315818713ca095450384b50f5e3c2c6ea8a5913ed09560168a21030e2794585827f097a09da0c3c02d1442061c4d1839b0bae095432d86190ff618ac3148a2304e61ebc6ea8a5907b119e61408bb68c33175c50f802d1442061c4d18679140e186453587b11e1628642a5917d13ed19e633c85d7005a288412a839b161609fc13a84bd1a1119e62eb802d14420e6c12a84cd030e268c0c589890982256c18485518f5e12f650f802d14421a9c55f8a1a84ab095433c8a2284ab12f42eb8a1f005a28840c389a30ff6262418486830fde25b419b836113a20a8c74389f704aa1542341c02d1442061c4d185c507b112f60168a21030e268c25e86791446175c0168a210f5e1ec46ea854b174a1cda33cc5d7143e00b4510827306861a9c6ea8a1b14ee01fc5038f0b13ed175e1cd8c990cf2288c32c859104e6200c0168a210e52175c3d746798f161e344018733117a0dbc2e5818d07b618f432dc28102de1334009465998f232622ebcc99073600b4510818d03161cf45b385d68c9f0a74327464d89d63fc2261ca2304e61eba1a1c27306850e6e1cd8015143d0e6e1cd81870985186601684bd144115460168551144117960f18a1a82671fec1b78af107ae0634099439b805a28843bc8a7114361ebc3d88dd50a9638847f3904c87330e641cd455194d628621a1c02d0f5e2882175ca1b0c1e0d0a0c3c187143e1544139802d14421ec43d7854b05d627dc82b8c990e7a01cc2ebca190d4a286a2cdc29d1d41045e08b82468ab71c4c35b41878aa209cc0168a21030e) (q (ReplayFast.packedGroup 6 0x7c09684f100ce320c0a7c03103fa1a24045414d80ce00ec8ba8b98825b04b4189857701ca00ec8ba8b01160627fc4fd80c10a9627d46ab80e31152142c5008b7501a21a04129412d8aee03940338031063e45d45818cdb24f10396033917500121f24060c03b006207f40608004819b05fc0bc40c1a45a00ac8cc40a7924e16542c24067a3d2019a035c6e512c21b8a033c06b13c600fc03380e3142200c40fe88db063e3d4c2a5917513ea084c4c3808b1236060405385ed0bde030426a85a50c45030617f8181050e23945f940a785fe06041ca86211c4a0a1c5f984d311c901ae297917500763ffc0358cdb007e17a401880a7130a307c04583130425029e8ba852f00763ffc01881fd00d6007c66d803f0bd219f42c9831f042622a40458b2701be1a241f38b1a80d71f2c033c03b0181010601587cb000900fe01f8b03063e00c401d803f008200140728340808300ec01881fd063e000c4d2403f807600fc0718005005627e47c5803b141200c418c8bf8807f010418c803f0076019c10c880b19d5019e01f8031007601043d4806b003e3e94033406b807e00c401d8041063228ac5138a090daa3e948e983411ffe22a40688ab3039e2dd43bf8a24808300ec504803117f100fe01d8a09006245bc5fc403b80d600ac01d803f133e0f3c2b9806b00561f5c5a087511e9d00fe0358031122900ee776856f22fa00fc8ba856f006200ec7d28c810116344c5b482f7008210bc053404180d600c40fe8157134100fe8ba856f00d600c40fe804100763e94640808b1a262da417b803e808315bc035803103fa38f40458d1316d2048401fc157150625f201dc06b0fae09b45e84031808204b401f80310076417401d839b03f500ee2b8814d000a1f443e5801f007e00c478e89e309ee03344f589ed025a022c85e803a829b00ec01f80cd029209e2020c03b019a01ac136802b10021ac40fd403b807601ac015803f008227842b7899d0fae0334110875106ed010682c803b8082038c002802b029a00ec6e9899e829b00fc4ce804101c60014015803f13c20c7c2c54041807e01044ce87cd000a00ac8ba89e080831f343e8804119a207240a6404383520932020c005005603345e884ed133d00fe1cd87cd007e033402186551e9e1f440218005007e27fc3e9801f025a022c319922d00822d0201fc03f0062038c002814f0fa2010c32a8029025a1f748ba834f0c7e26920a7c403007f010c32a83af019a053c03587cd007d053e02186550fa212a40a7801f0f9a00148ba83af086d053e02186550fa21f34820404386fa04b404583890086053c0cd82bf05422ef417c834f1d722b3c60c8f3307b2164455181d3079606dc124827d1bf90afe3e88029025a0ebc0188d630936254c4d2419b808645d40a7c7d1005604b40458031019a1f4c46b89ff13fa336c1e586f9133e28043e98031025a14dc7ff9080808704b4045802b019a00c43e88043029e066c3e989f711ae27fc4fe89f520661f6c3ee8d7319ea1b8c2d18351055a0c020cdca79033645d44d3419b8fb61644719414f805603343e887a912623ac4812849b1bba049667f80b2808700ac096808b019a00c43e887db0fba04d41a880430fa63ac44fb88d713fe27d481986e30b4211a46b980330ebd010e3ed8a79008615c43508ae28087164471989a68063053c06687d1006203940218125029b12a400f87d1000a00a4066844e824b03340a7803100861f44072800500521594676814d033602ce3e9801e8087039400285651682416401fc26d008500c60a780cd073607ec018806b0ad204943eb899f029a3d3a018c39b029e27ec06689fd0fa227fc46b87d3003e04b404589f9007e280401886a30ad62c044cf82a1193a13f427f8053155602cc8ae403f829e1f44071803f0009053e81182bf03f608040a742bfa04603342b5820123d2001401582bf133d0b2e18085808337033481a8a7904f1061e83a82ca819b061c8ba8187180e2f240c3807f025a066c3e8818715d21f4c3e6800500521f7419b84b10b22007c2b781210d7e022c29380af1c460e4c27b85f3019a01e403b906f074e10640e7853b05c6037470240cd8d7e125403d80cc892b1afc869801283371f4c3e680050fa2007c0cd8029086d066e03f818787360df40fd89e10fa227fc24a899f152612b424a899f0fae07ec4f087d313f6066c0c344ad892a267c0fd89e10fa227fc85d8a00892b1f5c0fd87d3003e04b40458f5301820106035802b0a9615a402089f488d727842c989e688a713c464e42e397ba0b8c80989e285fb12b417e43938726278a227ccff043110de67f87dd134a0d3c4f344038ade2d02096cfa50f9a001401581fb080604b44fc87d3245a278418c92411896152c60e4403886e0014015844f08063d3a227c005005607ec18c880b15ed10de002802b1eea1f4c9208e3d0a96001401581fb13c21f4c916924e885b147c24b43a58b26178c18c8b090daa2b942a5861d2486176c2a9898c873700ac1bec7cd00090d0e0fe89dc860311a4231890885db32d40b8425d85320972121c74b17c9021e121802d8d6e3df2003c1d7033a001c246401f805a288400f8a17010e2794630898885d738943464093812e024a16bc33f086e2c82165c5631be90ace06c846a853f0a9c40b4187a45a2ef2043c02d1442) (ReplayFast.packedGroup 6 0x1f0a070cd7d157a0ab418080e08baf0ad4184846b0006265a2e9c17f032609242c98cb88b9b2af40ab45c193c6084c2ab89828b5b159c58582e99a5a004a070c7a501c1022e2d6808a816f1aec05b41f985d207e22bbc5770c2916fe2bb87d48b7b15dc30845bb8aee17622dcc5770ba512162bb8484890715dc24144798aee183200fc479003d16de2de801e8b6b170400f41198232007a2cac5bf003d11d623a801e8b1f182c00f458d8c06007a2c5c601003d161e2ff801e8aeb16ec00f45738b72007a2b8c5b7003d15be2da801e88fb11f400f456b8c12007a238c471003d15a63e5801e8acb1de40a640b7863602da26bc597164103c627880f081af1b4c06b43bd8636135a0d3c1a71b150eae1de83aa8aa30164426453f9b2e053a12dc25b230d14f6655817e825315b409445398d8e21ea1c6c4f1071902d601180b489131b142444131804604c229bcedd02ad147e18d90e0804f009c46e450b9616418a05cc6b90171141e360874e83b701dc0ed417b8ac605ea161c30f20a105163b482c2809f013c0a244f98ace4232223c27f088d00463fd801089db1da454c44d586363d62269c6b516dd1326228869c898744440cb44c1927a053a25ec5cd1d4d12ee4a0815686630cc40db44b790e606da25acfeb036112b645e9274895325dc0bf449b9ffa065a24ad1c302f112468918156891f46ac0cb446ba2520d0a232d12b02f1118e7d081fc88a724cc0a7444f94b605fa21bca5d02f10de61bc821287db2d9c46a400d801a0fb2201c58f003d0fde53189ac87db2674185897c87cf41ac0d881fd1536053a1e7ca4b1f6a065a1d2c3a5235d0f0e3d787b10d4a3b7489543a5926a1ec42488303131d00060008e028737000424741f3800207ca1c9c00108c90df6000901686e300041e14341800223ca0b4c00102d10c860008d5e829700040a5431f800242da18ec001152d0c660008ee2862f000483b43138002466a183c00121d90bfe000916885f3000486342e38002432a15fc00115510a1e000858c84fb0004487427980024132136c00120c909ae0008a5684a70004489424d80022e5a124c0011459088600088f6842700044f8420780022032100c0010ae907f60008a44836f00044e341b1800229220d4c0011009066e0008808832f000452641938002284a0bfc001140505e600089ae82b700044ca4157800228fa0a7c001146d05360008a548293275c65b89d481c700045168a4d01c6178c096c7cf003d038e0008a030b4e311c4ca40e18b02161c0ad8c36818326c42cb89a481371ec46028307134d024e0008916811705fc30e40858e2633fa036c4f71be6160a034c0011f95019e602898e80ab00047d189c7240627c2024c00123c901060008d37149900fe499803b8d4a444a018c0a108d2118c024402b800223dc4ee8a4502220434180400989462b12002cd610fdd000601f80010012022c01881fd00761b24793832124c62df466a80050a9600ac4fa8985013622a41f6801f133e064c5cc400980761b2401881fd062e2b54002802b1e060302000c03f0002002401d86d519da2b5402040098d7a045401d83171f3e00140158031018207f2000c03f00ce00ec045800900d2001401589fb20b200fc01588d713ea00c40fe838f055200ec00089f90006395470d8f81133e1d7c346831d00aa22047ff89850136280429c8c1f18e61c241f587a1115610040cb866a80d30dc401d40098116019c034804100121f2464140098012336c0a7406980ce002466d803103fa038c002802b12321a22033c03b0ad62e2c01d8ce30ad63c74020c00500563d3a01fc149007700ec03689e31306010404580dd00ce267401883ed03f900ee036803b0082019c01880e080770214034804101160be401881fd06722e6c0d8838100ce2da4163809317ba2bd401f806d007617a4096891d029a140c44d84f90c8e359a034c0690082022c036803b141624944c640698082019c018806900da038601d87f080d30104045803f010a0be401881fd06720e04036806716d200ec2f48c09164e038406f8bdd000609ac1958005033a05343e5801f09ee01a42a5849914b1053617c833904d6302406f80e10702055c7ff84ef00d10216020806700da254c01f4069913e01a2036c08500da00ec36a83f6810b01040188d130076019c0a68085040e08048c4414d8082019c018808b0242344c5b488fc810b00c401d8067008207f46898b690012007c85884531885010662a80851f4a00fc01881fd029a007c0208156829b00c40fe80851f4a00fc01d814d0b26378c235414d9f4a021401f803103fa05340abcde313c105367d2803b1ffe15dc66d803103fa0214151806d00ce00fc6aa918f20be2f0c4618d191ae6178444440858076019c04289a11f4a267c4ce803f150e03440a68009003e164c928414d86323eba096c38314d1039642180a680db038c002802b006207f4033806d0183000c4cf406d9f4a00c40718005154a019c01f803103fa000c4a9406780da1b24033831f22ea2e4456e81c900121fb4060406d81ca019c641806d025a022c01881fd055245d4004927b0f4d04b6033806d131e27ac01f803b062645d4581800913fa407400f8593188d01b60a6801f025a055c189802b000a038c00f803f0b2600ec5818d55074a01b20abc0e5029a))) (q (ReplayFast.packedGroup 6 0xd0c3398c7708120d7407b402f8dea053c1e3920102f21ad40bf82490242169c1d98b8704ee004c0db84d303ca03a401743b3849208840c9837d1b8909de12485a7029e1bd490081790e0e08843ef8357115e21540ad82fb16c609dc16f4121853a053c35a8197097e3ec43fc867308361da42b483fb0872441c2e9403d822e03940a786f5240205e435a8007042600f409088d5036e1a5c0e7890282430a14109814f240205e433e817f0ed21e441f581b705f204841ec83b3032e0cdc19c87ef0ba20d0a1f5c213049207942be8343060e0bd4942815a807b084c37a80e5029e045c90081790d6a047c12483eb16ce124c3cf819b1c5232b433981af0946079453683f3007a0bd40ad837f198a37341a144a3829e1bd4109920102f2048416283390afd124e0a792010d6a19cc21c85db14da06dc17c82df039e3f6a1f5c213240205e435a88d50f3206dc17c867308721a640e78eb8878f1ad43b581e305261a643cc84390ce5045e08f8007038e02cc072814f023e001c0ab817f049207f41f58117078d0fae124811707d50fbe19b8339232205e21f5c1970b4e0c7a1e3c1970bc2169c307826c848b05fc08b815683a3201c1a08893078d071e0fe839302ad061e8218192822f39dc2b4400781ca053c0e38245032e17840038343032e183c0018178800f03940a7807f000d03de35784150a7232b408b4007848a065c2f081c701ca053c08f824903fa055c000818701ee064c63686f9044205e46908abd125222bc41c888b11562194356864b17aa33d487781d1000d03de0cb852f02ae192c191850304421bd430786c702f2103465680910f4e192c38287071a4224a43e0883b0a020fbc1f580f6830f055c0cb8249157a364c27b84ff0326055c32586f9029e088437a860f0d8e05e46908929115e203c4328195081a061c3568aca881b1034339424581ca124c1228156892715a424980e5023e07f40a78abd09ee390c0c9449381ca12640a744158d6a35120e3c1c702b5091603f814e838f09140cb80e5029e092431581790f9a128c54883430596081c0a781c704260e0c0c083b5067a124c20a462b848a065c1098305049206043e68bf1068510563bc8221082a092c31544158426053c0e38bf2876f0c1416342458bc203940a786f51919071e4a68054838705e40c8cbbd0425048e3e68196823f070c10987a501ca053c12486f5023e1784363812302fe01a477d85a702f20724609867a824703940a7811f0bc21bd456b80e5029e047c2f086c70386084c0ad81fd0dea05e417183050f86071c091805d082a19ca091c7050e0e1be4124815b03020884091878710e2099208fc0e5029e1bd40cb81910f9a0d0c1b882a302f20724251909d023e3eec0054191832e06440bc82a30afd06460bf80e5032e070c109824902b606043d1814f03fa07243e6834306e20e0c84e833700160edc2438245032118b637e86fb0d1918ae02688ad0e31070e0e181b701ca053c1b88623854231b40bc450983260df477042cb8a96296403441c38c46065c2f080e5029e0b2c0bc850903850b2e0fe81970e0e1e94124822105460a9415383430166165c2f182cb0996065a0e1c0e5029e0c3c16981c31ece188c0cb85e103fa0884316834305620abc3158123018624a41f0880e8c5b2c5c315cc771291188e072814f0f9a0d0c151861302f118663d28b2a8c2b02ec0ad46119786056a072c655062603942bf460d8b1e15ac009460b849215a42e7cdab02b512fe3fc8b2c81cb07f438087030caa0c4c07284bf0c8a161655385688afb0e0c6e6815a897f07f432281918f4a0924110824d0ad2164c30140e58caa179418981fd0dea05fc07287f90f9a0d0c0c8857d0fde32d414d84bf06e20a8c0bc830f000912fe32a85e5062606440bf856903fa191425f87a68afb1f341a1856906da05e40bf8479097f13dc2be4479854635a20c8c655062617940bf80e50f9a0d0c2b481fd0c8a1bd423c819106da0dbc0bc82a30f4e13dc2c241918ff207f43f78cb50536064403b86d31cfd06463fc87ef196a0a6c2e787cd068615a432284bf00f6182c0c88c0102f20a8c7f187a709ee064a305ce9f1fe512fe3fc87ef196a0a6c2e787cd0ad2191425f819309ee01245878ff2897f158c2a18541002630f415b84391dd511e632a83130bca05fc07285690ff21bd423c87ef196a0a6c25f8db70b7911e632a831302fe03942b48479097a0dba072c655062603942b44599881e002a2c2c4bd0325039632a831301ca15fe3e683428afb25a40c940e584260e0c124822103fa1c0438180e50bc61d6c3ae86db0db216142cc86b7103e043c2c487a50665039610983830492178c0fe87030e021bdc32282210afa1ba4072821d043e16640538787065221c40ad81811cd515f610983830492178c0fe87030c8a0884370857f1c4e182c2be833305620abc180460b8492178c10983830afe0c8c2c1860b0f4d15fe3d2857f066503963748581043e13f407245858eb61d7436c8585021e0434482460b86860abc01546038c0611a42c04609883a38da301c7a71d220abc421460193de25644f645ff8ac6149a2f2c1fd03621bdc0a745e183fa1be40d845db8d6a0bdc43081208bb3034468643e5860216220e0c6c7053207043cb83e5038e09721f2c27b04690f8e1f283e30e62) (q (ReplayFast.packedGroup 6 0x8842ee8b0b0b0e00041f1817f072613c42ce8d31063e3a442c083a1006249cc0cf826f04f640e435081388113001c03c8089032613bc37a8007012a070c07b803700f203ac0cb850303fa19540ab821305ba08840008abd1f3224a44578839111621940c9864b0ef208843568bd521de318c0cf81d7102e099c13c809d1152123208cc6c700063b040bc40eb83fa055c1f187f70ad21f341a187ef07260a8c75a817880f303dc0e180070dea0c4c3fb87ef01d601e4266811880f3138c03c87f7039503ae01b86f5000e0c4c3fb80eb0eee046627586d30f2903ae00383130dea03dc0e187f709d601dc3f781cb0ad215dc2b38fc50c8102261f1817e80873cf40bf40378dea001c04a8089062605941f6803700ee010c46a8c7101ee29b403c8b830d2604641d180eb066904662df858d08060464055816705e905960449125062503ae0b282f4806f022418986f51b621bd404a8089062631c401b83f314d900de12b80370d5e31dc507805d195a03aa01bc6af006d051619087a68113001c27586f501ee001c3fb8095028a1e6c3cf8b670d22422c31e816f0111051637a80070fee03dc0a280950526004c0f2816f02da0d620f2c63d02be05841ac41cb9f8a18f20a2c4e30ed23a6a07bc0070dea03dc0f287f7028a001c0f285730b8a05fc5d187f703fa03dc2c881c302ae072c14785f30106064a147c64b046e08842bf823f89e20e3430141cb83fa055c325800703ca15cc2e2817f174608dc07b85910bba18140e5814f0e0213c4110838083cb070c1898095032e164418f87df09120b8a041c079010503de003823f000e03dc31386290bba16440fe82210dea05fc0f285871616181c27882fb174608dc147879b0f3e2d9c0ab864b0d8a0e9c0a742fb8dea3f4c0e18313032e0c7c939827b1fe107960fe80070386084c07b85dd05f605fc0c984ef0b2208840f28ba3039608dc0a78321074f1c041c041e583fa05fc0e1821303ca065a17dc5910ae60f3207bc2fb01ee0e9c0e58197032605fc2c881c3042607f40f283c6879b065c1e3cb21076702cc1a141e589de08842f98b210fbe0d4c49488470b06160436e87a70142044c2fa815a839705fc0c981c30426001c0fe82210ae62e8c2e587cd046e0d0c2f98383039605e4151838d03c9072e0e586c511710e9e17d817f01ee064c2778591000e07f41108313029e0c842b987010e0617cc1c0c7cd0c060d0a07bc1c3012a001c07b831307021fdc041433388660fe207bc095000e1bd407b833308a21fdc3bb864c8667001c0e1856700ee1fdc275913a81ef025417d817f0b22070c109800703fa1bd40cb8333056e0e9c009825f063e0c1c07b827b04de1b141d986350f2d03de11080f68767097c0bf82210dea1b1407b827b236503de27892730bee17e440c80f6874f02540e1859101d2065c18f830705de1f7c18882e28667164402d80570b760cca1c0c56705790cce059831e85f708fc00342b78ae215d402e423f8b8a08fa13fc18b16cd08fe00383e30625070e11f8006828f200c32740e1852a09fc3cd4095812a03840594127900616340c58af28247138c2c5863c81c302540708122821713ac64240f79f3224a2070c10b0326178401486c701ee05fc2ce8095000e1bd40709201078e2e1c00981c30d8e200c14e818b16fe2f8a070c5e101ee05fc2ce84f1012a0c8c00381fd0dea055c64c8707036e088410987df06a624a442380e08217178401480f702fe07f40db86f50216055c325928715ae05e2085c5f302fe167427881b70dea48040bc82a10b021b743d3409583fa051c0cb87050e0e0dc41a180f702fe06dc110838f03ca051c0cb8313056e0dc41a180f7036e07f408582fb0f4e194432986df0d5e0e3c0bf82210dea0ccc19581270fb219cc49483fb101e025428c42fb821607f4090c3710b99042e0a381970626048400382b7100603dc0bf81b70dea13bc0c982fb08fe0e04362864d2106042a1c0c6f51a65042e2c38343071e200c33a83810a7215c45bf8403079a0f4c054810b05aa05e21c0c80324aa017414d916d0f2e0a0473f42fb800e03dc0bf84ef0326161c09082b70aea13ac8a0424b843e0cca0e0c2fb02b5042e1a1810b1661051e1b880f702fe051c1a181b7071e15a41b880f702fe07f411081c103ca092c70c41c18dea001c09082b71006121c4b6836f03822e8a15bc343036e17840cb80f702fe15a40fe81b106e208841c786fb0dfa07962788dbd0f4e194c36f884306650486090817906860794122c003032d07962b480f702fe13c41a1812102f2359c1a18213024205e419c81b707020dc40fe86df065504861b880f702fe0484189814786421612090c6f515ae0dc407b81fd0dea17840cb92010489047e1c98568822f152c2b081931622056a07bc0070dea15b407b83130bca1fdc2e28bf509d6149c0a382b7025103de00383e30bc211840cb40e58492311c109402f83920b62003c02f0dea03940038117029e1ad433a81af0ce60fec900817902fe03dc03d807702b6397c5b18193036e428466440f782fe06bc0a786b5007a06dc5b1815a807b07941d3402f81ca053c08b803d0dea001c0bf811f03fa00bc07b819306fa053c37a920102f209241108121032e09de2d38dc482431ad43398fb1088a24842b440f786fe1ad466481b7071e) (ReplayFast.packedGroup 6 0x2961c189d280570e0c4ed400b946a276c52189c50d162842004c009001600ac0fb80a5097a0822052c0a70011005e22987b080131f24004801723da32d200bc0090bfe002406985c511c5002606480a5097a01748ab80170b2a040406480a5097a017400480db0f9a1f944b481c50da60a6412e8e7f0f2e34e42b18071046a109c03d80771d3216f42a34009801200ac0fb87ab0ac610bc3608f6a802f032405284bd00ba455c0648101014a390425e805d0ac6085c0df8009005607dc00b87ab117a1b4c14c825d035608941078449087e1e6474585408203032405284bd00ba455c4b2802b08c217142a6814d2029002600488b5040d029605280d3812600ac0fb87b0814b17142b68217014a07dc0158101235d014e250848480571f24029802b05f632d2015c02b00a6029c2b68217014b06ec84e40878a420172015c249042607dc0ad80870056001c02982070012053c190814b175a4272043c33706ce2fcc1a1402b916a0c843bc82490426056c0c0822103ee1f341a18569049a0e0c0158193012613dc7138e25197a18845f98087077100ae1098343070607f4003822112d2158c0008527042e23c41da86e3015e065411b833d08d20c04015828f056213fc06980a4814f0dcc1ba812880a71f240fc81b70426045c05385c502b6014c0c987cd06e21dca029c1b1000e053c2b0852507f6014c2a68156822f06dc05385c50fee15a408b905709d6058a053c213036e092417780a7049207f40db8213071207e41908007044207dc0ad81810f9a15a4126837106860b841ca83b501a20cec19e854300d6152c41b82ea814f09240fe81b704260e240fc8321000e08840fb85dd0f9a15a41b8834317ba056c0c0839517e60ee419d833d1a0e23bc373819d0652029a177c1931d8e056a0fcc8b508c2084c0fb82490f9a081c1a18009066e2fcc0ad41f785de12f417b805503ee0bc40fc81ef070107e66668faf0d8207e21c0c09307020c2c4f48c0513d50e06049806780ce2632178c2ef00b6016409442ef85ee002c16a82d3019243aa0fbc05505ee0bec0fb800b00ba032416a41f785ee015417d8cb50702016417b805505f632d41d0839301a23f0c1d382d30f9204a41d587cd0fde0bbc1788207075207840fb81f109ce3dda1d5c0590f9207f40ab814f117a05340d8874712590e9e3f4840f06ce0d0c02c82f700aa056c1d0814f072603447e181570c860bec65a80f501f212f4094824906fa188426884af08be064c0688fc302ae056c1ac80710f9215a41f081fd000e17c41d586e68743457c0e49191019234ec005439385ee015417d8cb507020324094805d097a064c04988a90ad10e0616a85990a550d660ee847a863b11d403842fb86e6455a0f5c1eb08f50bd602d812885d3264c5ef899085bb07f46338156847f1a14518408f8dae001c11086e3011e1b920a2c23f043640fa07bc6d705d20c840a287cd06860b740ab8ba3046e17140bf85730b22114411080f703250ba616e815717461cd420a414585ba055c5d18735082a1f341b885730b8a05fc27886d702890b765d185c502fe15cc2c887f70c96004427582dd0f9a08dc110834306e208fc2ee85f30326159c15e913a85bb192c2b985c505932a9c0bf4293880e4722147c34303fa001c372821d0dc60884035846700560cf47248340850f2cec124420d8da6083213dcf9b00e1092e6ca85a109fe15ec3af824b102d09be3b081d5179d095e4198e81102d072e2ce81228383072c66081c102f1036606c8ee683e70e641eb41ed89de0a8462685b11b7a35f46108e4f01be24220f2c0030685075e131842c839733040db419f896e0c0c4c68c571325059e2b7853082cb298c51d409580fe104c90486cd006205942308499012636cc057887d14be19dc37a8737035e031404a816703fa055c0d8817903260df432587470dc6117c6bc82c908321e942994167812a059401884610411025603f803102ca1b342098a5f08c2024c04a807907ee26a203cc09300f1025603f803102ca1264366841314be14940bc87cd08d602542b4416580fe05940b38db3015e14c416586cd0826453c1e787db039605b4124819f050d072e3d881f30492067e2cb80b282cf1b340b38df082df175c3ed89b082db1eb421b8079907a01e44c741678b22059403f854b0ada059c3d887ad086e01e429b416783fa06c4626819682cb1b34530411989761ec204ac2a30a9615b429b807903fa360c0c940798612298c4c940318d9a08f2003c007006217942f0819700f211840bf407983fa00c42f0819700f2064c04a81570f9a15a41a185f30362192c27786fd044208fc0a5811881ef17cc11f4095806217942f0819700f20254359906f083215a428181670325025601885e5012a01ec07b80310bc2065c0b2857e82cf09e468c416583fa055c01880790326179404a864b226e07bc0bc4119957a2b842cf82b1055e1074407862c81ef1ad401e4079806203dc03c40eb83da03aa07bc41903fa10bc0ab814b15c103ae6b282ee81130fbc87840798062179404a80070dea159c01bc6cd195a151467880e68063001c03c83e302fe07f404a81c301ee00dc03c86f5000e03ac0cb80890e0e00c40b28119076505960b28567057a0ba20b2c1970b3a0c7c1d0831d1f7a0b8a018c0eb032e055c10982dd03fa))))) (q (q (q (ReplayFast.packedGroup 6 0xd0401385ef1ce504360bf82491ffe064c1be84ef150e39cc3d3809d004d03be015800901de04844f0810d13cd0486077802b0012048461c898b021b36940868c5e824302d44fc410d8d4203de72c800c81df00ac00480ef021a03dc61c898b18be1aa44c640f781de03dc086c9e713de3c3c4f440f7a21e03be2548154816b31844c2409b923e4852015c7c90055019e0ab864305fd00ae004806702fe00ac3fb81fd01ee026c2a580b502ae00042b487cd06863a3404740b5813600ac00480ef08a209e204dc06703fa00ac07b800902fe1fdc3e683430136055c0008569011e17742f990dd0325023e27881fd0c96001c11081450f4e167c15782b1011d026e03387cd068600ac0fe80ef0ad2026c228806704260ce4151800902fe13c41c1802b032617cc23c814f0e5a31c41fd82c90ca6194428b832b071a086c05a409b80ce00ac077812102f1019e3e4806681070a9c01390fd0cd1019e041802b00ce1f342b4800913c213c4077809b13d627b445a89cb239a2672041c02b0fee019c396856901de026c3e6810d030a13c401c854f0482040435084eb0c9a1e7c8ff827500262c2c0414241a202225a0c2c02b116a019a086c02b00ce1f3439687f7001227341c188b5021a267a04dc00907da026c2a582bd04f1026e45a803880cf03bc0158009030a320c2b487cd00ce27844e584f1239e00244f088b313d627b44f487f70096278c8d682f705d9012e3528755235a0bdc0254067830a002403382410202026c2ae8373931e1a944c6424193f627f4352810080cf0614077802b0fee0024120806706220bb62758567057a22dc01a86411f7a1f9c7e94067987209e4033424193f627f435282410f5d026e3d8809b09210616077802b08a2061417643679e16273a176c00904af003466f4185805603bc090c6bb022903be3e480ef001205fc01581fd030a1f34176856909e204843fb872d01ee1fbc19b87cd068638a445a81af173605e20c2c0ef06420024088c17f0f9a043e1b8858481df1f24077410da2060a1453240ef805603bc2b487cd00120d9c08689b713862704278864b0f4e22d45b4410d81de15a43e68009021a27844f689cb13d613c4822410d80560d9c176872d01de15a43e68d130c2e00241b98b690f5e1a8408684f105be1e9c33f86751b1e275a086c8d7139a27f44cf833923a22a8c16f83b5021a043c08881d304ae06121b9c02b116a0d9e0778367137e31644e0436781de320c3e680090ad20de429e8c3909e21a244c040ef81de11fc015433d9a8e269a176c8b503810bae17b8f03038103be02a82ea8057002407782ed00560cf43e482fb02ae07bc0bc857f0546047c0fe433d8f9200ac19e8157001207f408f87cd06e10cf617682fb01dd00ae19e87cd05da03bc00481ef0f9200f4006836714e200aa1b3c491067500ae4f78a01005626b44f78a4313b628f432588a302550cf607782ed05f6002402a833b8f5e0ca63d8844f0aba12d4538898e85f7159c359828e85e329c489942ef9d0e263a176c0ef05da0bbc17d800905e207bc00642ef85f60bb4077832904260bbc107817886530bec17680ef05de003217dc2ed01de0bac3e6800905e305fc0f78343042605e4044815a85df0d9c8c842ed80aa0bac1098193036e1f341a18bfb02b50bae0048cde85c338d450042c78b0e150214fc5670d420534147c42f225909ae1dc8c5d076908d6103817882c705fc0c984ef04f2058a103c20f042503be3e480090f9a081c10981b1029e0c841a1823502f203bc2b4423580121f3410382130642053c498817f036207f40038617056a052c83f8bed04d6199a105c42f0415081e1038235051727ec13ec9a704bb3a1c4c64235820212a424a86a9225d082e8cb8b0b14ed081e10389e9046a27ea103c2070d52445a103c617040e27846e189ed13de18044e58bed20fe2a6c3c087830966087410d828a840f185c12e910f04160ad43a486f717da081c83f826b95361e048f7885884bb280453582418616261211dc2790f5908d661c898c844b27bc1858992841f0c140ad420b93fe1cbc3d642078c8a1caa0fcc58d002500f635a8d5d19920a0401e4163918a056a052c2a5053d00e600687b080130024052817904261f341a18339070600e41248a6902b50296004803903f2058c00480390f9a15a40fc800d0a0602945688c6113020a8c1c18339179a082c88182c70656066408882611cfa20fc41d880f1b2a08ea0fcc00d03ef11943d840a5801a43fc4e989a5014a0ce416387b1076a03f44c5416393ce353c4c140d3801a0822052c0a513cd00e601c87f70b8a15b4069403988c2058c3db80390ac200242e28525015e1f3420381f7001a07e4073927f0f5507e656687aa83ef084c0bc815b1b220d0a08bc11714d606ae26087b082c715b40048e6f0f9a058c1a1821302f20a8c19c8179015e0edc0ad416388c2002400682410f61045e4d6899323ce20f2080c00d0f5d036e6f48454807317142b680390fee034e27581630c82050429340398012171401c8213036e0be40ad817901a6064c0048e4303821f348c6827c81a705e4150877302b500e62e280390f6e02bc0048e43038209ac3e68b6904fa0b1c19c88c122a900e600481c101a6029c03f84130e4600e202bc05705d9034e04a80a7a35e405426086a923cd) (q (ReplayFast.packedGroup 6 0x28e03c80bf0ace028a05fc00b017e055c0fe8179036e0a8408f40bf829a002c0ab80791262053c00485c50ac21edc5bd84bd083225b466380ca80f3002c0bc80bf00a201e208dc14d029e07f400381b104420f9c73490c104c208e41ff8875102901e6005807902f202fe005860b02fd01e6281800b029e1f240fe8007049205e40d88221001201e49188157029a015c1cb839d161e0d0c7f1860d04c60f9c734811b043e125a03cc00b0f920c842978179036206dc048814d188a15a400381fd02ae12e411082dd09fe13f42108bd5110e074c4094051817e0252005c051001201e4309800b209e01e402880090c26014403c800b02aa01a40048afd02ca1eb45318ec5086d05964c589a5144e0c24538415582aa02fc028407980a2002490c807882ab02540284079801601e404d40bf8e4621f203cc1c100a2002c38b803c80a3066403c800b00a2052c10e80be80f3002c8278051833201e4005805108a608740eb40518332002403c849d0f9206bc005821d02aa247c028816482ab1f24004800b033201e41b68f110d5208742ea8155061e01d413d845708162c3c262846c843b1b0408a41d794c628c203cc0790516002c03c806918ad07461848990833f2614184899e80f3002c03c8453131a20f44d34079801629ac0e8807903a2002c3e4819f0d52140c0cc800900ae2c3c1ce8fe30c1a1eb457684650abe14dc4c882e91502046c37b81d683a3002c35491212462066203cc91f00f2298c4d4405780120c542b189230cde015c564419f931644c44d2419980160664034819f242227120cfc00b033201a46dd4199801604cc48f8453017a0704535814b9326157c51541338f62067c3d640bd801212f403a40918d82069a005c0bd001602442308132817b02440a581c10016118413c82fb0675024604880bd001604ce2a582790147066400483150ff6028c31b85c9026634b45874199801230f458540a380120c5426f84e5014505b600487fb06da455c61e8ba3161649c42538636817b002c048854b001202f415e83c1187a004a05ec00b0122152c05e80090b8a130425d816d0a4a103c4b6416d8dea3a747b440a3961e04ca048c7c90146070404887aa8147028c0b680910016152c004836d06362c74004836d20d6320c0a6927105aa1bd466382d31eba44140d790790832199c11f40a38016152c048814d0146061e2e2800924e2061617e807482db002c13c816d0b8a152c004836d0636294447840a383821eba048c00b01220704051816d8382045a048c0090ff6254418c400b801602440a5816d0f61052e90c8008828b299c00440918012002c57e8090826f29bc6708d188123002c3d687b10d420baa005c7c9017e0244918800a812336ec048412180120db43d38a8905a616440d790df24e1024651a89c50122290a086c58714ed02460488a010ad213c43e6923f13b503be350876c801702fc00587b101de3eb44d340ef8f62002c62b80e5872226b206fc4f11a4d002e00485070f92037c2b987cd1b76002a06fc009052249c2048c461012202fe0a687ac8123024405ec5070011024600487fb017a02440a680bf019b07043d940bf801202440a6836d0f6a0bdc52883f4817b2a4490a4091a42a00243fd8950811f0c447924089849205fc2e78178807b01a43d8402ba2ae0172004c7c9005600240348091007a00ac00480890ad205fc12485e3017a055c000808f0afd02f60bf84f10492164c3968c1318e100662d28018812300240158069007202240f791ae811300ac0048069011215a40fe8321001200ac124817f0b2613c4048861102f102460158249001205fc2c984f10bc6053c01e8779056a03c43d38d5b0a2a16040728090816b0924110819306fa061c6108ded013a356c71b903f0dc610740d182b2812f10744178817043a1d64447848c8123186c04b846709b202fc4228898811300ac0048091011202440158009016a30e4066837318bd02d64fd80bd13f9024601e802b001202444f089e70ab203bc048802b13ce002408689e0812302d4048803d021a037c6d2410d8ab246ba05ac091001202d2077c0df0f61024601580090121037e17b9166819b289451380bd80d23012048c9f91872262a01ec7c9007902264f089e713d23e344f5403d801203bc109817f012200f40f7817902b602242bf403d81de00f40ab8007036200ac109893103fa40fc004817f0c96092411081b70efa02f43e683430092087c10d882d00d239cc34685a51c5502f62f185ed0bde1f341a18371043a36f40e8409181de07f401e81570c9600ac4988007001205fc0d88249042608840a7814d09720244297893f17da199c6338a81207e303c3c191ef033248bc066888710a6216c43186b7105606d47618ee7017a0d3409b4091829a053c0fe81570c96001c0d88bd507ce4304734819d0512043201ec0ef0122037c01e8abf1c420be40db81cf088e01542ec82e481bf024432a867d005603bc0fe8931000e00240bf81b10492084c7ff819306fa13bc5438e730a66106409080df14da06da06fc4ef0442037c6be83e90dc6194440988a70d55048611091ef04861e044138a6d0bd606da048c02b01de07f44988007001206c41098321029e052c371845f0dca05fc124893f0cce47bc121878107f60ff40cc84b3021a0ccc93f809100d2) (ReplayFast.packedGroup 6 0x19bc47f86c3161d002602b800900c6053c010808904f101ae14e801510060c5407d820d03c2256c5858d2c8013015c03180090042053c0ab864302fe01ac28287a680d7001402b80630012053c0ab817f02f2065c0ad80bb00d63bbc109406b8c86314464c405780c600240a7802100d61a840bc82a1036e0a8c1a1808d000a152c0cb8057009f200c1cb8c99002a0a7418a8ba9009e03ec361895a811b1bd432f8c99042600140bf8197011a056a035c17900d600140ab809b02fe14340cb8aab05761f8204dc005054a0a9c0bf8511032e1c54331802706ae0b32035c1570c8619940bc82a30686019e3e8800680430024031815702fe05e40a7806705ee07040358c9d09de13c40c98567057a0b1c01084270856056c0738013060a079c1ce821281030e5c1a1406b800a05fc0cb82a305723cec1d940678102018c004814f02fe01ac0bf8067011300140bf8179032e020c17187dd0cbe0b12041c80319321bd47bc87db0b0e164486e4081800a018c0a78179032e3adc0318179000a065c0bf8e3b054e0a943d2814f02fe009c28b861502fd01ae0ab814f00d600140bc8197010200140cb8643209605e471d8221193a13d4279875f0762205a040c71506aa06cc75e406b800a053c0ab8643032e05e43d283b10f4e3adc71d808280c7018c4fd800913fa067c65b406380d64474004806300d6477c518406b80c6002403580810d4a0bba040c7af001a0c2464c898f0dea190c160406b800a01ac4cb40798ace13ac86e86410c5e2c2a035c0050aba290418491ac80c700244be855d00c30cf43d6405785c61f72028c591039500862c38542801311fc00440119f262632004c009002205e40ad8193036e3e5c10980210ec60052025c35f014500861908056802300240e08cde8013001400482570426065c0bc8a7911b2001a005c00513d207a451c400990060a7418a80fb07d90016005801100d6002400580110e5a1b1c65687f90f920a7466b88350ad2001456f836f09061fbc03184990b72033c5b38211027e2e540564011801602f400580110042001600487f906da0c6c57d859b1d5622f4002402180a2008404d400580120a743fc86d315be0dbc00240118012002c008800b00f2018401085690096289c4fe8a0d203a164c369820110dd01e67ea80088097002c2b486d30cfa01e4005808100120c54028829d0ff20084025836d1802442c45e8c3d1cfd012e33e804a8103002418a8361072e2e3203cc00b0e3a002418a829d0ff21b4c66b8f1b161e0f5c273836e80c3002400580110012002c3e48fd5190615a418a87cd00a20084030804b135228346ba89d68097247c9108c8309ee01e402589a71ace275203ccc05146501463e4832100a20444028817f0f920c8400483150042064c277800b053a1fe43698adf06de2e341ef8397161e1e9c1a18cd7054622f4755817880a31f24190802103261f342b484f70092002400587cd06861f241908315017a01840bc82a300a10186004829d0ff20db403a87330009014601081931ae615a2005c0610042002c0c9805102fe13bc3e481fd00f206dc0408157028a1ad40e087cd0ad20d0c13c81368103002c004864b036e01243118abc80f3002c0308009062a01e40ab86b510c101e6005800900c2184c0bc87c903fa014432585690f9a0d0c15182c880a30144030c00b0f9207f400380890a06002403c8315029e02040ab8643029a00840c980b509ee01843e683431ace05e41b691571a9204a2030c1fd000e06c40ab814f029a08841248bd507ce319c73484b9218206741338239083a018205ac503001606c473484b9153e41fa044c00b036202040ab874d029e190c010819302fe13bc3e4800703fa0224005814f0102055c03c8643029a1f341a185690042064c0bf84ef00120c540a782c9054605e413c8120811309247ff855301690206004850700f3002c01081930f920c842b484f70f9a012202bc193054236e40bf402180f2015c010872d0f9201ac06a806280d7177c004405780121fe41b6831b0b362bec7558161117a1fbc16981c5174648da010c00900f200843fc829d00ae01ac06580d503820f0c29f406b801201e43fc80210f920354000829d00d6015e02b86d3161e33947f1406b82b605e43e68343054607040db839500d50086010856880c7002414e86d30ff22b7c1b780631cfe1fbc8ff828123c1008603c87c900120a7436987f915be0dbc065806901aa022490f80d51906032c03c8009053a1fe42788021062a1f341ef817301022b02010c4f10382033419e8021144a36ac4c640218d4a289c4e08021131d02260658088820b07444d540fb83160e7c1ee406b838215a43e68009044205e40e181fd0642056c1a18bdb00d5035603c86bb00120a743fc842f15be0dbc06a8b670f3a465c79b40d5972a36dc686402181762f0c2d285a90a2e2d8c0d988310042035408240cb80f202f6008800881470e641ed4079801201e41b6896b00f202f400587c90012028c12483af02fe056c065824d0235032e00587c9064205fc3e69231021d02fe07d8a6e8147002403c836d017e25ac05140bf8ac2061a051c07900161f24190856902fe1f34278856702da012203cc00b02f201e405187c90f9a15a40fe8343054611840bf84f1017e1732051c7c9014602fe03c86c10ed9))) (q (ReplayFast.packedGroup 6 0x4fe01e812b857201040bc81970256084c6c682c08257055c1248221032e19543bc81e506461f440fe81c30002192c690801d1c9604ac35b883b114e1ab409f412b9a42007409542b980820824115c6c7047904ae725868c81330e5c18a86c71246259c33787d1081a348c39e835f200a2ed419a40418082002c0bc81970132084c00182c50685026615c800b0132065a076c95b01d9010600582cd02f2053c0cb8041036e0a84095822b042504ae005819702f2055c0018343057200240a78643044200543a2812b03fa0294059412b99321bd40cb8c650255010615c800900160b343508179032e02f41a1804f05c6010415f8178809f15b402742cd801605e415c80090442065c0a780030686185c28187d10599043e087839702de10c484f40ed853a0c54587820d05e60f5c07d80ed1ea10b3639381fc8593065c109817901b60b163e882c1800e29e215fc0bd05771f441a142b98016049612482b90686065c033c06702490ae605e8178856705bc84f84e102f507960f2819682df1ce461e8d64800b00140b742a7800a16fa152c0050b750a7e00285d681c7001407140c1800a0302148c005098501060028040851f00148cf428b800a0e6a144c005208d09f6002837684eb001418f4267800a48e2131c00520b50976002849a828700140a14253800a475a126c0050ee10916002848e848700141894241800a18c211fc00517a108e60028f4e8433001410c421d800a0afa108c00520e1082e002906083ef001483641e9800a3b420f3c00511f5075e0028a46835300140d4419b800a066a0e8c0051391065e0028196839b00144f941cb800a26c20d9c005132d069e0028a04833300145254187800a29020b6c005145d05960028a1482c300141bd415d800a1d0a0aac00514710546002873a828b00144ef413f97aa3b0c37240db800a05e40f28196802f1c542ad400b81b60354518800b14e228d2005c0db002e269c005800501b6269c51c80030fa2275200bc00501b628e44d388e701aa04fc0a280170012052e64c8f9d025505168128c831466029601484cb0962392c37185a10ebe11a42bc80a50f4d04fe00b80db001206ac401813e802f005c06dc0d50786035406d87aa826f107405240db996e036c09b80d5135227ac1a7800317ce275c3e88a3a81b732dc06d800900f20512087c561187a043a06dccb70296200c004813f01aa28ec4d488eb0012052c2b0829d026e140c64188030c2e1c9c25886a10b22336436187450eee2a5412f857901b5052e65b814581aa046206dc02900063acc3d38eb70962132c15385a101b504fe2b785871e7104de00280d5196e290203cc80300f23e7464c412b8ada005483e925c81b71a34180883b241d035606a800901b629ac51287c50122282a090c0910411043e585854081b7002406a8a6b131a1b042b68d35051e282a06ac0d501b600cc05980051496000c4ed40d5821e036c00480d5023602cc004844b0d7615b4275811d0b1a162c3ee80130dea3ecc014411d8ade18e40ae8403025a04745c1852481ab002400280d4823f00144f989df20da04aa08dc9690411045e096802881b7036c51a86bb0012045c0d38208822f002408b80cb1415045e69a898c81b700243d880db029603be4b4891e81b71ec43d780db01de479a06dc0090196043c3d880db006613ac2e08a7901b600cc3d786a1021e1ec42e0834f0012140c37a80290e2a1c4c32f8183050a132c1dd8af5058a0b343af82a701fa38b2087c7af0d421ec406d8009021e04460d3891e821f1ebc04c829f022d026600481010fb6164404c41018d761bd401487631945036e0028a4b001203563d889970986155c50a80cb8d7615b4275920524fe046c1054033934e29ac01980d5133a040408680ca81ab00144d880d50fb626b40048591013207da06ac10f135900ce00289ad01aa26644d388c7136204444ce90c9024223e4022913f10d221c408f87db000a26c42d188c70b421d7c3468cff134a26ac6f480330e8a20dc3ae820b0bf209ac4d080db02a213dc15682ab07c900ce37286e31d8611a40198bdc824300144d88029023f3c040654111800a26c4004810f02221f6a08dcacd19222d9a088c0050b22030404cc09904fe0052025c18d0095043e00286bb1362002437a80290ec6328c04882530f6103564d38a6b135a141c4ce80d502032694630897c81ab1144065c9a11a6a25f2004c0050196053c0cb800903621c240bf81790006033e7bc83b28197001400480cb1e9e032c4fd899f001228047fd89e101aa29aa065c27d0012032c00681010d52366a065c009019e05343d780050012033c0658309208d033e06580d5019e097206ac005038222c42eb40cf80121ec453584b4819b001424787ae8197002424a9134817b001412240b58b4e12c2056c32f0325026e28381c0804300141248ed5032d00260108009013605fa051c0070fb5026e0bc815b000a065c12485a71b561f7c1a283b280af3c042584021800a00840068057133e28140fd80031399015e00480690042002400681c100ae141c184808da3be263a044c5a705722daa02bc9a50ab2018402b8063a462070202bc9a5001a07044d08a8701a23f5a010c03d001300240318179040e200c00481c105ee00842a586d31932005414e827900d603ec0e6825924ba) (q (ReplayFast.packedGroup 6 0x74002805302ae053c321800902f2000c0ad83050426200c14e8193038200542b686d3009e11ac15180510d8635cc2b7405180060bdc40181c1053a03ec0764005803a017c030800305ee0704006829d1006051c03581cb07c632640cf86f50e7a050c002818d00a22c3a030c05300be26844be855700c1017e00e80030612263c001800d10060a740e082f700be051c14f806b872e056202fc003061200244c685030d4a0c2446181b30c2e0a7c39387d113210076092800300a600744d4805f134e0034363897d1342269493681cb118e247c03584131c5e2ec403c808111a202ca040c003134a03d444680c1016501e600186c7082638bc082846b00f213dc04085b50b6e1cf4063805c8103192c00182f703820a740ba86c714b236cc0408419088633bc34740818826323437a873d0dc63f3c06240798c9637b455e85350a66231404e82af01ea025c2cb888c80d726844d2926d039608040cf85a710dd017e48f8c04803b014c48f80030612017c4c3898b131e17a40018309118606cc0358105053e3484725801d0ebe01e427b80b280f32af409b853280d717a40018309118606cc32a871b191a067c044827680bf000c1848053123e0232029c00300a601ac0bc82070006017c0e0406b80a6000c0e0800d00bf017c00181c10012158427580791932047c03581bd095609640ae405f89d6159c64c811f00d619c40de40538006070402f81790102056c182821301ce03fc04c81fb00d202ec02940ff80be092404081c301cf000c0bc8249032e02cc23580311bd605fa040c05f02f2000c0e0800902b60c1410980e701021b4c08f856302f62adc2a084e10215020684f80bd0101039e0bc800302b60c1410981c10107047c2b18541187a183202fc0030212020c02f81cb134a25f423280c10bc608ac0cf8f7b1e75017e041800302121de418481b3118608ac034805f033d020e08480030382003405982f7053a05d4363811f01fe03a409680e70812020c00f8b0f002635c40f091d90ce608cc3c4828282eb077488440ff81fe18342a4411f884e10ac587909e821703a42de41098212269c4d289a90cc225f2084c0090006003400181c10da60a7c1cb82b281ff003444e81c081bf165c4fc40a38e7a03fa04fc9b5078a2ef2041c4271a55012e36b88f48087037c4cf89e1136e0a844818c450712068464f400383ca000c08f8cdf032e05e40ad817f2042064a020c59d1861000e00180a30082181c53b400f8746003a020c3f10081000e08f80a30082000c0cb804b05c60f8c02140539e76065a001c2b90096047c051804107c6000c04189a88007028c02083e303ee028c02083e30096000c01ac99d059a267a001c0a300820f8c001804b023e00d42b383e3057a014c2ce84f11862230c1e5897e80a70d3c1c2403584ce27842788c311305000e051804107c6000c4cf804b05b9000e05180410096000c08f83e3006a073401bc1a7187206ca01ac0350b3a13c4618809e806b0f8c4f08985069e04241f189e10f620d3c4c287d113fe05d446b83230ef200d412f8f3109962ef453c8e4b0b4224a44778787108e206443881130bee09942c480fd1bbd00d62b386c509d6004c5858035085613e401b84090f12014c2674083830e27f469889ea80bf017c79d404b8146000c08f80830082012c401814719320a741ae873d031a0f7c1ed831506fe082a041c0a30082000c08f83e303f6167432c404b8216159c1f18803028e0a7400a82a5031a179c025400381b6000c0e580a300820f8c16240038106047c051844b000601041f18f3d133d000e0018083023e028c02083e30509020e04180a304da06444cf8f0b1342041e0c5880309d6041a136c0830146010414a83e30006200c0c584eb020e09b438d8c98852b062c4018191139a13ac1b381078c0e3252041c0db014601041f18083020e0b02136c14505460a52083c0a300820f8c041826d0106028c02083e3020d020e051804107c6020c0fbc2c50395020e05181f70b220a6c854804107c6020c4cf429b800601041f1829a83ef07dc15c4295830e05940d3904303ad0a3e4c08d35139d07de051804107c6047c08581f70396266c4cf8271133907de02080a30216159c08f804107c607dc142c145139a167414741f780060a8c1f186c509d6061c0e681f7034e0ce42789103076a0a140b98639157a075c38d925d0271042e2b384eb10063c4c31b818d16161cf414a810a83c7078c5fb42e980fe337a16ec99d059b30e44be42c5834e3a1c0d9411f8166047a15cc1e519bd047e06d811f03ca0ae4160c13f034d0ae6083826d933e3c2c4d041078006041a08fc77904da0ae408f81ca8573028c2b384eb04da161c22582b9133a266c1c182bf96420ed42c890ac85730794001829b939a3a1c4c0426d81460104401858721ba09b42ba873c84db200c2c390dd02160a6c15b41e5814606461f1804082831cf40a0863a8257200c0918b0f07b9028e09580a302fe064412481790442065c03482b88387065c2cb826c832304ac1248179032e028c0bf85a703860642010c02102fd070e09580a3032e09240bf812d038504fe7858164825700f4051c04100fe04ac09f8197049205fc2d381e50426038c05141e582fe09240cb81e50fa2070e0e18b3a85731de46d5817c83cb09240cb85a704d9) (ReplayFast.packedGroup 6 0x23404040998006005413f90f2811b000c0398c9880c7018c044c00501030c643d8407d8d7201e608a800280c7046c002405f80060c441ac404f9652000a01bcfef000500464c08557139d00361a487e0800b00440c380050022018c0e6803700220514006804f03a21b1c0d98f17047a0592027c94d00050046031800d009e01f43d8805f0021013e001808100f2018c006804f01120cfc3d78cf91e7a113a044ca7113b5020603c8063001a020403180891a2601e400680990136023419f80871e7a3e4459088d7136e27fc78685a30552092c55e408d80c60264046409b8006272c4da89e1055213c455e8b3f13d90266001800d0132026c3d787b10d42152c7c88b210dea16442068b5312a9026e00686c7047a0a3a04cc063001a1b1c4c18d35047a278a040c9d713d601f419f83e31e7a27f203cc00300f200343d78cf9067501e603c8cdf0112020403c858700c61ec4689856709d6023404b833f057d025e45989e0811b272c4e68c39130102263d786a1001a252c0014087967e000a040c03d00f301e40b3800c80fb275c4f590a505ae289a03cc209001a1ebc350823c80c7000c00680630f621ebc67c827880b3000c401830f00b206342ba88cf02462c3a035c4af063a14aa031c00d0f5e1a8403180030c1e0032031c23d0651018600886a70969014e0f7800280a3183c00140418562203a006c00d008206aa025c0030ada085a021c56d077901060068cb7023100fe001831b0b0e437464c825b056d004688c89fc801b003401f801113f500fe0068cb713fa3e4c4c7403980060e2c401830f01f600d637a802924ba1e6a019c47d099d008640180030ac2415c15e8021161e0e743028b8f20760e1c2e181bf20610086001838b061e158482b8255119e016c17e838701c22c2a006c00d004100c600181c50376396c043402580060a7418d856121f6166c59b84e90b860bf4289818b171e41244ad820c801b000c019800d0ac2052401890570f5e04a411b805b00ea344c2b28025006a239c5908f910b4616840258028806b1a944e082a9067e2c847c8832d0cae2cd2019c003001a158482b82bd06221ebc350814d025213ac1e081c502f6004c46491db00e100c6001800d0ac2415c2b785870f5e053427580230c7201d486c818e804b257c4f540238b6e3a9a010c187196e0552006c7af007e1ec2005c9eb13d2279c330898280130ad4001c00905920024006800300420024019807f0069000e0018025034e0024006813f00a2000c004800d0016008417d804080070184012800300a600c4004800d00161954010867d177a29e4727870f0072008c2ce80428073002401c402380460d3c19883891b0e1134097850f10510186010802500a600c4004800d00161acc217869b039e303417d809e80070024006800280a70094028800904ad0146918802080630024006800b004201fc4f08e8713050096004800d001601fc010401d8b42168c346884300390086010803102f200240bf80bd0686065c10981791a6202ca010c031004a0082018c009001a00c2001c00305c100c6028803105e1014601880031b35013e53889ee80630084004800d00be002a010c003009e08740cb800905c60084004821302f2083c0188003036209240cb800905c6084c0bc837d0fbe1644165815b00fa29e2027c009001a00f40278009001a00c4005404f81a60026027809b0011007641d90948013000c00481b1032e0074028806100a605fa030c04f00fe018a00ec00900d600740278063000604b402881fd036205e445881b700fe065c150817f1c76064c30b8221075e056c13c80bb01ba01e42fe85fb0846018203ccc4d0b5e07b2035c01d021a013a031c003001205e4110819700c601ac0fe893106420292035c009032e000c0d88179029e10f415d4063801208840cb80030362007402781790a0e06dc0a7815b087a0d0c33e810d0fa2064c0fe89310642037415087a70696108c32484fb1536067421d40538f761f440fe404f80060024028804f02fe065c05987d10bc23de2028c00901b5013e00e8009004b000c02f821c803b0494004c0090382141c00e40098012007417480d48013013c17b81c1003a00940818009173e2c3c075404f803a035417d802480830a441454025804a070417b8041123e00743d686a110c1010600e8063004b007406a87b100fe01a200ec025039606cc184801c804b0104012911b13510106020805300a2000c11f86a70f5a25f42ae805f133d010602080530d4e0144027806b14c6017c13c406b804a0c240018f56809f00940e0839700a205bc84f8605086220442a04041853e0096001804f00a201ac0208a0d00163c2c02f89fc8047008c0128b068083014403c806b0ace002c8be89fd0082263a03cc06b001601440b39132808313c4020406b94e2014e00189ad0722014c3d840618fd62074427882302a6309a02fc56d22f9014e00180e50016000c2a5917d096901460018051030e0a44531819880a3000c02889a908ca0fda028c00300a20c244c98f57131e298c2a5917d00d101460288a710a6d01460019126809f26a453889ac803b000c0c3800594e20662001c003000a08d4001800d000b000c04d800303820bdc00e800502f2056c1828213053a013c0a386c71932200c39e8143031a2c3c05883de809f)))) (q (q (ReplayFast.packedGroup 6 0x26c48f8089001604ca04dc089003e002c04880690265022605d801f8016001400f803700bb2294001403784820c0c144401f800607bc005814d04321474144400b803e002c02a80048017007c0058005006e026c020810119f6026201bc00b0082022400f800505ee026c03d806b040201743b1803680bb001400f807b013602d41e840378d76017401b84291b5900de001829d0d762f4c7d580371a5e3a8c22081f50f320b6c0618b5c80bb000c14e86bb17a63eac0208ff503c646c405c8625002601740c48afb019a10a491484170f261172066c45908b61e4c134406b800600dc020807301ae00a403a800309ce103c67f85b700d5025e3b484dd0f31022600f800b12d2000c00283d1085e026c02082f7006e0a7435d808909da025c0b58c9102be0dac55f851f1eba10140fa8f1481130224686409b83a20c0c0d940899e0210bc0148089012e3de42c7409796ce2a3a044cf0100523de42b540378006077c65f401f80fa002e002801f00aa007c002809b003e001417b80890016031c11d86a5006e0312005c00505ee00dc002801f018e033400f800b011203543d68005012e0c2c4c082711309035600280c70f5a152c163812d08322b8423140898006007c002894d018e0224066c6a5018b263418589e88113007c00587ad0006001417b80a90a96022406280310b223e22063c98f061627aa055c0030ada085c82b81dd037602ac09440c58006152c0448217025200c40ee80ab85320832054c0030ac20af482b803105a6058414c820d03ba0784285400b803e0014005809b839a0c2c0d9400b8006026c00f8005129a002c185898109ae262a04dc003003e2534002812d0052002c1858f911301007e001801f030e00140d9860f02aa1a9418181d1053a05140f382f70152200c07d8c99002a1bd43a2925d03ae07a402181a70aba026c0b28263015634642f9841d04b601742438abd207e0ac4157821b01e22422055c643018a17ec54280aa818b190c299841f083a02ae3d386650dc60ac415780d88153000c00f81870c1e0554352806385221eb201fc58b03f100d614e880309d60054369856d029601bc25286c30c6e018c3bb401f800600fc3078035003e001402c82790152301449740a9931e0c0c4e0406f80063eac87d90f3075a0a041464059800615b40c28c98807f00d400f803f0006183c14e8039008609e402c8c051ef227ea02ccf7913f9010e0218002807f007c001800505ee183c14e8039007e3194001880319f6166c587858b005500fe00282f7007900d6001801f000a0bdc30780c5007e00941e8829d100613ac08380351ef10096001829d1006158482b8031004a08341d6806f0316187c03a403f803e200c01f402b8006016414e812b005611c420180a901563d9c1df8afe8057000c7d5802a818b007c00282f7053a027640180fb013730f42d6401f8006026c00f891f0189026e001801f018e183c48f800501aa178c2cb809d019a026c45480f51119035648f91f0813b000c00282f71a92007c063860f123e178c2cb87ad019a1a8425880030b2e0a745ae809d161e1f7c19b8ab902e62232063c003003e247c30780c723e1034e312820c819b28345058661130d031e001801f0c1e001417b803d123e04b401484b116764874805403d800601d42db829d0da6103c2958525007a0b4410a820d08860774038847507f100f600180750b6e103c295827b08ea30f41fc842505862c3c4ae8012803f000c00f803d018b183c041c3a5000501ee4de83031315007e01e8005000630f405e860f053a1b4c08f801f010601ec8f884b11222027205ec0031aca0b0a04ec4e10eca1e6204dc98f131a3e344c240838006158c03a84e7081e06f200fc003023e1b4c3078c3d05ee020c306854901d2004c27080330052007c26384b10fba164419b840301520b5200fc00300660a743cc84cf03d2128400f84d5220a41d2019c765006500f6034854b000a000c17b86d300ea139c207817b1c8214a42c88c2504f500463d383270c3100160088145000a00f403f86b3017a074410882a911da0b0201ec011019a001404d801100fe069c01e8f0b02ca3c04153409b80220514002803d0136069c27880c71e16059478084c904a61a2204dc03d0022051400280c100fa074415480cb02ca35cc04e8252807b0044002809b034e031401e809b8022026c002809f12d209743d840c79b4a05b2062c10d027d030614887b08113000c2a59057123d02062aa80028083000c35781d8801b168c006401d8b4616843468041003901ee2ce80de802300140408089018201ec05e8011014d0306002842f0ac6321c7b540bd81760012040c3170f6101ee044800300f601cc002407b800a01ec04040bb8d8201e203dc07b054e000c0028023041215b42b79057009604a4001831b0d82077c0dc40238006008c03a40b18006329c03a8471081e136c2db84ae80f70014040800500f6000c2b686c1063601d46a485c3081e13942908031095e077c3788c9280f70484002406380f601dc2bb401181120014031807f019602740148010814b1ae4649804a8023026c3d880111f22170204fc00309d61ae42b6856f023a415c025858d006204a40ef8b67035a0a641278138813b000c27586b90ada48143b18c93009601c472d82511e56060a04dc00500c6) (q (ReplayFast.packedGroup 6 0x190c137904b0f4e00a40bb882d1c2e2062014c003000a002c0a78e5307921a32011c0050016000c00c8371036e0d0c12483af029e055c0118193155a05a427d8f81079239543468787101e21e40e98a6f18e6037400440198032000c0058005049205fc2d38157029e02b4002811f187a183405e84e1006612c200cc0ed0079002e0018220800b065c001c005006e1a8400580030032091418b80ff01ee1ec200cc003003206cc0e6830b001600a469a847f02c900a600c80030366073418580c0803300140058003116200a418c828a80070064001800480330064005802f063200ec3d88037018a1aa4112403b803200bc0058319000a22c4099402f803200bc01d80a7001600dc3508563085e3daa01dc03700161a8403c402f806e002c350800501b604bc0a280bb027e01d4080813d025201c40d4842905261014237820303e500660028019000703fc0058003062e46ba00cc019001600bc18c807d235d0066002800b116200bc0fd80db0632026401d859d09e2001419187b100f6178c30e80191e763cf409887da8077001406d800b013200bc08b87db0016001445881fb0632169c03d87b0805f00a400580370d42001403e80550f62152c01784eb240a00ec03085c71cb600c4073807103be42fa030c03b001600140a580cd03be025a01dc0290016001408380e101be103c2a885c3006214b40b880a501d6077c3c891c0805f002c01b86a1022100a600580d700e5002e0058037000a00a40d981870d4e066407f805f039a30e40d34029801600dc01780290076113c030810f1e7646bc057812480c3018401b403b8076002c01b86a10fb61bd465680828077002c00280d500c6039c0a1803b00520154087802f006e1a842c8859d130a34d44fa8567010632b40ed8b0b0281020e00580d5006e1a8403186770812104407380c30a71018e01b86a1000a038406f80a2807700bc0348029235d00be005802f012a018c005402f801600dc35080050276037c064802e80530234005c037010600ec005808f00520522041c03702aa1a940c3403b810600ec05b91af006e130435284ba816f00ec04180b7006e053400280b9023a05bc10440b7806e031435280c68077023c0418037029a1a840028563016e00ec275813902f604a4018805b023a04540388227035a076c1e081ff0026117429190d8807700dc8d7803b0a7d02de2b180370d42001405c800f023a05bc4b38013033613847f184cd0f2a0bf40ae4083806e05343508005025e051405d8075011e04f408084e700e204a40bd891f010600140a2812f01b60e5c0788c3d176a08c419a4037806e1eba046c0ff000900de01b800501fe00dc029805480c7001402fc0d50d8e059c14b873d0192045201bc0370366017c62081a680bf018c01b805f0365018e0318005011302ec09781010251018e01b806280bf447c0e64037806e017c0464077819a077c116405f811200dc03b805f014e001405d812f020204a403b912080bf001405c810b0212017c1d18d9d00e2046407280df0f5a152c018891e80ef023c0448037000a02dc80a80db0176051403a813f01ca01c4205843307f20814708846f093e0e643ba815907aa01dc2b0815e816f00dc087808f0052001405c8967001e004c5cf8cff144a048c514409781ce42fc06481288113022401b807d2029022601b8089011b0c643d64089806e023401b80ef0f5901ce00280db0d76051403a812f053a01cc04b80b70732200c0b58246806f00dc11d8089202a00dc3d680050172259c00785ad00d10226002803703f602240a4cf79021f02cc0024089800a00dc0fd86f50f5a15747ab8c9900d100de0448037202a043c1448cd30499043e01b8005017204740b94089800a02ec080812f006e04a48904037829200dc04487ae806f05240028037027e0e5c08781f1175100de01b87ae829305240479115202a02e43d7812308c505260b68005053a04fc0d781611906043c3d78667125d043e06d8397021e05220b9d12102df396c055416d811e00a20b5cbb501e1058600280db017601d409e8161081611dc867408f8fa20012001c08f0005059e56b800282c309ec001402f805e000a0afd23700050566290800282a7166c00140d781ae000a0a5c217000504f609e8002816f02dc001414984e6000a0a3ca5f000505164a1800282871224001413f834a000a09dc4810005030e061800280e301c40014139a0ae000a039c073000504de900800280eb01d4001412f9b96000a095c25b000504968af8002824729f400141218452000a08ed0f90005046e87980028233232400141159766000a085cfc3000504267e38002820f3aec00141059f1e000a081cf5b000504066a4800281ff31b400140f19572000a076c30f00050326064800281d70b3c001400980120c32074c0090369039e16c800281cb0b5400140e186c6000a06fc3650005036e1ad800281b30da400140d58392000a066c1bb000502ee18d800281730c44001409b89d218e200fc003037604ea005c9fd0d4a27ea002c003000a007c02a81ef000a007c02a800b0176022613e830b0511007e00580890136007c18c80810265006e00187db0fba164419b804b2296006c13d409b8176022602e800b029a0a2400f8c410471007e0018005003e0bdc6a482f500e9007e001801f0aaa) (ReplayFast.packedGroup 6 0x363e8800900060014006808104260d0c19f800f0fb900360028003025a003c009812d002e0024001800500ee053c007800d04923194025401780060014096800f0026000c1a1800f0032005c10940199f22001200bc003025a053c00180050176003c006801b049100460048003060e0422007c007000a002400186f50e1204dc0a74009801e000400280030bc2005c0bf800904260044067400f801e013c37a8005000600241098f910575005e00786cd0826051a007c00100060872006c00724460012004c0010006017410e40078002000c0d84001800a000c004817f000200340074001800a000c0008213001a001c00acf9107650036043800c80030004020800d800600140058017002a06dc006800902fe1de400c8193115203740be4019800a000c004817f001a16743ed800300023c04121401780120c640004015802a000c00088d904850056006800500060024009cf7902fd003600180150326056c00681b70026015478b83b2802b00040868005000609240048013003a084a009c013000204b404c8015193203645b388ff024d004e001800902fe00340db815b0a1200140018001001205fc12485a700ad0026000807f00160014001815b029e000433e80170426002400681b700aa0be400c81950026064c2f984f701ba1ae43b982e50a760ab40e7841907d21a643a28763152a07f200cc0030016005c00681b70012084c0ad80010cfa004c0c985f309ee0374454854b02961dcc29d8591055a0aac3c74009802e002404f8000802f0164004c005000600240338248802725a400040098006056c1a180090026084c00681b7002e2fec0c9401781960002009c0590013001400182490686056c0048213001a0154709400d80fa0002004c003000a000412480bb00d500060018005001200040bf800d001f001c7bc400981660022000c00100be0026001800904260d0c008800d810e0002004c0510003001400580030012084c000814f001e064c00c85f302fe16740ab800d0646190c79e8f7906a20d4c38987c105fe212c74880a102c6044a000c003000a002c0078193003213dc00680090426055c0a786430a06004c0fe8007000200ac55e85a30b4223e402286e50dc6013442b81a308d2220c20080e90cd5004e001814f0006064c10987790242004c72d815b0096007c066822d036e015417c81cf1e85004e00180050016064c2f984f70492024c04285971bda022c3ef8351005a3042007c003000a002c00c800f001a00241098157029e190c3bc8013002e06dc3e881fd000e00043ed86e30043168c2bc87a71afa0ab447c8300802f158409c803101720af408e89670206063c72d8b0b0135004e00180050016056c1918213029e190c0bf84f10b3a004c0db805505f200842fc85f70046005c13781d50fb61c54389865d0ebe03cc4334017800a002c2ce8023103e005c7bc4023a1c60012010c0050016167427887db0e2a1c4c3d3877d055601147cc8e9110e2009c3e08e450a32212c07e811300ca09aa009c56701720af44b385ac801f000c0028249001a053c00785970fa200aa007c0030012084c0ad8249030200340ab814f0c861de4007805505f21f440018005001607f40038001076a1f6c09a83510b561e1c43886e507720984135400f8006001400680090426092405c800f12ce004c3068fe3003b05fc07180b4803302cc006c003001a00240108005000605fc1098271068500360028003001a00241098343004600740c984f7164205a42c88018803b000c011800904260d0c008800d0dae055c2b08139004a0154001800b000a0dc40db821306860e0c19f8129046e09d416f81d31b260072012c0b90151008e00180090043084c1a1812d0021006605c80aa801b000c004821306860034008c003000a001c7c8400d800600141a182130492135c096400980320024006800301b6200c08d8153031a056c1cb8399036e00440bf80211e82064a010c6050176200c64c8c3321ba12b40824011825e04a2006c0030016001400c801102fe13c42ce83430012200c0ab814f01760a7401081930be6008c01c80fb002a09e492e8609038e0ac41578817008e1f8400683470ebd0086001817f0042008e00184f1029e190c0244021853a02ec04e401180320044004804300690046004802101760092004c005000600640a782490b2e00ac3e880030032055c0048003000a05fc27883430492165c0a7864300221f7a004c0050016000c1a1814f003209242cb802b075e055c01181b706e205a41c784ff09fa33fc7c08e550792005c3468877101e074c5a582e7001203d407c8c028047000c1a18779004601d424380288057000c002863303f900a60018005001609242f18597029e190c0c9809309ee37b43d38d1700da0abc20e880f112a136465d402380ea1c7c02d80bb053a30f405e876508e61bcc11780d2803302cc001802906e2008c0bf8157029e190c17f80290032161c401801521ba15c40374029804600640148c3d100603b414e80fb007e00ac0094029993203b409582b68047016400cc0b30006055c3bc8343003206dc1b8802300060014005824902fe169c0a7864302b601a401787a71ca62cec7c083c90052013432e882d1132146c0e980bf044500a60018005029e3e04014402f8006001400585a7029e))) (q (ReplayFast.packedGroup 3 0x1f6c2bc907e802b000c002800f002e0054109401780ba000c1d9800d000a002c00780070006006400480010642053c49883250fb641fc245902707922a6c1a4804d0d1a087c45088ab105a16cc0c9817f0c2e0242008c00f000a000c00d80130012000c00780050036042c06880b9002e00440f5819311521f6c2a5859102950046004810b0212004421a869f099a30ea00dc0b3002f00341538053001a000c1a18321003605fc00b8001001a000c0038005003224c40c984ef0649006e007800500060d0c00d8f910425006e0068009000205440584019801a000c0fe4017800e0014004800302fe053c384810d050d) (q (ReplayFast.packedGroup 1 0x440db814f0642000410987db004241fa000c0050006003c0008343002a33fc044824880030004001800d001e001400c80070642053c00a8931064a) (ReplayFast.packedGroup 0 0x1800f000a0054009800900fe0034001800f000e00140058019002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473924 : (runProg 6 (evenMask 217) (s2473924,get4 s2473924 0) p2473924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h61 h63 h64 h76 h84 h100 h122 h125 h127 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473924 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3309,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z988 84),Z4119,(R u84 Z988 84),(R u84 Z988 84)⟩,(R Z1715 u36 36),Z2410⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3635,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1156 71),(R Z1901 u69 69),Z2604⟩,⟨⟨(R Z549 u140 140),Z3941,(R Z549 u140 140),(R Z549 u140 140)⟩,Z1382,Z2086,Z2759⟩,⟨⟨Z758,(R Z4018 u76 76),Z758,Z758⟩,Z1535,(R (R Z2297 u61 61) u173 173),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3352,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1025 u5 5),Z4137,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1768 u36 36),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u1 Z385 1),Z3749,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1220 57),(R u70 Z1941 70),Z2647⟩,⟨⟨(R Z627 u69 69),Z3961,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u84 Z1419 84),Z2158,Z2783⟩,⟨⟨(R u1 Z808 1),Z4053,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1571,Z2337,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1069 6),Z4156,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1832 100),Z2487⟩,⟨⟨Z443,Z3902,Z443,Z443⟩,Z1280,(R u71 Z1994 71),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨(R u70 Z670 70),(R Z3979 u76 76),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R (R Z2217 u105 105) u123 123),Z2803⟩,⟨⟨Z878,Z4071,Z878,Z878⟩,Z1617,Z2362,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3505,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1113 7),Z1854,Z2557⟩,⟨⟨Z493,Z3922,Z493,Z493⟩,(R (R Z1345 u59 59) u155 155),(R u100 Z2043 100),Z2710⟩,⟨⟨(R u71 Z720 71),Z3999,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1511,Z2250,(R u63 Z2824 63)⟩,⟨⟨(R u84 Z929 84),Z4091,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1640,Z2384,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3313 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z994 84),Z4124,(R u84 Z994 84),(R u84 Z994 84)⟩,(R u100 Z1722 100),Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3651,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1178,(R u6 Z1912 6),(R Z2617 u179 179)⟩,⟨⟨(R Z553 u140 140),Z3947,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1391,Z2124,Z2764⟩,⟨⟨Z768,(R Z4023 u76 76),Z768,Z768⟩,(R u63 Z1541 63),(R (R Z2302 u61 61) u173 173),Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3373,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1039,Z4142,Z1039,Z1039⟩,(R u100 Z1775 100),Z2464⟩,⟨⟨(R u65 Z399 65),Z3795,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1229 57),(R u70 Z1949 70),Z2658⟩,⟨⟨(R u6 Z642 6),Z3965,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1436,(R (R Z2167 u105 105) u122 122),Z2787⟩,⟨⟨(R u65 Z824 65),Z4057,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1584 u127 127),Z2342,Z3052⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3445,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1076 6),Z4162,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1838 100),(R u57 Z2497 57)⟩,⟨⟨Z466,Z3908,Z466,Z466⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2002 71),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z677 70),Z3985,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,(R (R Z2222 u105 105) u123 123),(R u63 Z2808 63)⟩,⟨⟨(R u84 Z886 84),Z4075,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1624,Z2369,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1124 7),Z1869,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z519,Z3926,Z519,Z519⟩,Z1354,Z2051,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z727 71),Z4003,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1518,Z2255,Z2838⟩,⟨⟨Z937,Z4095,Z937,Z937⟩,(R u1 Z1653 1),(R u63 Z2388 63),(R u125 Z3193 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1001 84),Z4128,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u100 Z1731 100),(R Z2432 u127 127)⟩,⟨⟨Z368,Z3668,Z368,Z368⟩,(R u84 Z1194 84),(R u6 Z1920 6),Z2627⟩,⟨⟨Z599,Z3951,Z599,Z599⟩,(R u84 Z1403 84),Z2132,Z2768⟩,⟨⟨(R Z787 u76 76),(R Z4027 u76 76),(R Z787 u76 76),(R Z787 u76 76)⟩,(R u63 Z1549 63),Z2329,Z2894⟩⟩,⟨⟨⟨Z88,Z3380,Z88,Z88⟩,⟨(R Z1053 u69 69),Z4147,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1783,Z2471⟩,⟨⟨Z424,Z3854,Z424,Z424⟩,(R u57 Z1235 57),Z1958,Z2675⟩,⟨⟨(R u6 Z650 6),Z3969,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1453 u61 61) u157 157),Z2174,Z2792⟩,⟨⟨Z854,Z4061,Z854,Z854⟩,Z1599,Z2348,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3488,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1095 70),(R u100 Z1843 100),(R u57 Z2505 57)⟩,⟨⟨Z474,Z3912,Z474,Z474⟩,Z1312,Z2011,(R u84 Z2691 84)⟩,⟨⟨(R u7 Z688 7),Z3989,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1496,Z2227,(R u63 Z2814 63)⟩,⟨⟨Z911,Z4081,Z911,Z911⟩,Z1629,Z2376,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3550,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),Z1880,Z2586⟩,⟨⟨Z530,Z3930,Z530,Z530⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2070 57),Z2742⟩,⟨⟨Z735,Z4007,Z735,Z735⟩,Z1523,(R u100 Z2263 100),(R Z2853 u127 127)⟩,⟨⟨(R u84 Z978 84),Z4099,(R u84 Z978 84),(R u84 Z978 84)⟩,(R u1 Z1659 1),Z2393,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,Z4133,Z1006,Z1006⟩,Z1746,Z2448⟩,⟨⟨(R u1 Z377 1),Z3696,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u84 Z1202 84),(R u6 Z1925 6),(R Z2643 u113 113)⟩,⟨⟨Z610,Z3957,Z610,Z610⟩,(R u84 Z1410 84),(R (R Z2142 u58 58) u170 170),Z2779⟩,⟨⟨(R u1 Z798 1),Z4048,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1562,Z2333,Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3386,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1060 6),Z4151,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1826 100),Z2483⟩,⟨⟨Z434,Z3897,Z434,Z434⟩,Z1272,(R u7 Z1971 7),(R u100 Z2679 100)⟩,⟨⟨(R u70 Z661 70),Z3973,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,(R (R Z2195 u59 59) u171 171),Z2797⟩,⟨⟨(R u84 Z872 84),Z4067,(R u84 Z872 84),(R u84 Z872 84)⟩,(R (R Z1612 u64 64) u160 160),Z2358,Z3096⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3496,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),(R u100 Z1849 100),Z2547⟩,⟨⟨Z480,Z3918,Z480,Z480⟩,(R (R Z1320 u89 89) u122 122),(R Z2034 u36 36),Z2703⟩,⟨⟨(R u7 Z700 7),Z3995,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1502,Z2235,Z2819⟩,⟨⟨(R Z921 u20 20),Z4085,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1636,Z2380,Z3178⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3586,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),Z1889,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z537,Z3934,Z537,Z537⟩,Z1376,(R u57 Z2078 57),Z2755⟩,⟨⟨Z749,Z4011,Z749,Z749⟩,Z1530,Z2281,Z2859⟩,⟨⟨(R u84 Z982 84),Z4115,(R u84 Z982 84),(R u84 Z982 84)⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2398 63),Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3310,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z989 84),Z4120,(R u84 Z989 84),(R u84 Z989 84)⟩,(R Z1716 u36 36),Z2412⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3641,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1158,(R Z1902 u69 69),Z2610⟩,⟨⟨(R Z550 u140 140),Z3942,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1385,Z2117,Z2760⟩,⟨⟨Z760,(R Z4019 u76 76),Z760,Z760⟩,(R u63 Z1538 63),(R (R Z2299 u61 61) u173 173),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3353,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1027 u5 5),Z4138,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1769 u36 36),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u1 Z386 1),Z3756,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1223 57),(R u70 Z1944 70),Z2648⟩,⟨⟨Z633,Z3962,Z633,Z633⟩,Z1428,Z2161,Z2784⟩,⟨⟨(R u1 Z809 1),Z4054,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1572,Z2339,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3417,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u6 Z1071 6),Z4158,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1834 100),(R u57 Z2490 57)⟩,⟨⟨Z453,(R Z3903 u76 76),Z453,Z453⟩,Z1281,(R u71 Z1997 71),Z2684⟩,⟨⟨(R u70 Z673 70),(R Z3980 u76 76),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,(R (R Z2219 u105 105) u123 123),Z2804⟩,⟨⟨Z880,Z4072,Z880,Z880⟩,Z1619,Z2366,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3517,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1116 7),Z1860,Z2560⟩,⟨⟨Z512,Z3923,Z512,Z512⟩,(R (R Z1346 u59 59) u155 155),Z2045,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z721 71),Z4000,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,(R u100 Z2251 100),Z2833⟩,⟨⟨(R u84 Z931 84),Z4092,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u1 Z1644 1),(R u63 Z2385 63),(R u125 Z3186 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3314 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),Z4125,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1724,Z2421⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3661,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1184 u20 20),(R u6 Z1914 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z580,Z3948,Z580,Z580⟩,Z1394,Z2126,Z2765⟩,⟨⟨Z775,(R Z4024 u76 76),Z775,Z775⟩,(R u63 Z1543 63),(R u125 Z2305 125),Z2888⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3375,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1041,Z4143,Z1041,Z1041⟩,(R u100 Z1777 100),Z2467⟩,⟨⟨(R u65 Z405 65),Z3816,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1231 57),(R u70 Z1950 70),(R (R Z2671 u20 20) u36 36)⟩,⟨⟨(R u6 Z644 6),Z3966,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2168 u105 105) u122 122),Z2788⟩,⟨⟨(R u65 Z830 65),Z4058,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1585 u127 127),Z2343,Z3072⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3446,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1077 6),Z4163,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1839 100),(R u57 Z2499 57)⟩,⟨⟨(R Z468 u76 76),Z3909,(R Z468 u76 76),(R Z468 u76 76)⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2003 71),(R u84 Z2688 84)⟩,⟨⟨(R u70 Z679 70),Z3986,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1492,Z2223,Z2810⟩,⟨⟨Z889,Z4077,Z889,Z889⟩,Z1626,Z2371,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3545,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),(R Z1874 u5 5),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z521 u76 76),Z3927,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1365,(R u100 Z2054 100),(R u125 Z2728 125)⟩,⟨⟨(R u71 Z729 71),Z4004,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1519,(R u100 Z2257 100),Z2839⟩,⟨⟨Z939,Z4096,Z939,Z939⟩,(R u1 Z1655 1),Z2389,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1002 84),Z4129,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u100 Z1733 100),(R Z2433 u127 127)⟩,⟨⟨(R u1 Z370 1),Z3670,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u84 Z1196 84),(R u6 Z1921 6),Z2639⟩,⟨⟨(R Z601 u5 5),Z3952,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1405,(R (R Z2138 u58 58) u170 170),Z2770⟩,⟨⟨(R Z791 u76 76),(R Z4028 u76 76),(R Z791 u76 76),(R Z791 u76 76)⟩,(R u63 Z1550 63),Z2330,Z2899⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3382,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1055 u69 69),Z4148,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1786,Z2473⟩,⟨⟨Z425,Z3866,Z425,Z425⟩,Z1237,(R u7 Z1962 7),(R u100 Z2676 100)⟩,⟨⟨(R u6 Z651 6),Z3970,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2191 u59 59) u171 171),Z2793⟩,⟨⟨Z863,Z4063,Z863,Z863⟩,(R (R Z1609 u64 64) u160 160),Z2351,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3489,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1097 70),(R u100 Z1846 100),(R u57 Z2506 57)⟩,⟨⟨Z475,Z3913,Z475,Z475⟩,(R (R Z1317 u89 89) u122 122),Z2019,(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨(R u7 Z691 7),Z3990,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1497,Z2229,(R u63 Z2815 63)⟩,⟨⟨Z913,Z4082,Z913,Z913⟩,Z1630,Z2377,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3551,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),Z1881,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z531,Z3931,Z531,Z531⟩,(R Z1373 u123 123),(R u57 Z2072 57),(R Z2749 u113 113)⟩,⟨⟨Z739,Z4008,Z739,Z739⟩,Z1525,(R u100 Z2266 100),(R Z2854 u127 127)⟩,⟨⟨(R u84 Z979 84),Z4100,(R u84 Z979 84),(R u84 Z979 84)⟩,(R u65 Z1670 65),(R u63 Z2394 63),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3325,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,Z4134,Z1013,Z1013⟩,Z1757,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u1 Z379 1),Z3697,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1204,(R u70 Z1935 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z612,Z3958,Z612,Z612⟩,(R u84 Z1412 84),(R (R Z2143 u58 58) u170 170),Z2780⟩,⟨⟨(R u1 Z802 1),Z4049,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1563,Z2334,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3388,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1063 6),Z4153,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1827 100),Z2484⟩,⟨⟨Z437,Z3898,Z437,Z437⟩,Z1274,(R u7 Z1978 7),(R u84 Z2680 84)⟩,⟨⟨(R u70 Z664 70),Z3974,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1483,(R (R Z2196 u59 59) u171 171),Z2800⟩,⟨⟨(R u84 Z873 84),Z4068,(R u84 Z873 84),(R u84 Z873 84)⟩,(R (R Z1613 u64 64) u160 160),Z2359,Z3097⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3498,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u100 Z1850 100),Z2548⟩,⟨⟨Z481,Z3919,Z481,Z481⟩,(R Z1321 u122 122),(R u100 Z2038 100),Z2704⟩,⟨⟨(R u7 Z701 7),Z3996,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1508,Z2236,(R u63 Z2820 63)⟩,⟨⟨(R u84 Z925 84),Z4086,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1637,Z2381,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3602,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),Z1890,(R Z2593 u122 122)⟩,⟨⟨Z539,Z3935,Z539,Z539⟩,Z1378,(R u57 Z2080 57),Z2756⟩,⟨⟨Z751,Z4012,Z751,Z751⟩,Z1531,Z2283,Z2872⟩,⟨⟨(R u84 Z983 84),Z4116,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1693,(R u63 Z2399 63),Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3311 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z990 84),Z4121,(R u84 Z990 84),(R u84 Z990 84)⟩,(R u100 Z1720 100),Z2413⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3642,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,(R Z1903 u69 69),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z551 u140 140),(R Z3943 u76 76),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1387,Z2119,Z2761⟩,⟨⟨Z761,(R Z4021 u76 76),Z761,Z761⟩,Z1539,(R (R Z2300 u61 61) u173 173),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3359,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1031,Z4140,Z1031,Z1031⟩,(R u100 Z1773 100),Z2462⟩,⟨⟨(R Z391 u137 137),Z3793,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u57 Z1225 57),(R u70 Z1946 70),Z2649⟩,⟨⟨(R u6 Z638 6),Z3963,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1433,(R (R Z2164 u105 105) u122 122),Z2785⟩,⟨⟨(R u1 Z811 1),Z4055,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1582 u127 127),Z2340,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3420,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1073 6),Z4159,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1836 100),(R u57 Z2493 57)⟩,⟨⟨Z454,(R Z3904 u76 76),Z454,Z454⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1999 71),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z674 70),Z3983,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,(R (R Z2220 u105 105) u123 123),Z2806⟩,⟨⟨(R u84 Z882 84),Z4073,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1620,Z2367,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1118 7),Z1864,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z513,Z3924,Z513,Z513⟩,(R (R Z1347 u59 59) u155 155),(R u100 Z2048 100),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z723 71),Z4001,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,Z2252,Z2835⟩,⟨⟨(R u84 Z933 84),Z4093,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u1 Z1647 1),Z2386,(R u125 Z3187 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3315 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),Z4126,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1727,(R Z2429 u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3663,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1186 u20 20),(R u6 Z1915 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z590,Z3949,Z590,Z590⟩,(R Z1401 u20 20),Z2128,Z2766⟩,⟨⟨Z781,(R Z4025 u76 76),Z781,Z781⟩,(R u63 Z1544 63),(R u125 Z2318 125),Z2889⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3376,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1048,Z4144,Z1048,Z1048⟩,(R u100 Z1778 100),Z2469⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3817,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1232 57),(R u70 Z1951 70),(R (R Z2673 u20 20) u36 36)⟩,⟨⟨(R u6 Z647 6),Z3967,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1451 u61 61) u157 157),(R Z2169 u122 122),Z2790⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4059,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1586 u127 127),Z2345,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3471,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1089 70),Z4165,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1840 100),(R u57 Z2502 57)⟩,⟨⟨(R Z469 u76 76),Z3910,(R Z469 u76 76),(R Z469 u76 76)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2004 71),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨Z682,Z3987,Z682,Z682⟩,Z1493,Z2224,(R u63 Z2811 63)⟩,⟨⟨Z896,Z4079,Z896,Z896⟩,Z1627,Z2372,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3546,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1132 u151 151),(R Z1875 u5 5),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z522 u76 76),Z3928,(R Z522 u76 76),(R Z522 u76 76)⟩,(R (R Z1370 u89 89) u123 123),Z2061,Z2729⟩,⟨⟨(R u71 Z730 71),Z4005,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1520,(R u100 Z2260 100),Z2844⟩,⟨⟨Z942,Z4097,Z942,Z942⟩,(R u1 Z1656 1),(R u63 Z2390 63),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1003 84),Z4130,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1736,(R Z2434 u127 127)⟩,⟨⟨(R u1 Z373 1),Z3689,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1198,(R u6 Z1923 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3953,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u84 Z1406 84),(R (R Z2140 u58 58) u170 170),Z2771⟩,⟨⟨Z792,(R Z4029 u76 76),Z792,Z792⟩,(R u63 Z1553 63),Z2331,Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1056 u69 69),Z4149,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1789,Z2475⟩,⟨⟨Z431,Z3868,Z431,Z431⟩,Z1269,(R u7 Z1965 7),(R u84 Z2677 84)⟩,⟨⟨(R u6 Z653 6),Z3971,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1475 u89 89),(R (R Z2193 u59 59) u171 171),Z2794⟩,⟨⟨(R Z866 u20 20),Z4064,(R Z866 u20 20),(R Z866 u20 20)⟩,(R (R Z1610 u64 64) u160 160),Z2356,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3491,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1099 70),(R u100 Z1847 100),Z2541⟩,⟨⟨Z477,Z3914,Z477,Z477⟩,(R (R Z1318 u89 89) u122 122),Z2025,(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨(R u7 Z694 7),Z3993,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1499,Z2230,(R u63 Z2817 63)⟩,⟨⟨Z916,Z4083,Z916,Z916⟩,Z1634,Z2378,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3559,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),Z1883,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z533,Z3932,Z533,Z533⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2074 57),Z2753⟩,⟨⟨Z745,Z4009,Z745,Z745⟩,Z1526,(R Z2272 u76 76),(R Z2856 u127 127)⟩,⟨⟨(R u84 Z980 84),Z4113,(R u84 Z980 84),(R u84 Z980 84)⟩,(R u65 Z1673 65),Z2395,Z3303⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3327,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1019,Z4135,Z1019,Z1019⟩,Z1760,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u1 Z382 1),Z3703,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u84 Z1207 84),(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨Z613,Z3959,Z613,Z613⟩,Z1414,Z2154,Z2781⟩,⟨⟨(R u1 Z804 1),Z4050,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1565,Z2335,Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3390,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1065 6),Z4154,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1828 100),Z2485⟩,⟨⟨Z440,Z3900,Z440,Z440⟩,Z1275,(R u71 Z1988 71),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z667 70),Z3975,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1484,Z2203,Z2801⟩,⟨⟨(R u84 Z875 84),Z4069,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1615,Z2360,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3500,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,(R u100 Z1851 100),Z2553⟩,⟨⟨Z484,Z3920,Z484,Z484⟩,Z1322,Z2040,Z2706⟩,⟨⟨(R u71 Z714 71),Z3997,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1509,Z2239,(R u63 Z2821 63)⟩,⟨⟨(R u84 Z926 84),Z4087,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1638,Z2382,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3613,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),Z1892,Z2594⟩,⟨⟨Z540,Z3936,Z540,Z540⟩,Z1379,(R u57 Z2081 57),Z2757⟩,⟨⟨Z752,(R Z4016 u76 76),Z752,Z752⟩,Z1532,Z2285,Z2875⟩,⟨⟨(R u84 Z984 84),Z4117,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1701,(R u63 Z2401 63),Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3312 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z991 84),Z4123,(R u84 Z991 84),(R u84 Z991 84)⟩,(R u100 Z1721 100),Z2415⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3644,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1172,Z1905,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z552 u140 140),(R Z3944 u76 76),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1388,Z2121,Z2762⟩,⟨⟨Z763,(R Z4022 u76 76),Z763,Z763⟩,Z1540,(R (R Z2301 u61 61) u173 173),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3372,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1035,Z4141,Z1035,Z1035⟩,(R u100 Z1774 100),Z2463⟩,⟨⟨(R u65 Z396 65),Z3794,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1226 57),(R u70 Z1947 70),Z2652⟩,⟨⟨(R u6 Z641 6),Z3964,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1434,(R (R Z2166 u105 105) u122 122),Z2786⟩,⟨⟨(R u65 Z821 65),Z4056,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1583 u127 127),Z2341,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3441,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1074 6),Z4160,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1837 100),(R u57 Z2496 57)⟩,⟨⟨Z457,Z3907,Z457,Z457⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z2000 71),(R u84 Z2686 84)⟩,⟨⟨(R u70 Z676 70),Z3984,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,(R Z2221 u123 123),Z2807⟩,⟨⟨(R u84 Z884 84),Z4074,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1623,Z2368,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3521,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1122 7),Z1866,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z516,Z3925,Z516,Z516⟩,(R (R Z1348 u59 59) u155 155),(R u100 Z2049 100),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z726 71),Z4002,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1514,(R u100 Z2254 100),Z2836⟩,⟨⟨Z935,Z4094,Z935,Z935⟩,(R u1 Z1650 1),Z2387,(R u125 Z3192 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1000 84),Z4127,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u100 Z1730 100),(R Z2431 u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3665,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1193,(R u6 Z1918 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z596,Z3950,Z596,Z596⟩,Z1402,Z2130,Z2767⟩,⟨⟨(R Z786 u76 76),(R Z4026 u76 76),(R Z786 u76 76),(R Z786 u76 76)⟩,(R u63 Z1547 63),(R Z2324 u105 105),Z2893⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3378,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1051 u69 69),Z4145,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1780 100),Z2470⟩,⟨⟨Z421,Z3823,Z421,Z421⟩,(R u57 Z1234 57),Z1952,Z2674⟩,⟨⟨(R u6 Z648 6),Z3968,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1452 u61 61) u157 157),Z2170,Z2791⟩,⟨⟨Z845,Z4060,Z845,Z845⟩,Z1587,Z2346,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3472,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1093 70),(R u100 Z1841 100),(R u57 Z2503 57)⟩,⟨⟨(R Z473 u76 76),Z3911,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1307,Z2005,(R u100 Z2690 100)⟩,⟨⟨Z686,Z3988,Z686,Z686⟩,Z1494,Z2226,Z2813⟩,⟨⟨Z898,Z4080,Z898,Z898⟩,Z1628,Z2374,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3547,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),Z1879,Z2583⟩,⟨⟨Z528,Z3929,Z528,Z528⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2067 57),Z2730⟩,⟨⟨(R u71 Z732 71),Z4006,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1522,Z2261,Z2845⟩,⟨⟨Z950,Z4098,Z950,Z950⟩,(R u1 Z1658 1),(R u63 Z2392 63),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z4132,Z1004,Z1004⟩,Z1744,Z2435⟩,⟨⟨(R u1 Z376 1),Z3690,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u84 Z1200 84),(R u6 Z1924 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z607,Z3954,Z607,Z607⟩,Z1408,(R (R Z2141 u58 58) u170 170),Z2776⟩,⟨⟨(R u1 Z795 1),(R Z4030 u76 76),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1561,Z2332,Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3385,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1057,Z4150,Z1057,Z1057⟩,Z1798,Z2482⟩,⟨⟨Z433,Z3896,Z433,Z433⟩,Z1271,(R u7 Z1967 7),Z2678⟩,⟨⟨(R Z656 u142 142),Z3972,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1481,(R (R Z2194 u59 59) u171 171),Z2796⟩,⟨⟨(R Z868 u20 20),Z4066,(R Z868 u20 20),(R Z868 u20 20)⟩,(R (R Z1611 u64 64) u160 160),Z2357,Z3095⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u100 Z1848 100),Z2542⟩,⟨⟨Z478,Z3917,Z478,Z478⟩,(R (R Z1319 u89 89) u122 122),(R Z2033 u36 36),Z2700⟩,⟨⟨(R u7 Z697 7),Z3994,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,Z2233,Z2818⟩,⟨⟨(R Z919 u20 20),Z4084,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1635,Z2379,Z3158⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3582,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),Z1884,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z534,Z3933,Z534,Z534⟩,Z1375,(R u57 Z2076 57),Z2754⟩,⟨⟨Z746,Z4010,Z746,Z746⟩,Z1529,Z2276,(R Z2858 u127 127)⟩,⟨⟨(R u84 Z981 84),Z4114,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u65 Z1679 65),(R u63 Z2396 63),Z3304⟩⟩⟩,⟨⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z1022,Z4136,Z1022,Z1022⟩,Z1763,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u1 Z383 1),Z3746,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1213,(R u70 Z1940 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z619,Z3960,Z619,Z619⟩,(R u84 Z1416 84),Z2156,Z2782⟩,⟨⟨(R u1 Z806 1),Z4052,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1566,Z2336,Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3412,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1067 6),Z4155,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1829 100),Z2486⟩,⟨⟨Z442,Z3901,Z442,Z442⟩,Z1277,(R u71 Z1993 71),(R u84 Z2682 84)⟩,⟨⟨(R u70 Z668 70),Z3976,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1485,Z2214,Z2802⟩,⟨⟨Z876,Z4070,Z876,Z876⟩,Z1616,Z2361,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3501,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,Z1852,Z2554⟩,⟨⟨Z490,Z3921,Z490,Z490⟩,(R (R Z1344 u59 59) u155 155),(R u100 Z2042 100),Z2707⟩,⟨⟨(R u71 Z717 71),Z3998,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1510,Z2242,(R u63 Z2823 63)⟩,⟨⟨(R u84 Z928 84),Z4088,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1639,Z2383,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z315,Z3632,Z315,Z315⟩,(R u71 Z1155 71),(R Z1900 u69 69),Z2598⟩,⟨⟨Z543,Z3940,Z543,Z543⟩,Z1381,(R u57 Z2083 57),Z2758⟩,⟨⟨Z755,(R Z4017 u76 76),Z755,Z755⟩,Z1534,Z2294,Z2878⟩,⟨⟨(R u84 Z985 84),Z4118,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1710,Z2409,Z3308⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473924 ok2473924)
