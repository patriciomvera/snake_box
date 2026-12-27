import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (lf 97318457409704) (lf 1513254010252525640) (lf 68726792478821)) (node (node (lf 101715094446217) (lf 1572928) (lf 101715094446217) (lf 101715094446217)) (lf 105016045559987) (lf 9150593986187843240136) (lf 136904835801273)) (node (node (lf 106113677910169) (lf 139654889193596) (lf 106113677910169) (lf 106113677910169)) (lf 1144019871287591070) (lf 123710025195735) (lf 3219847)) (node (lf 128105521160329) (lf 128106595147973) (lf 1892455) (lf 3350935))) (node (node (node (lf 13691617436) (lf 1245208) (lf 13691617436) (lf 13691617436)) (lf 846777897163571364) (lf 1531274456545656852) (lf 9298226494919463764140)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026797) (lf 120410684874907) (lf 13946306041454304903226)) (node (lf 1400999) (lf 141300197744817) (lf 8265145767599913156766) (lf 3293453)) (node (lf 15772016811) (lf 8560262138234951729288) (lf 9076870068535266394310) (lf 3490133))) (node (node (node (lf 10182981046451145187346) (lf 139649252048936) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 4362543129) (lf 188022797295686) (lf 1144045712696983758)) (node (node (lf 12684861595) (lf 128657491050586) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 53332555767837) (lf 141304358953183)) (node (lf 15369412773) (lf 55530236715075) (lf 141302345474265) (lf 3490073)) (node (lf 11879686309) (lf 7315628109) (lf 66527500509225) (lf 3514795))) (node (node (node (lf 14362542231) (lf 117660227125306) (lf 14362542231) (lf 14362542231)) (lf 101716973658265) (lf 136903762043093) (lf 17114783959)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 4362592303) (lf 139103053717709) (lf 141304359002305)) (node (lf 126455515512999) (lf 47833655337027) (lf 1876069) (lf 3391797)) (node (lf 16040468655) (lf 6375989319) (lf 1117020815994978472) (lf 3342703)))) (node (node (node (node (lf 145138219417609) (lf 3359103) (lf 145138219417609) (lf 145138219417609)) (lf 12550840499) (lf 114912791199944) (lf 13429788191944845393964)) (node (node (lf 119307817394313) (lf 116561655005256) (lf 119307817394313) (lf 119307817394313)) (lf 103916399583387) (lf 9150593986187708924056) (lf 1121531562716496056)) (node (lf 123705863938201) (lf 35738356260897) (lf 123710025162959) (lf 3416479)) (node (lf 8560118005452542083208) (lf 128107668906183) (lf 1612349146718330918) (lf 3522881))) (node (node (node (lf 1695919) (lf 98967321215016) (lf 1695919) (lf 1695919)) (lf 846777897163456660) (lf 121510599237829) (lf 61030076833839)) (node (node (lf 102265185861787) (lf 138552693194836) (lf 102265185861787) (lf 102265185861787)) (lf 35738221977645) (lf 990912328639266970) (lf 141304224653501)) (node (lf 1859755) (lf 106115557105825) (lf 53332555735073) (lf 3244303)) (node (lf 1417261) (lf 120410416455883) (lf 9076870068535266164902) (lf 3424599))) (node (node (node (lf 117110136348821) (lf 117659824472116) (lf 117110136348821) (lf 117110136348821)) (lf 8120639513) (lf 135804653084887) (lf 1144045712428351662)) (node (node (lf 14832378013) (lf 139652607492186) (lf 14832378013) (lf 14832378013)) (lf 139101174472885) (lf 139103322218715) (lf 141304358756543)) (node (lf 125906229502117) (lf 55531042086981) (lf 9445746397716005191888) (lf 3277083)) (node (lf 15906218149) (lf 15906480331) (lf 136904835915977) (lf 3457381))) (node (node (node (lf 10330428900450345598984) (lf 126456320278586) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136902151184553) (lf 119311441666201) (lf 25233924200)) (node (node (lf 12819095703) (lf 136354877866086) (lf 12819095703) (lf 12819095703)) (lf 8523341883) (lf 9298154428528259072156) (lf 141304224751841)) (node (lf 89464347826477860678582280) (lf 118211393167559) (lf 13134568226422339960868) (lf 3522869)) (node (lf 12819226791) (lf 14027448519) (lf 131407546245323) (lf 3408249)))) (node (node (node (node (lf 11275534473) (lf 98966247473176) (lf 11275534473) (lf 11275534473)) (lf 33538661720085) (lf 14698586323) (lf 139104127639757)) (node (node (lf 7969822190145161576596) (lf 128656283091016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 102816351084699) (lf 122610379350219) (lf 1024091)) (node (lf 1008894837821505688) (lf 11806208975238511067168) (lf 140202833862815) (lf 3547567)) (node (lf 1342130966160048171) (lf 128107132035269) (lf 131407277777123) (lf 3457353))) (node (node (node (lf 1234000593027235859) (lf 116559507521576) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 170428060712982) (lf 990910679573217476) (lf 13503584176538449985582)) (node (node (lf 2214830107) (lf 125358687682646) (lf 2214830107) (lf 2214830107)) (lf 95509714816837451367415836) (lf 53332555817037) (lf 140754468831420)) (node (lf 55528894308389) (lf 9445602264933595545760) (lf 12986944728738600452128) (lf 3522835)) (node (lf 7315267629) (lf 128656686547147) (lf 57731273498697) (lf 3391835))) (node (node (node (lf 1237015) (lf 128654940913716) (lf 1237015) (lf 1237015)) (lf 31339638497305) (lf 9076798002144061571270) (lf 1859795)) (node (node (lf 8117414157133615939732) (lf 1835104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971869) (lf 121510733455517) (lf 140203773386943)) (node (lf 56628003282983) (lf 125908377215173) (lf 9445746397715736690848) (lf 3178789)) (node (lf 3288719403) (lf 14832738501) (lf 136904835899561) (lf 3408231))) (node (node (node (lf 101715094462613) (lf 138550948364346) (lf 101715094462613) (lf 101715094462613)) (lf 1116998273120764072) (lf 123709622493337) (lf 206716307046456)) (node (node (lf 1318945) (lf 136355146301546) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 69825498701915) (lf 1157564759124410592)) (node (lf 128104984289447) (lf 117661570236615) (lf 125909316706469) (lf 3473719)) (node (lf 1450033) (lf 14966972619) (lf 131407411962059) (lf 3506553)))) (node (node (node (node (lf 147339658756124) (lf 123155503644696) (lf 147339658756124) (lf 147339658756124)) (lf 11363464596172608667668) (lf 51132995510293) (lf 1135037413930598604)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 846779546229620890) (lf 121510733373595) (lf 1040443)) (node (lf 1368229) (lf 106115691389105) (lf 140202699612367) (lf 3178765)) (node (lf 12550774955) (lf 128107668971721) (lf 135805324288167) (lf 3375445))) (node (node (node (lf 46732801122323) (lf 128654135607336) (lf 46732801122323) (lf 46732801122323)) (lf 3825639465) (lf 990909030104334484) (lf 140203773485263)) (node (node (lf 6241361941) (lf 136353804124246) (lf 6241361941) (lf 6241361941)) (lf 139101174472891) (lf 68725718605909) (lf 2089087)) (node (lf 12148088997) (lf 4765294659) (lf 141302345490649) (lf 3326229)) (node (lf 11879686315) (lf 6241787981) (lf 57731273269289) (lf 3375457))) (node (node (node (lf 5838725143) (lf 139650057355316) (lf 5838725143) (lf 5838725143)) (lf 66524816023577) (lf 9076798002144061472918) (lf 17114800375)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (lf 9298023808194401632412) (lf 139103322218709) (lf 1153061708313116862)) (node (lf 11745435815) (lf 125358554284229) (lf 1876195) (lf 3522857)) (node (lf 7449600047) (lf 1695823) (lf 1117020816129425576) (lf 3391851))) (node (node (node (lf 119307280507017) (lf 123158187999296) (lf 119307280507017) (lf 119307280507017)) (lf 1531963) (lf 136904298930377) (lf 136905775456441)) (node (node (lf 53330676293661) (lf 2064508) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866527) (lf 53332690001951) (lf 1157563659344150720)) (node (lf 128104984289445) (lf 126458200178887) (lf 1062977070778040516) (lf 3440955)) (node (lf 97318524526761) (lf 16040845519) (lf 1071986469458493610) (lf 3219847))))) (node (node (node (node (node (lf 17314627602) (lf 3441021) (lf 17314627602) (lf 17314627602)) (lf 105564995961004) (lf 114912858317001) (lf 59930565189709)) (node (node (lf 119307280490633) (lf 136352327729216) (lf 119307280490633) (lf 119307280490633)) (lf 105016045559979) (lf 8265118743802991411352) (lf 1153058410315186392)) (node (lf 123705863954585) (lf 1144019321196232862) (lf 123710025195727) (lf 3227907)) (node (lf 6789194545579406164104) (lf 110514274869385) (lf 57731273252903) (lf 3375425))) (node (node (node (lf 148439304618014) (lf 136349643374616) (lf 148439304618014) (lf 148439304618014)) (lf 846777897163571348) (lf 119311307530389) (lf 1135037413527748780)) (node (node (lf 120407194837147) (lf 128657088397396) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311931) (lf 999920078253867210) (lf 2072701)) (node (lf 1466535) (lf 141300197744801) (lf 9371954918371161129118) (lf 3326221)) (node (lf 129205167055019) (lf 8560262142083443769480) (lf 9076870068535266394278) (lf 3539285))) (node (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 8120705081) (lf 188022797295638) (lf 1144045712696983726)) (node (node (lf 14832345243) (lf 1785946) (lf 14832345243) (lf 14832345243)) (lf 139100906021021) (lf 105181121531399715726917660) (lf 141304358953151)) (node (lf 99517413531813) (lf 46734412128323) (lf 141302345474257) (lf 3522841)) (node (lf 12685025453) (lf 14027432139) (lf 136904835916005) (lf 3375461))) (node (node (node (lf 14362591383) (lf 119859250413626) (lf 14362591383) (lf 14362591383)) (lf 136901614280873) (lf 119311441764505) (lf 16577781975)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (lf 4362592287) (lf 139103053717661) (lf 141304358969569)) (node (lf 1384489) (lf 56630687899719) (lf 1603340847951945796) (lf 3424565)) (node (lf 11745452199) (lf 7449731143) (lf 1925227) (lf 3482023)))) (node (node (node (node (lf 145140366901257) (lf 3383707) (lf 145140366901257) (lf 145140366901257)) (lf 1482931) (lf 123159329751244) (lf 139104127639781)) (node (node (lf 119309428072601) (lf 123158724870216) (lf 119309428072601) (lf 119309428072601)) (lf 105015911276715) (lf 1794139) (lf 1153058409375531192)) (node (lf 123708011454621) (lf 35738356162593) (lf 140202833862871) (lf 3449251)) (node (lf 8560118009301034123400) (lf 119310502125705) (lf 1612345848116068390) (lf 3547567))) (node (node (node (lf 13825851550) (lf 102265856147496) (lf 13825851550) (lf 13825851550)) (lf 4228177943) (lf 121510599237781) (lf 69826438291535)) (node (node (lf 119857371906203) (lf 139652204838996) (lf 119857371906203) (lf 119857371906203)) (lf 35738221977629) (lf 999919527894007962) (lf 141304224522429)) (node (lf 1017911383730471076) (lf 141300197728417) (lf 1585320401457348688) (lf 3260687)) (node (lf 3288703019) (lf 129207314784459) (lf 9076870067985174806694) (lf 3473751))) (node (node (node (lf 98966516727957) (lf 123157382692916) (lf 98966516727957) (lf 98966516727957)) (lf 35737953542185) (lf 122609976631495) (lf 2023651)) (node (node (lf 12684861589) (lf 125359358771296) (lf 12684861589) (lf 12684861589)) (lf 139101174472877) (lf 123709890977949) (lf 140204310388959)) (node (lf 1026919682631073957) (lf 11953940561512800755778) (lf 8302034753247350751392) (lf 3326235)) (node (lf 15906349229) (lf 14027432133) (lf 136904835915945) (lf 3506533))) (node (node (node (lf 10330428900450345582600) (lf 128655343566906) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136902151184537) (lf 136903762043033) (lf 206716307046456)) (node (node (lf 14966579351) (lf 138553901154406) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 9298167940976408625308) (lf 141304224751809)) (node (lf 89464347826477860678565896) (lf 127007486189767) (lf 128108474425541) (lf 3359031)) (node (lf 16040452263) (lf 14966989007) (lf 131407546245291) (lf 3424633)))) (node (node (node (node (lf 13423018121) (lf 102264782405656) (lf 13423018121) (lf 13423018121)) (lf 1387141674337476644) (lf 14698602707) (lf 139104127639725)) (node (node (lf 7969822186296669536392) (lf 1638472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855787295844221098) (lf 122610379350171) (lf 1024059)) (node (lf 1008911880453079196) (lf 11806208974138999439392) (lf 122610245099727) (lf 3383707)) (node (lf 11745468587) (lf 128107668906181) (lf 135805726957799) (lf 3178833))) (node (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 1396149973103722518) (lf 8117540287063797563540) (lf 140203773485287)) (node (node (lf 2214830101) (lf 126458199326806) (lf 2214830101) (lf 2214830101)) (lf 106115557187765) (lf 68725987057755) (lf 140754468700348)) (node (lf 55528894341157) (lf 9445602264933595480224) (lf 1585320401457250336) (lf 3195157)) (node (lf 4094009381) (lf 128657491869899) (lf 57731273498665) (lf 3342685))) (node (node (node (lf 5838675991) (lf 1474612) (lf 5838675991) (lf 5838675991)) (lf 66524279119913) (lf 8191327264458147414166) (lf 1859763)) (node (node (lf 1302559) (lf 136354475212896) (lf 1302559) (lf 1302559)) (lf 7084401006900703232156) (lf 139103053766861) (lf 1153061708850118878)) (node (lf 6912548903) (lf 125908377247941) (lf 9445746396616225063072) (lf 3227941)) (node (lf 7449485359) (lf 15906480325) (lf 128108474212521) (lf 3424615))) (node (node (node (lf 119307280507029) (lf 139650460008506) (lf 119307280507029) (lf 119307280507029)) (lf 1116998273120764056) (lf 136903762026697) (lf 141303956300009)) (node (node (lf 53328528793625) (lf 138554169589866) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117039) (lf 53332690034719) (lf 1157564759124410560)) (node (lf 101716168335497) (lf 126457663258823) (lf 130307766132933) (lf 3506487)) (node (lf 35737416622121) (lf 16040714443) (lf 131407411765419) (lf 3539321)))) (node (node (node (node (lf 1417373) (lf 125354526933016) (lf 1417373) (lf 1417373)) (lf 103916265447589) (lf 186923151433796) (lf 1135037413930598572)) (node (node (lf 10404224882845128286226) (lf 119860995244116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855786745484361882) (lf 122610245066955) (lf 876635)) (node (lf 1400997) (lf 106115691389089) (lf 140202699612319) (lf 3195149)) (node (lf 15772000427) (lf 8560262142083443769540) (lf 128108608413863) (lf 3391829))) (node (node (node (lf 46732801155093) (lf 1376296) (lf 46732801155093) (lf 46732801155093)) (lf 3825639449) (lf 990910679573102740) (lf 140203773485231)) (node (node (lf 6241624093) (lf 138552827412566) (lf 6241624093) (lf 6241624093)) (lf 103916399665325) (lf 51133398294557) (lf 8523735103)) (node (lf 15369314469) (lf 1450199766641705027) (lf 123710025179297) (lf 3162391)) (node (lf 11611234469) (lf 7315529805) (lf 66527500738633) (lf 3408225))) (node (node (node (lf 10256777031044749778962) (lf 105565599039546) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 106115288703145) (lf 9076798001593970114710) (lf 16712130791)) (node (node (lf 10805829787) (lf 128658162139236) (lf 10805829787) (lf 10805829787)) (lf 9298023808193998979228) (lf 123709890928797) (lf 1148553160883421374)) (node (lf 15503532199) (lf 125358554316997) (lf 15772475619) (lf 3162411)) (node (lf 11879702699) (lf 5436465223) (lf 1049465172316979368) (lf 3342701))) (node (node (node (lf 119309428007063) (lf 125357211287616) (lf 119309428007063) (lf 119309428007063)) (lf 4228358203) (lf 123709622395033) (lf 141303956185305)) (node (node (lf 53330676293657) (lf 2080894) (lf 53330676293657) (lf 53330676293657)) (lf 864796144299262110) (lf 52232909938767) (lf 3162371)) (node (lf 128105521160357) (lf 1646665) (lf 1062977070778040484) (lf 3178813)) (node (lf 106114751783085) (lf 8781650092566125297862) (lf 1062978719843958954) (lf 3277179))))) (node (node (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (lf 105564995961000) (lf 123709085573321) (lf 59930565189677)) (node (node (lf 119309428007061) (lf 138551351017536) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559963) (lf 9150562459341049888920) (lf 1153058410315186360)) (node (lf 123708011454623) (lf 1581121) (lf 140202833862875) (lf 3260675)) (node (lf 8560118009301034123428) (lf 119311039013063) (lf 61029808136231) (lf 3408193))) (node (node (node (lf 1433759) (lf 138548666662936) (lf 1433759) (lf 1433759)) (lf 828761849185206420) (lf 121510330785989) (lf 1957999)) (node (node (lf 120409073885339) (lf 1736788) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504349) (lf 999920078253867162) (lf 1711436585126035516)) (node (lf 1859751) (lf 106115557171361) (lf 9371954918370892693662) (lf 3162383)) (node (lf 15772115115) (lf 8560262142083443753096) (lf 8781695141208057757862) (lf 3359063))) (node (node (node (lf 117108525703317) (lf 105565196386356) (lf 117108525703317) (lf 117108525703317)) (lf 3825541145) (lf 188022327394326) (lf 1076488969238724782)) (node (node (lf 10805813397) (lf 136354072559706) (lf 10805813397) (lf 10805813397)) (lf 106115557138605) (lf 123709890978005) (lf 141304358887647)) (node (lf 125905692598437) (lf 55531042021443) (lf 141302345441441) (lf 3195163)) (node (lf 15906250925) (lf 13758980293) (lf 128108608659657) (lf 3391845))) (node (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 123709622509769) (lf 1144050661371723990)) (node (node (lf 12819095707) (lf 128658296356966) (lf 12819095707) (lf 12819095707)) (lf 8523358271) (lf 8265136760400524181660) (lf 141304358969537)) (node (lf 89464347826477860678582308) (lf 56630687883331) (lf 1603340847951945764) (lf 3473717)) (node (lf 12819226795) (lf 7449862223) (lf 7449960523) (lf 3252619)))) (node (node (node (node (lf 145140367032329) (lf 3441023) (lf 145140367032329) (lf 145140367032329)) (lf 1532083) (lf 123159329751240) (lf 130307900350669)) (node (node (lf 6789122479188201341064) (lf 125357748158536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015911276699) (lf 12765570287955624935450) (lf 1040509)) (node (lf 123708011454617) (lf 11806208975238779568176) (lf 123710025162911) (lf 3482023)) (node (lf 8560118009301034107016) (lf 128106595147913) (lf 13208364209916567142438) (lf 3391811))) (node (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 170428463513638) (lf 119311307415701) (lf 69826438291503)) (node (node (lf 119859250954395) (lf 119861129461846) (lf 119859250954395) (lf 119859250954395)) (lf 68723839311925) (lf 1810525) (lf 139104127525053)) (node (lf 1351717) (lf 7121298999747529801888) (lf 12986944728738600452128) (lf 3293455)) (node (lf 3288703013) (lf 129207314800843) (lf 1908841) (lf 3490135))) (node (node (node (lf 116558702772373) (lf 125356405981236) (lf 116558702772373) (lf 116558702772373)) (lf 35737953542169) (lf 135804653068487) (lf 2023635)) (node (node (lf 14832345237) (lf 126458870415456) (lf 14832345237) (lf 14832345237)) (lf 139101174472861) (lf 121510733455565) (lf 140204310388927)) (node (lf 1368103) (lf 117111747322053) (lf 9445746397716005191840) (lf 3211553)) (node (lf 8707709976289488486564) (lf 14832771277) (lf 128108608430249) (lf 3539301))) (node (node (node (lf 88520954929301) (lf 1523770) (lf 88520954929301) (lf 88520954929301)) (lf 136901614182553) (lf 123709622493385) (lf 25233924152)) (node (node (lf 14966841503) (lf 139653412798566) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 1826911) (lf 141304224555201)) (node (lf 128104447402149) (lf 127008023060679) (lf 128108474425509) (lf 3408183)) (node (lf 16040583343) (lf 16040730831) (lf 130307900334283) (lf 3449251)))) (node (node (node (node (lf 13423149193) (lf 105563317338136) (lf 13423149193) (lf 13423149193)) (lf 1387141674337476628) (lf 119861130461395) (lf 139104127590605)) (node (node (lf 7969822190145161576584) (lf 138551887888456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855787295844221082) (lf 121510733439179) (lf 1040491)) (node (lf 1008911880453079192) (lf 106115691421881) (lf 140202699612375) (lf 3211529)) (node (lf 102816082665643) (lf 119310502109321) (lf 131407277777095) (lf 3211601))) (node (node (node (lf 29138736029715) (lf 125355600674856) (lf 29138736029715) (lf 29138736029715)) (lf 1515577) (lf 990910679573217428) (lf 131407411994831)) (node (node (lf 6241394717) (lf 128657222615126) (lf 6241394717) (lf 6241394717)) (lf 106115557187757) (lf 53332555816989) (lf 139104060407996)) (node (lf 1315106069726691365) (lf 9445602264933327044768) (lf 1585320401323032608) (lf 3227925)) (node (lf 7315234853) (lf 1679437) (lf 66527500755017) (lf 3318163))) (node (node (node (lf 47830836371475) (lf 136351522422836) (lf 47830836371475) (lf 47830836371475)) (lf 66524279119897) (lf 9076798002144061571222) (lf 1728691)) (node (node (lf 2214846487) (lf 138553498501216) (lf 2214846487) (lf 2214846487)) (lf 9298023808194401697964) (lf 139103053766813) (lf 1153061708850118846)) (node (lf 6912598055) (lf 116561924391109) (lf 15504023779) (lf 3309863)) (node (lf 4228243495) (lf 15906611405) (lf 136904835670185) (lf 3457383))) (node (node (node (lf 88520954929289) (lf 116561118134336) (lf 88520954929289) (lf 88520954929289)) (lf 1116994424494424216) (lf 119311307448473) (lf 141303956299993)) (node (node (lf 53330676293663) (lf 139653681234026) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117023) (lf 53332690001999) (lf 1157564759124213952)) (node (lf 128105521160359) (lf 126458200129735) (lf 128108474179749) (lf 3522871)) (node (lf 35737416605737) (lf 14966972615) (lf 1071986469458690250) (lf 3187075)))) (node (node (node (node (lf 1679517) (lf 126454038577176) (lf 1679517) (lf 1679517)) (lf 103916265447573) (lf 186923151433748) (lf 1067481769849749676)) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 122610245066907) (lf 876603)) (node (lf 1466533) (lf 141300197744825) (lf 140202699579599) (lf 3244301)) (node (lf 129205167038635) (lf 7969930299079227113608) (lf 135805726941383) (lf 3424597))) (node (node (node (lf 46732801187861) (lf 136350717116456) (lf 46732801187861) (lf 46732801187861)) (lf 8120639541) (lf 1761367) (lf 140203773452495)) (node (node (lf 10805813403) (lf 139652339056726) (lf 10805813403) (lf 10805813403)) (lf 103916399665309) (lf 53332555767885) (lf 1720444884026638398)) (node (lf 12148121765) (lf 1613893) (lf 123710025113761) (lf 3375385)) (node (lf 12684992683) (lf 6241755205) (lf 66527500738601) (lf 3440993))) (node (node (node (lf 118208171548823) (lf 109963645616186) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703129) (lf 123709622509781) (lf 16712130775)) (node (node (lf 10805829783) (lf 1867876) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 139103322218701) (lf 141304359002361)) (node (lf 127005338443943) (lf 1026937276964864197) (lf 1892579) (lf 3178801)) (node (lf 11879702695) (lf 6376005711) (lf 9150634525732254580904) (lf 3285391))) (node (node (node (lf 88520954912905) (lf 126456722931776) (lf 88520954912905) (lf 88520954912905)) (lf 4228341787) (lf 136904298930329) (lf 141303956185273)) (node (node (lf 10625612834976808796184) (lf 138555109113976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1144019871287689390) (lf 69825364451415) (lf 3187075)) (node (lf 101716705222793) (lf 12101532526851584983048) (lf 1044961022799544484) (lf 3277117)) (node (lf 106114751783081) (lf 1712209) (lf 1071985919098699946) (lf 3309947))))) (node (node (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (lf 105564995944616) (lf 123709085556937) (lf 13429720636300764741676)) (node (node (lf 101715631349897) (lf 139650862661696) (lf 101715631349897) (lf 101715631349897)) (lf 103916399648923) (lf 9150593986187843141784) (lf 1153058410315055288)) (node (lf 106113677893785) (lf 35738356260913) (lf 123710025195679) (lf 3350935)) (node (lf 8560081976655523119240) (lf 114912455614601) (lf 1612349146718330950) (lf 3440961))) (node (node (node (lf 1695903) (lf 139648178307096) (lf 1695903) (lf 1695903)) (lf 846776247694688404) (lf 121510330785941) (lf 69826438324327)) (node (node (lf 120409073901723) (lf 136353669906516) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860085) (lf 999920078253801626) (lf 141304224653533)) (node (lf 1466539) (lf 141300197728441) (lf 1843297) (lf 3211535)) (node (lf 1053944579064430763) (lf 1663051) (lf 9076843046387410583718) (lf 3408215))) (node (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 8120639529) (lf 1540282755446259734) (lf 1144045712696787118)) (node (node (lf 12684894365) (lf 138553095848026) (lf 12684894365) (lf 12684894365)) (lf 106115557138589) (lf 123709890977997) (lf 141304358887615)) (node (lf 125906229469349) (lf 55531042054213) (lf 141302345375905) (lf 3244315)) (node (lf 12684992677) (lf 14832738507) (lf 128108608659625) (lf 3424613))) (node (node (node (lf 10330428900450345598996) (lf 125356808634426) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115288604825) (lf 136903762043081) (lf 2039929)) (node (node (lf 14966579355) (lf 1884262) (lf 14966579355) (lf 14966579355)) (lf 69823350956079) (lf 9298167940976811278492) (lf 141304358772929)) (node (lf 89464347826474012186542088) (lf 56630687948871) (lf 1603338648727093284) (lf 3506485)) (node (lf 16040452267) (lf 14027448523) (lf 13355938164705535279146) (lf 3375481)))) (node (node (node (node (lf 110512261243017) (lf 92369177608216) (lf 110512261243017) (lf 110512261243017)) (lf 1482805) (lf 14430150867) (lf 130307900350637)) (node (node (lf 7969714099905612644488) (lf 126457259802696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 122610379350227) (lf 1024107)) (node (lf 864779649745649816) (lf 11806208975238779568160) (lf 140202833862863) (lf 3514795)) (node (lf 1400875) (lf 119311039013061) (lf 1612349146650951718) (lf 3342661))) (node (node (node (lf 1812111379) (lf 109962437656616) (lf 1812111379) (lf 1812111379)) (lf 170428463513622) (lf 121510330671253) (lf 13503516619794991923246)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 95509714830349899919622172) (lf 53332555817045) (lf 140754468831452)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 1585320401457348640) (lf 3326223)) (node (lf 4094042157) (lf 119860593524939) (lf 66527500755045) (lf 3539287))) (node (node (node (lf 116560313417877) (lf 126455917625396) (lf 116560313417877) (lf 116560313417877)) (lf 66524816023605) (lf 122609976533143) (lf 2023603)) (node (node (lf 14832607389) (lf 128657893703776) (lf 14832607389) (lf 14832607389)) (lf 139100905971885) (lf 139103053766869) (lf 140204310257855)) (node (lf 3154452519) (lf 125907840344261) (lf 9445746397716005126304) (lf 3277089)) (node (lf 1433647) (lf 15906513101) (lf 136904835899593) (lf 3359079))) (node (node (node (lf 84122774184073) (lf 136351925076026) (lf 84122774184073) (lf 84122774184073)) (lf 864792845361676440) (lf 136904298930389) (lf 206716307046456)) (node (node (lf 8191210140627843104918) (lf 1917034) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 53332690034775) (lf 141303956119745)) (node (lf 101716705222823) (lf 127008023109831) (lf 130307497681093) (lf 3424567)) (node (lf 8781505959783715651750) (lf 13893198023) (lf 130307900137643) (lf 3473785)))) (node (node (node (node (lf 630829) (lf 119856968712216) (lf 630829) (lf 630829)) (lf 1387139475112755220) (lf 1744981) (lf 139104127590573)) (node (node (lf 7969822190145161560200) (lf 139651399532616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844155546) (lf 121510733439131) (lf 1040475)) (node (lf 1008911880453062808) (lf 141300197744829) (lf 122610245099679) (lf 3227913)) (node (lf 129204361732267) (lf 128106595131529) (lf 131407277777063) (lf 3342673))) (node (node (node (lf 46731190509587) (lf 126455112319016) (lf 46731190509587) (lf 46731190509587)) (lf 4362543157) (lf 972894631594852500) (lf 131407411994799)) (node (node (lf 4093878293) (lf 1753174) (lf 4093878293) (lf 4093878293)) (lf 106115557187741) (lf 51133398294605) (lf 1153060608667254972)) (node (lf 11611218085) (lf 9445602263833815416992) (lf 141302345490653) (lf 3277077)) (node (lf 7315365933) (lf 5436448837) (lf 66527500754985) (lf 3342687))) (node (node (node (lf 5838659603) (lf 138550545711156) (lf 5838659603) (lf 5838659603)) (lf 66524816023593) (lf 9076770979996205891734) (lf 135255098540210)) (node (node (lf 4228112407) (lf 139653010145376) (lf 4228112407) (lf 4228112407)) (lf 9298023808194401697948) (lf 123709890928845) (lf 1153061708849987774)) (node (lf 1324114368627277863) (lf 125358017413317) (lf 15772459235) (lf 3457321)) (node (lf 7449468967) (lf 8707854109071898132676) (lf 1117020816129425608) (lf 3539303))) (node (node (node (lf 119307817394327) (lf 117660629778496) (lf 119307817394327) (lf 119307817394327)) (lf 1116998273120665752) (lf 136903762026649) (lf 136905775456473)) (node (node (lf 53328528777241) (lf 2031736) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866543) (lf 69825498701911) (lf 1157564758855778496)) (node (lf 128104447402121) (lf 1035945575865450695) (lf 130307497435301) (lf 3391803)) (node (lf 1369121227842879528) (lf 16040714439) (lf 1071986469458690218) (lf 3195259)))) (node (node (node (node (lf 1679533) (lf 128653061865496) (lf 1679533) (lf 1679533)) (lf 103915996881045) (lf 186922681532436) (lf 1135037413930401964)) (node (node (lf 10404369013426501156891) (lf 125358553464916) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738222026805) (lf 122610245001371) (lf 745531)) (node (lf 1859749) (lf 106115691323553) (lf 140202699579551) (lf 3260685)) (node (lf 12550791339) (lf 8560226109437932765320) (lf 131407143297191) (lf 3473749))) (node (node (node (lf 10182836931263069331474) (lf 138549740404776) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4362543145) (lf 52232641372183) (lf 140203773452463)) (node (node (lf 10537361557) (lf 123159932829786) (lf 10537361557) (lf 10537361557)) (lf 139100906021045) (lf 68725987057749) (lf 141304358953199)) (node (lf 15369347237) (lf 46734143692867) (lf 141302345490593) (lf 3424537)) (node (lf 15906218155) (lf 7315497029) (lf 57731139051561) (lf 3490145))) (node (node (node (lf 10604445847) (lf 116560715481146) (lf 10604445847) (lf 10604445847)) (lf 136902151184565) (lf 119311441764553) (lf 17114783975)) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (lf 4362592315) (lf 139103322218653) (lf 141304359002337)) (node (lf 15503581351) (lf 1630279) (lf 1925347) (lf 3375413)) (node (lf 12819243183) (lf 7449747535) (lf 1117020816129196200) (lf 3309935))) (node (node (node (lf 119307817394325) (lf 128655746220096) (lf 119307817394325) (lf 119307817394325)) (lf 11584834534455803985946) (lf 136903761928345) (lf 141303956054201)) (node (node (lf 10625756950164884652056) (lf 139654620758136) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1144019871287689374) (lf 105785658228184424664121374) (lf 3195139)) (node (lf 128105521225897) (lf 12101532530700077006856) (lf 1062975421309026468) (lf 3309885)) (node (lf 106114751766697) (lf 53331750395977) (lf 1941613) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a961b18aa38b62278e2c389e30ac529ae36d86d305e21be2097c12f10170aa410947a58f4a202c5354aa188361f242b34a9f8dba19643694a9d892a195a3cec7ed0f390a4614886568f8f1fb43e3473f8fda1cfa54dc6e50d0d2a6613786889237117c48d4a9785ba29da524c62714951dd63c58774933f267c5244a9586be014422d4a9388c6017a548c20b0cad2a3e16e822e9237198c48d4a8d86c62a2e22085870faa1eaa4c8c37907451f3e4c887ce951319a44f8841a950f198422849a9881e11423d0c7a113520852542c6610da51c3e387841a9507014c1208a5305ca1dcc1174a81845e258411647298e52008a53fc99f0cd129f634083348f8313bc52947bf8f821efa48dc40f123529ee106865694f306941494a7780a208ba53ac1a50bed1ee629789e50f7129ce32485f494df00cc5374a7184e2011c13b4a6f867a10da536c1310ac929ae3f3866894d3157c2fa4a678bfe158a532c03b042d1dbe3f6876e94c720343e9c7ed0fa529860988213134a262a52fc03b0cdf28943374a5d8ab617d23d6c2590cd91dce3d687c10ee525061b183470882250420d4a5b944a19b23ccc03b0f3129564f287e68f33107452a87988e271c4c3d2844294af295c10a4a59823e195a52bc9e50ebd295638987a514a7014c22149f98b7627e44c540f381e614ca528c9f90ac9293e4b28564949b1324359499b876212aa3c4c66113351c4638887889497054c2c44915922a1f1a524c5af0cd1291e121866e948b16b4334434186820d841be4a4380a6290616f822e947f01341134a3d8982107251dc1530b15180e30183490ac51dae02682288e7b1dac405873c9473196432b4a378dba1aba37fc7f90dfd1c6e38d8022946b014c2224a338076107a518c29f061d28be127829f042528b609685ff0ac91c6638c8018945709543364a298076107237ec5bb068e158a37dc6fd0df5289e1b18440944b1fc44d7841c944700ec10a4a21868e158c3e4841a9383104c4e042d7878a0d6a16ac2d700360b5250fc411094926ce16689b2943b0f3c1e585789437057c2d14a199432137430a86ae943326fc35786b109be26ca50bc96f075d285636986d705ea260a310c3d50042137c3104a1387a20d52508c3d106b5281650288dc941b282430a86171419283e2aa857c941b24f40108a0b859a1aca504c6af0d620b2c49e4a0784a2001c0354a05912616fc41d493d89aa24f2501c267021a0252500c2c9044527fe1b585a093fb050411249fb849e19b24fcc9650cd11f8e0ac81888f231f8c3c8470d86fa1e4438687ef0cd127de277852e93eb0d4421d49f3829a08b24f8c9a70fd11c3e3d0866b0e1e1fc24f7c1c7004127b62aa8351028215f24f5c2650d0d27a6132868493cf1c4c3d284408f531fb43d449e590161e924f1c98d0f85278616786b093bf0d8c2c349dd8822195a397c20905660882383c0230e0e1cba4e6c41313991e6e3cd88010f75276e15f86b493b30b2435947598e221d624ebc3510af1275628e89d38c7a1b4a4e8c1e900551e163b087848ef71dec15749cf84be1a1a3b0c8010ec1273628084548f8b20043e247418f821d024e5c65d130d1fae1a684308f071dac40587828e171c2c3f549c98fd61fb43c349c784120a523a2c7f90e89271615f82949387087c2bf47578e1a1d5a4e0c513075a12aa4dfc617004126e633089b88fff20043ff49bd84be1a124ddc9230ebd26e6207845d0a1611524dbc51708b526d620884c509491da638887688e131d8438487e90cd926ce1658020936319bc3f488010ec2085a4d7c70f0f4126b620f87c98f921f8c3cf49ab8f4226a63e08766934f20043cd49a592aa1d924d1c7e71013202c40449a1841608824cfc587131a1f9a4cec9650cdd266e28a845a93331b8435749978b861a0a4cac60b0d61264e239868287cb0d9c22083e50b0d13ee27d83670881264638987e70cdd263e337896392c61d824c6c80b0f9d262e1a3856693131964371847d0d0d25be1e3896e930f103c2308454930b15f42bd83d306a9260e1fb8976930318fc1fb802a92ff06942fe497d82b6172c2d3497b825a089a4bcc65b0cad25de0f6802a92eb0f240df802092e7067c14d4971879212a24b7c3c90d5d25b632a8287094925ae0ca829692d30be417b802a92cf156432b49658f8a258e40087e892c3016402b895e8ee31dc43eac7e30fa9257e0aa89199232000a4aec12d0afd256e33082f90a3e1b6a4acc29501da12924abc2ef0529255638687c892a7014c1174951868e106a4a7c153045925064a087a4929b0f542fa494b8bd61b1435849498a36251e28c802a928b1c243b082149287197c2ad865692831c4c3cc493f82aa245a494c003026624a249ec4d3004124ee161892092730b0c1608020926f083414c49358bee17f40e5893387920082498c1e9025524be0528920925b0eac01047278c7618e4015471b8e4e1c0600c87010e351bee37d80029257000c494c0190df61fd438c4927845a24963f3892390161daa490c6130c22008248fc3ad0a32128a48ec20905660a5248dc36d08a1246601186ff0ff21c9a48bc7270045245638588029227090c440491182720892487c047086d2436440890b848619b2484c905120e091c12181471059241e11a8221120b08f41218844920723dc46e85af11cd) (q (ReplayFast.packedGroup 6 0x10e25ebc7170e392f5604c84aa86c30d842204bd386a22f46207845f08612f3e20884cf08691f7623f87dc979b15ec2bf85cf06a91e16126878495af11ac56b4bcb8bea1a9c25147f58cb61fd25e4c3e908151d3e3a784a2978f15fc5e2c11b0bf52f0e14f8b148e9f039c25440fd81fa1c7c3a743b98a660ee42974bc1817e012a5dfc60b0d692ef6305857e977716dc0a98bb9924e19aa5dbc2a301f60c3a259c4bf09652ed620784369767032404b47098e1208525d8c02d08852ebe2ab857e975b0d442184bab807210725d1c7251746245a5d4c69910b10b3626786b308220b345624ba78cb616aa37fc6b30d62185c49e40378e4a245c5ba8a5b08360d241a28719006e1bfa5d2c34715112e8e38c83430dfd2e8627b8442973f1a644804a0796ea28a23b3c7670e8226bc3b287910076001c1a38951140e14a41bf4b9d8aae15ea5cdc725122e1ca4381871916ea0d0a5ccc69911f52e5e5c3892114111e1614f8784971311fc5c44b958f4210725c9c46906da115a5c8c1d303ae05925c7c66d0fd2269c3928729122e1c645ba83430e062e3601c8a5a86870d0c20d4b8b868e15a25c4c5cf0d052e1e26a8a0a8f0b00ec58a878504292e162af819b0bed2e0e07a830e854b0a945c0c03d04292df62ab860f0afd263e4c78212859b0b345be89b2958b1acc3578ac509492de649086b0958f133c35986af039610445638b790c16185401080c1019612a421c8b7f87e22c6a5bcc4cf0d661abc0e58411158e2de4065802116fb25bc5bdcb2f09512de620884cf086a10e42398b7787a60d5a3c9c79308012d3625b8b4c96eb130425e8700937726ec3f243ff897a0ffa5b9c4af12a1182630480190fb52dc6230865d0d052dbe0988a6f8f8a1d842b38a6f042d2db60a8891896d712c41ffc3ff0a552da633488f6942f182c50b8b6795821aba50bc6170aae1ac40de85f70bf60fcc50b49e793ce1f9a5b2c03b095e10725b1c36311252d86135868a96bf0fdc1b84b5d8cb62d725acca53104d1f7e23b8b588c5f1f7c3174b5d8b921a0a5adcb5509c6138449089b30d612d66135868696af196436b4b558d5e1acc5a9c2cd12412d462ff86ae969f12f45a6c34908352d2e5a58257049e20a25a5c82d04a62112456c247047a20a23f2c29f0fc913f634c869710c513c65a584f1117e13f445744f189e213dc4564b4b91ae22f427788c896930fac1fa83a2968f069430d4b458886014c40f4b4380920b1c1114b418492091c4074b3f81c2044259ec3530afd2cee0f381eb02552ce60af85aa966f1a4c347886a966b0fac2064b3387ea0de2598c6910d1e2302596cb2d11ea18044714b2f81ce02a2596c56311c52cae3008562965323bc30088dc9477210451d88ec964f157c5484b258d261a344394b23869a0e72590c20b0cae047c1104b1f8416088a58bc23f0482203a553c0a90951286621b80cd08611fde26687f692fb1a4434988629003168c2d583890bc11ff600e80a88ff717d43da86228ff3046c2bf47f7892213443da80208feb11cc2e486888fcb092c09882128fbb173c34447b58bea06fc2fe47b18f060c323c6c5b3154d1e2e3768a188f03196c4be477783b62c5a00cc78100311ce63c087388e971e043a540238f6a008a38fc7dd0e3d1c163ee870480071f7400147038fca1c0a3a9c7e50ea51cd63f287348e2f1f9438b472b8ff21caa399c7f90e651d6e3fa875a8e771fd439d433b90020cea3a1c8010f611cc6400877680631e2c018472d8f161d0a350c7fb0d411cae3fb86a08e471ff4350433b8f1a0cea018c7310061008e39680228e3f1cac01140198e46006238ec71d00311c1638f801880071c1400147038e06000a4bfc55f12fd29862df8a60944316c45104a5f84aa297a577c26d15dd261e2e2898695cb09b457249c584122712536c5b314d925f62ae897c85ff197417f4af18dd62bc258ec25f0e5d2b5612d8ad496370f141d84b198ba21a2258bc1b904052c5607d824d061d2c4e06784eb003e0b6a588c00f01292c3e1d685fa961b0ae45264b0b86de16aa584c3ad0be92c1e1d6855b0c6a17d2582c23b12a52c0e00780968fdb0d7c2d347638fda1d8a3ecc8010fb12c0632f86d495ff196436a4afd833a0a4a392c72500452bee2c2822c95f307640eb822c8e4300643da8720896712cc44d47738cb21a12223c053047608c43b984468dff1bfc0014af783460a4a57ac13b0af92bce14e829295e30ae43584aef8baa11fc3454aed8baa1a12575c0bf009d2ba6007808c95cf048c090829295cb003c23f809495c706ec14947138e2619a2570c14d04612b7e203854a95bb1a5c44d4adb8c9a114a56cc20905252b5e32e868895ab051c3974ad38d1a22a2568c5150db52b3e2098656959b036c05e8110820b041405380ee9597174434247138e261f9a30dc29b0526030449a46198c32007c30d4ac9803a006c30e4ac78822133c3598a1f158b128c0e580c112de00824c3c55506d6169a17fc0e901da261a17ec2ff004a0bf2561c66d12c6084a560c4e309c2008255fc4dd09be008255ec4f50a660f6c2204abb803a007c1694ab9844a0884065804c956f08fc55ac2df04592ace34f88c0956304ec2bd4aaf818202a2556c7a108352aae0e182d2954f04c45538a6c95530ec425347258fea1c92553c9a50425) (ReplayFast.packedGroup 6 0x224a687c19f05250f9e1e184ab0946030c1e684ea87870f9c1e1840a9a1b0b5c25584a301860f442754c65807609346324d0b831e17f2684c51d1a0f18e43694d058c761b52681c1ed0c89019e11b8053007603ec4a9873d00cd25164a289529a030de467fc3a107460f2c1ad4cfd81d2260a67dc00f03191d9e007818a8c8707ac01546078422181a2dfc2510b7d0c2e302830a8b5302fc01045a58b521692320c6410052190a2dfc5bf0ecd001e11f800694af08ec52b4c69849631a2097c24b025d275633089d49727198c5c94b398aba2ce267cc55f1941318e32c8c6298f718cc63d4be788ba2f9a67bc65911f533d61f783728adf15bc5bb4cf387420fa41d249ff93fe00aa678c4bf0e1d33be4808ba1117533b6033872d0f4526ae096833d097e26ac6734ceb85721aca674c0330445339e11b821299cb2c6c2514ce3849e0ab45614ce18442089c132804c99bf05041104cdd8476299266dc04719b309841124cd784b6088266ac65f0cad1f7e09186568efb196437287de85631df41584cd388ea10d2668c047044d1e262098788999f269c20d4ccd84c211d40238b02976f0b7c5db4ccb8dc22762664c6e105f5331e08d8c3b841a0a4a1dfc3bf187533160968a5099871f142b14cc186ae10ea4e7c7df139e012a10cc761043132fe1a48a88997b0f041dd853499771c540054c49829604aa5fac24d1891095e12b8bf4949f08fc2d981530b121dd63eb8775149d32e612182328f6f0c04090829a89ff1c1c3db84fe97df09545f741b183620c3265bc6df0d6532d633489650acd18063008564946328c43344cb381662f865f08400996312fc5104caf8f8a1e9a656c1410af516a632585a893cf279c3364cab80c60252654c9e5144d329e0238434994b056c0c34ca3857e2b62621c65f1885181e34787ff134e12fc20d8bab007a181c3524ca1834a17ea64dc2250442032c64d4c9f8412088415ec2bb057a008264ec20b0ab20894110857b0afa032c1e98c9b83960082498c7070fc1186e2af85e9039224c430d4c9983460a4c0f685f6992f193c14a829b019e06f40104c95931a161a649c5590afd32461ea80cf0041323e16086b0991b248416886b2991710e42bb8226990f05742d147db8dc218fc17986d48c0f06d449483bf00321f6c3034c178822305c50f479b807a321c3cd841c991308dc1164c8781f213042974a078196012a4a7c94f116501ae1c98a12801b00ec07d8c6f00d6281c38a800c990b033c0618296925724ac20e4c8388ea012a640c1c304051c2e12c870a98ff03141994c7d819204424c7c23d131d31ee2ad865f0b5531e633185aa98ef13dc2954c758dbe1aba639c2ad0d4924a61a4834512510f8622283e108852e460a88b910b112d563768b5498e304c410b49f180a6019a20fc9f1083d26b601d89ac984b156c31b8c24988718cc36a49ad868e26b46214c6f855204cc10c4c6d89de1102635c2dd0dad31a614f878c98cf1bb45264c6581f6019a5a8c4ad16a1318e23786e30d0d3186277844298bf12fc20d4c5d8dd61a1262dc4a318b30fe42fa4c578c72146436d4bbd8aae2ef24a8c9a712a1315629a83dd0801314e15f822698a3198432b4c4f85ee0a4a5ebc2a9042606b60d6830c806300e40184bb588c62ed2004cbd7001131360f6830085c708dc1718059045d2e061558b80989719b44e4c9c9061d28c652a8a268ebb08dc16f8a3083ef1d740fb434180120d02624c2ad007612fc5ca4c4783ce0a6a3d0c03b0f4228a25a8cb510ac51d9e01d8766988b054c223c363088d310e09885bf1315310652a8444987f133c61ec411087130ee157877d8e0a1df261cc225062a089a61bc775046130d618d854c986719343694c3180b2110a617c51b094530b617882b9052502ee0f08200816b02ec18780b50166107205dc0bb016e1072615c46908a92fae086854d0a9e11ec5f54c298a0a1b5a613c6ed0d65202e099880a984b068c2fb4a4f85ca08b2129c5bd04a604c4527866a8f5b03b407382968e1703ec18787870e161eb2611c6ef139d1d9e0988767042d3086136868694af00ec52b8a52983f2ccc1ce40dd812e024c06e811297930e845e483a4983b1e6c2974c1b8b920dc260cc2f10dca1b5a4d5c9ab083524ae5d58133007a0d241a2892a982f0fc425447af822e043c29d80df0dad0c2e099856482d3183c306802080d3011c111400782a6014c1b185b9000e28d43d587af0eae1cb43ba816900d20c2c119491986ca0d9c48c4c15859e0b440104c138d621abc2bd80cf13dd304634d88f4981f0b041618ac100420f4c3574c0d958e133c35986af05820b0c1e9802098171a3c47a4c0980761e8420f4c078d222322602c22f128b25143b64c03910e0b7c4394c01852a06f414d4bff81b6152a5fec1470af52fc63288bf10ac52fee070810e8e5f09743974bf98c7a1b6a5fbc0e300bd075611781d5046100d601a821497eb16f43354bf3869a2f425f8c33d08612fbe01d8a2b17db258c10a4a23849a288a5f5c3e708112fa60e582d297cb0e041ab4a0b8822131421a49978cb6265a3c5c78b09be282a5aacb5509be2f924dfc615137d2f9e26c840f08692f965aa8b7905962afa5f1c4c90a0215325f0c0190f2d2f7e14e833097bb11b4262841117590c4607d831097b70f141ab4bd99782))) (q (q (ReplayFast.packedGroup 6 0xd441a9828f050a029466a85df025600840b881cc977334342ba85590a32083401480271bf2274c5dc85d302c204ac14784a7094a0fcc6194bb98aea1564178820d05ba16b41aa85df003a0f141e58cf90946129c209828f050a018c095814d02ea05dc110804f1772153c078885311f223dc48486690fe61c446de88809773120404988531772221445488bb11aa019c4124bb997721a3c4784bb984922ee26fcc5750ab21464178820d00520b742d686c70df21b0c32b84131bee0e4c1c885c50ba60d3c2a5816101e204ac141819900420314084822710a637e444288fd11d620fc1278bba9bf323dc5a5866b0fe21fcc3a087111b7a21d443b8815007627c26fbc5750ab208341aa83c50796129c1fd828f06ea37ce2cd812a9a1b14646868285094e305c16b4d0d8a320bc401382dd0b5a37cc4e985d90bae0e5c1c88df9072615246fb8d0c9bf314641068c1708220d3414780a5094600841f981370da6073432581710255343619e835b05ae343400e8cf90826044c0278063011e214c6fd88f9165237e26fdc76d0fd219a44118b05117137e63e2868f0ac6236a6fbc139041a0b5c68684a70ca20a3c11081750255274e32f89d29be714643638df31beb128c208835b06b20f2c1c083fa9be70eb46f8c8f91bdf1a3c4774ded875208346f584a5051e0a1405286b50de619cc2e785d50cae047c6d14deb88220d6c2e78d790de537a616180209bcf141c06f854a9bcb07b40fa854b0a92037c363802b0c820eb467c438f871e0f2c1aa4de3814a032c14c4d1f857a347a6f0c1e90601377e07180629633025c58c801482cf04c412581668f9f16bc3e7858882a30544314858898a708246294ddd8822305c58d84a88e1310e401987089bb7133c20886ff0d5e182c4df80c10196305c2548b1b08712b6e0108da115b5346609c8d189bb30f446d04dc588da37126ebc6330db537562aa85c7027626126e9cd7508c6329a6e8c1430451373e07c80fb00112ed60238bb49b9b16ac2d285550bc1372e2aa85c70b45372648d8dc78a3e14740154d7b8aaa35ea6e2c5550b8a28626e1c0a70055347622f8d1c9b83004c0c145378a7214dc2184dbf83fa060a6dec2ad061d36ee59f833283eb0fe4076897682d706b40fa816a9b7315742d54db78c6e18d40154db5818e043a6d9c6f90dad06260c581890382080a6d8c1c1040136be1f483709b5b18f431f802a9b57052464d857e9b530da422c4545802a024c04685450901369e0ee820081930f543758da706660cbc064826b004206fc14b8acd01b613240554da787aa071401080c31b4b083414a4c41988219a256dc0430445116656d84589b4700a4013802101560eb410286190399368616382c50041367e2578a5a925b24b42524d9d8822287c496c4a3014a24b24f4c9e913d611fc2ed44618cba11844d44afd85822bf265bc4d9196d092612482431029366e40f825910fd2fee2a98bfb0a91218e34e869b10c5366635886af09c230526cbc2c90c9e088435889d903920f5430e4d958dd62d6a6c9c13904412d7e2d18b5f0b4d3646008839c9b1f06840154d8d89b231d26c5c655027a0b3c1134d898242069c0148b3b0b56168c2e283709b0f19346c2c63f0da92cf66c282cf05a22cf26c2c655044e35fc2138d83937e1ad26c0c29901ca02aa6bfc6550092089a6bec2b7056a00826bdc5c513fd1096328857f06a610946bcc9390d6935de35986af058626fa59ec651004226fc59e4d75881e22da6b9c22114e2089a5fcc64d0ca218f436d83f50b55223e326850f17f106ce42788a1106e2074666888e836306dc0d841ad836606b26b8c199052535be11a8225115935b66b688350b6e23626b6c5af0b7a20da6b5c8d3095e23126b4c5af026615940db82129acf16bc2b14d6589a2133401049118caa24426b1c24d0069358660a86b11abf0724113412f825e1c026aecac10c3d2ff60a38bfd0afa0f4c64d4d5b91f60b944404d598c96193450c4b1f83960724114474d8086097458f47338e661d326abc5c9073e0e6c23f80109aab24842fb4d5388a2116c234805e9aa30b0c1608285004224f41d584a697230fcc20984ab0f12128c3bdc0c31a4d0c1e02f8455081e01320d7c2f70526079c36d41658472054c2d981310ace1f0c3e6898d12461d643b485890b1608b41188b9102ca084c10b83e301ae06bc18380b70e4a1dea6a7c435087211b41ab4d4d89ae136c0104a638d7a298c2c44d4b899a12a26a4c4f71505301e6a48c07120135263468697118d351e47c8d458d1a23ea6a1c209034a0a626a0c8fb0d2e230a69fc2df1a7b090c5404d3b90da34e634f88c29a6f134c26a8d35982a2de2646cc8d0d5d34ce3758b9694330d445d685790afa28641ea8d318392008254dc659153534be0a985b90b1534b61f783ae9a5704ec59d4d298c7e1b6a693c0e30151349609681cc9a4303b46904d238b8a168a690c0e50949347e05282989a3b0da42284d1b821a15420bec17d002134660ad818895470d1c55149e38c4e278a30dc3ab014a186c0104aa5868e2a9268bc3c707613456277852a948308dc5204d1381d20bea688c4ab0946030c0544cfd803613aa5dbc6d719fa1b4a45fc241176d12e62d888928967161c2d9883a870f12cc44e84b9117d0e0e1c1838707ad32c646888a51962) (ReplayFast.packedGroup 6 0x1ade076802b05ee0bb40cf89d109da33e410682dd0b5a38244ed804f1c6604ac096814b02f61adc031809311f6381c71c8a83910622e454188229c7309243354e078fd21f9c3e288090ace381c35e46b78826140425486f7050a1ada719c6510d6a0a142544e0999f2302a6fdc19f041a15742e6812b0296276c6054d0d99f2343425380a700560bdc6054de791f6308e34a88ee9817302c70441f583ea19442b5835b05ae00745bdcb7b094507d61418e3307220e041cb8393067a16b461185750b8a174c1a785cf03ea2c6c6fc802b1bce03b46fc802b01ca03a422c84a51bf60bf470d8a631c6f2c9434c88709bf719546fc802b01be03a416e82f502c204ac0cd85f3004230cc37c86b5182a0a740658853011e203e6fd89a70ec2203c4538a331045203e5a58bb9042a1fcc3888e29101e00ec5dd8830901f2eec4074e2590de217c5f788129bf307b40f285f683eb38bc6fc80ed03ea00ac4e885f503ca04ac32a820b0952030405e86b51c6e03b4179851504e232ac7124df9894e028c01589d103ca04ac32a84a298470a0c719838107260cf41ad82d71c620074717801f005602a40f684a70bea37e4254864d08262ce42928e390baa052c61182fc9c7338dc35a86af0dda176409c8aba9c6f2c94704ce09120138d665a88dc9bf302a425386c90a0a1abc09685ad1bf138ce1ac83550ab215d400e83c51c5f38bc718c0ed01ca129a717c02b13a202a40f284a90caa04aa713c13d00410c8605f80a88507009c141802906420c0a709cb9910d92a4e09c812a8643384c20882830052009c28c891f0946305c1d483ef07e602a400d80bf018202f40d383210e1b0e4c21a432188220cf41ab85590aea10d45498e150642196433d86d2864316b42ef8e270c9e048c36982fb06420c740c18005800a23dc4738893116e0d8c3864e278cae04ac361817502e20cdc17d4e158cbe1f7c2d54a9395261e22709c2830052009c19e85ad1c2615642ba8e1507520fbc1d683f307e22f341aa8393072e17142e983031c3a389a20fc41f0cd138b63c288a49c57024c04a80c5009d38a6466886910fa213c5e1881c8f0b21b4440885311a21e144104e2785f6018c0b08e270caa193c10584a50da62bac18e80931c49389e17d812b034e006c0de80a9094a30cc18e832319560884712c8f71c4719a4710c7e9134e387e45288531466208270ec413150d38561418029004e38541814e1b93661ad270cc3930702114270bca271169385670985750ab20a0c01480270a32384425180a90caa007400d835507020e442e285d307f618e40d38dbc9c270a0c014802706b60b5c00e80a91c220c0a6fecdfd113d384628c84a69c1f00a401383009657159c5958851026220e2706c8ad0cd538263468e0880d309740344e098d2a23ca188c87f119e0c4440f4b2d91fe240433489651659381e46d862711b12ee65a5867094c723fc48088ab1c12235a3cfc66911d10c6634a88da85070834014879f0506305c208828f12f20c642ac857513c717446de4319841a1e7c141841112f2305c14286b517720b7419e85ad063213b428983f119f2278c2ea8a6293c716b44f188f897d7098c6c949e3965223ec47388ef11ba22dc5b189e2863308343cf8283082225e460b8285014a0a3c5dc8029004e0b742d684a307520fbc1d68357004211841c983970baa10d418c811f027a195c025867306022fac18f8a629bff2384475883f02ca215a531c8fb11ce23bc41d862702a6298a6fbc901117613dc46a431f91f622dc27b88d0863300a401381cd040a0c6418f8b1d1956012a4bcc55d12f10a0e3cf8bb90b5a0a0c2e785c306aa37dc1e284ed0a2633e46f6c8b711f6239c4778b630c4e2a2a6f0c05310412d8e5b188e69b7b058409542838f3e2ee410682dd0b5a0d6c16b8359003e0f2c67c83810b92175470384ed1bfe19446a288f913b61ad40a582830256053447d88e711de189c5314c0b8d1a302a3cfcbb9041a009c3cf85590aea36f460b841106a20d4c1478285014a195c09580210b3237840e681ff0bbd36f65dc833d0b5a36f42818e031c1536f63cf8bb9067a16b46de8df707260e041c885c51c0e37b4705c8f9114a23dc4688e09897e2a22703ccf90c820fea6fbce070aea15645dc820d06aa37dc1e28cf9094e190414785970255381e2ba8559041a00a420986570946129433183a9051e0d54702c12b0ba605826f6c5490a960c8c6f64df591f22ca4129c83b11ba23dc12988528f3f1e7c60b82850d6a2ee46a3479f97720cf416b8cf91bea140c3cf8e038d6a1abc15c86f68f3f23e445285ad0f3e106c700c4bf11a137d619e8bb905ae37fc3288cf9041a16b42538df5051e19046d1c5971b4604aa6ffc4a9050a1ad46a34dfd897e232a6f2c221044e09840264da3825a237465a88f68f3f1e7c4aa868d16592ee610680290a3236f45dc86591b4615642e785750b86174432b8161082204ac1aa828f078a129a6d1c5191b7a2ee432c82f1041a379460b8411051e0a1405284a30cae0ea408f83570baa368a6f2c5191b7a2ee41068029067a16b41ad82d706b20f2c25184a71bea0e4c2e485d50ca20a3c6f28161025604b46fcc8f911ba229446884bf154136f668683a91af1343625382850d69277632f855d13b92ee61068d0d0ab215d45dc8c170822)) (q (ReplayFast.packedGroup 6 0x363a74bc4a70a96036c0544e958db63a342514e9396520cf416b84a30a0a23dc6fece670cd21fa43e288f90ac637f24d4c50113513a460fe832e9d1f38cc42946658a021992746c3f316353a2e172885a9d13157c6c785f68ed7157c3b54e8781462e140104e858946039c2544e83894a2e142d4425191a6229c25f82509d030c8411340e781ce0c8273fc8f50d1e2402492c92512a539e61c983910a91398e2518e6305ad273622e89cc9cef2f6c1ab83d1094539c62678a109cdb146c0154e6b9b4201a456683329ccb13145084e6389461c3472ac027163533c646f889f1bfa2a22313c8a319e2233a2c8c2df10f50bfe473889313be22da140c8e70c4e23ba0fac50307f501ae03582ff03ea0f4472a85910ad615d42e185d1179a10446b2828109d5164672a81f507a201ac17f835b06ae35942e4859105ee0be45874e5583ea0f4403582ff1caa15ac2ba85d1179a10442678d6518160a0617b82f10cb2081414086569cab07d41e8806b05fe09e4256833d0b5a0d6c1ab842f099e35942ea85c91652060460582f11bfe3954429868f18e621fa72fc1e503be073272ec5930cad30e6331845094ef06742fd45918abe13aa214c66314f501ae0fa842900d6133c6a343118abe29ea0c0c13d09ed01ae0fa84291aca133c21784d1098a01ac17f83d105ba0bdc17882f9022616442ba835109ee30e458785ad11ee19a43f383111246004c0c08853012238cc53b43118fce1fcc491871111f2214c719822f045a01440a6808f04e6060c0f8868f062130e6214859106a215d42b582ff05e20bdc0fa8d65082230e42ef4e4f80be11522c8c1f50852131417f82f71aca133c217841107a20cf472781370bb2164472dc20d19a9393e17c82f105ee16b427b8e4e8b23192c2ec8591129229aa727cb0f1c3b214c7198d1b998623c434788fc99872ca447c866b0d1e1fa466188da987308141408cd48d9b145470e44f78412393a275cdf9033a17dc2fd83ad0c91111e074802a885307d4145c5ad1cd50a06145828103990bfe0fa83d11cc615ac2ba8e6d1bf213ac03586cd0b8617442e78bcd002a1044262842f05fa0c0c07480df05fe30e40478b9910ca20ac439884310ba21a4430881302a613dc223406b885201aa366c4eb03ea39943664d139cb623f25cfc693173d30e6593864f18711b36256833d0b5a39c2275ce6d1cc615ac2ba81f507a21b342758e6117992c5e34988f88d9b124436885f489d739b473185750ad607d41e884ad067a16b427584cb098a13240108a1300d60e5c1c885c50ba61b3424a876b833617ea366c0211bf20b74366876b01d2037c17a8271012a2c5c72e8251132b1a4c737476b9bf22c3a366c6cd05f6346c6d0831b0ed51b3606f8b270d861542275c1f51cda39dc731856b1bf213ac2088351085e10a42678d650d9a26542ef8d1305ea2c3a689c2dd05f6344c72f80df011e060404849958ad6197c58389430c66390c09185aa8d9b07d473684eb1aca104459386cd170913ae7368e630ad637e42ba81f507a2284c03583970ba6265427584950bea18e473c8e7d85ea00aa275cdf907a239e417a8e6909d6030c25583ad005539e616e827105f6344c06f80951c59265673c8b270caa125473985f50bf613ac01086c7037a265273dc247177539e632786c31ce634dc2754e779cda398c2b58df903ea104c3308e770852359422a80e9161d39de509806b0702387273ac6eb14192ab626580208a27144c015425190de215415388a7107a208c42a803b04a22ab2739c0cd019e089a736c1f51cae398c2ba856b03ea16b47364e71929e2e64737ca8910bd0c6e18d831d0aa139b61e88bcd1cd712b419e8e679cce23da734c6e11419399e54488a49a371b9c68d4a5f914a208452f88529ccb133c71b4b0f833600ac2af8b0e9cc707d45088e61899e390272fce5f10e2235444288fd10ae209414f870a9cbf1a4c432885b102621bc42182ad0e150a8e15382a310892c5e5a58b171105397647588fd177620fa72dc69310dd396634988669caf133c59b4e5590061f1c729c56311b939463e58955135e1fbc334841b114d393e15e82268e1b104425184a517b60c843864e4d91f619ac3f487610d3208544214e379c6e21cc349890094d307b4534446b88b611442358bf6986b0c7461a4e4b878a0d524a7c86f0d3223fa419c94f106539264308a531025391e34c886c9c8b1a5443f4e4387020dc2720c8f91c7f1a4c4364e3d84c2088a70bc8911c2e2392719c905046e220a339c6730cad38be71786990d2a21aa717c8730d3a23d26dcc6631b711ade34e88f286bb0e441e5835c85b3007400f82d885070e041ac41f5850607d471d802b1c661adc14181f51c7600ac17b8ddd050a1ad460546b7850607d471d802b03ca07b435b85590aea17dc58d8ddd1c5e030435a8e3c988b214c473883b1126208462288b69c7b00ac0f2855903da17dc59bcb3711f138ee07680e5143d1ade35b8e338abe37e235bc02503ea10446ee80a906420074386835683eb0a0c0fa86b70ab215d44b48e070056029c07684a716360eac0d283550bee17143244e07841a07a46fdc19f0255343617c802a8d6f07d41068283067a0d6c16b8359003a007c67c8393072e3434076802b13a2067c17b8dfb0d6e175460589db1c663122594cb2911f1) (ReplayFast.packedGroup 6 0x263c4294a35875a140c251490d8bee190c0954005800a23a643682d98d3a23ba128c4a50952146458d400584a20014357891f05b2146c75d42d984a2247c10e80050d6a0a743578c751cd215ac03585ad094a375c25180c1078a349c0108c15037a02a46aa80db0c4a1afc16c83730f1223dc482867105ff1fbc3ea82fe901f16241f2815500450b6619e85ad07260e5c1a885d31c322bac429808f1c4a294c4074251843a001435786b51cd215d4035833d0b5a193432a84110826094416c8aaf0ef213b428c86c51c861d9447483550bbe2aec47b890d0fce2794640841f00663364724869d168a22d2474c33d0b5a0e4c1cb85d3069e305447b8bb90fd2269c03182711c56387a3bcc6db1d1a129a16cc64d043a15d42b5806b18ae0a8c2fa849b0db50a8e5f6802a84a3087400284130822195432686b51cd215d4035833d0b5a146c6c486db1bae0a8c1aa85df157623dc48687e713ca0b641288cd885b322dc4108b6314690a8e01286550aea15ac6174005843a15d42b5806b0ef2009428d8d891bae001432686550822104c36b86db0c4a23a43738c2f043a15d42b585ad06aa177c725801d05b217ec2538de5031e026447b890d0fde1f5415188eb1176277c44a42a38fd21cc44368a53054609fa617c5d3069e36f42f9819b094e2656051802091d30cf42d6899511f11636349886084a300cc0b8c41f1149001603587790a3608746c48dd7004a15d42b585ad185e12941e280db1d0e18942f980050c9e198435f812b1b7a05340ba81710ba60cd447b88f9121a1fbc3ea869310ba21a443083630b1900163bc851b094a028c61783c5004201ac10e8d891d0e17cc31280e301b6375c01385750ad60cf42d686570dae2c9c12883510bbe0dcc2048789000a1b9c2a582d508e207340f888e910e223f445d8885104a38e412482df124923a6474886f1172220c42a882305460b7c71987b112a523a633487ef0faa1a4c42e886913be2182002c6f9000a3a72128c33d0b5a392c0278393072e0e442e9808f0a96352c1288e0d0fd2269c4748e83054e219462f885e9d07211c62f884a91d31a4c4744d898a36009401385750ad62c6c251864d0caa104420986db0c8a17142cb83550256007c6c44e6394a621b2726c271011920ce430887705be20ca6d1c0bd01511de603587790c9a2cdc62b8ea49903228444c8a2711112fb632a8b3a8ef32cdc48f877917da1b2c7444c7f819631fa5f6c91f17da1afc7444779966e247c6408ebb0ef1352e47e88a910ae209401d841e8ef3247c03587790db5320648f806b17ff1de436a499591ee229446884bf132922be45784bf11312fb648f806b0db21de631d802a8a7f3ac4015421d9c8239c429f84110d5e1ad41ad835906ba0b5c14e801d07260e5c10e8e970ef21bdc16483270656013c04b8b9911d338944214779843a0094720853f0ca2104416b88e90bf6046c090818f1ce20d6c1ac83970d6a0a74141841300d616b428d81e31332129c2ec8abb190202640c1823504c22fb443788b91106208c16f827f12a61dbc3bc4bed90da2d6633487e90e6209fc529c2df110102e620f80b9151123a629f841106b6087432a864d0ca238bc012801f034e009c035833d0b5a146c36d8da30c89087629f841106b6007416b86511c8239c410e85f51d6617ea10ece410a7e104416b8e7106b6007405484a7043a1414717421d9c5e390429f841105ae39c41ad801d0152129c2768359072e0e4c35a84131332044c55d88f711d2013410e8caa91d316b433487e713ca22dc2218051011e39245298eb68ecb2ce4015453f9c8239c429f80270e9e2c6c1d58bdb0d6a26cc1c983910d5e1d9437b850717fe12923b2ce411ce214fc3a782d717b60e4c5e78033004e2c6c1d586b5053a0e5c4d98c1517ca034c03585ad0a36078c36684a51d06036c0718bc10c4a214c04a8235150621bc47488b9110608543b2875f0faa248c2c4858714820554553c05712312a0e5f6866a8a7f390473885ad1cc62a9c756853f0d6a1abc386829d0a72140c50580331d0a032c1d58bdb004230541cb81c3038e06f454185d916b2157c6aa4b598c86060c11a8e4d129d2a0e7208e710a7e398c553870d0a063abc015453f9cc62a9c7568e411ce216b41ad835905ae00741c98397094612a47428d2709da14043578b550a7e023c47fcb59150623fa5accb590fce38e25acc9e51c921a645ac88bc954f398c7208e711a96175c1c98aa7069a2f3c357870d1c360c8437b8c171d771b147444aa79ce22a9a74cc2df10e936de43b8a531029352e7318e411ce201ac5838e991a9617843868393070236dc0f18524954f0d6c16b801d154d3ae652b88229d6f1a7440f4e639c2639047388e630a322c6c2548aaf0d693ad631f8b389d2f141c74b4eb38152363c1fc84a69d6317d40f385fa9d5f18dc7444ead9cca141473b84a3094a0e4c1c882d70a96036c3864eab8d3221a2754c19702b204aa753c853047a0852752c02b0c763a22751c8a910ae28cc4124ea1826e04aa74fc63b032e17da74ec1ff024e04dc09181cd064e060a74dc58911cd352e2e68e9917b60d5c73b8d4b003a2cba0f1c1e31baf197c6eb41e38ab62c1c621851b0d8a31ec2fb81e3005536de2ad86631872145c6db85f7024216aa74cc55b160e284416b85fb0e9e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ad415c829d01160d5400e804f0caa1934328806b0b5a177c70187791d92044c14d812b093a05340ba81770db6025c31288f70cd21fbc3ea88530b1222845f7881c82171044002834f1af2001403585ad069e042c19e8a630caa1934224849b093a33e414a8ec90535112632a864d0dae29ac37c8449094e02941c8c021056a35c2085c34f0ba619542ba856b0116001403585ad0bba042c28185071d61042e1c88655000a01ac2a585491bd60cac08584848bbb195432685050dae1b6c37386250892129c0528021033204ac0a688f7169619ac3f787d51d35112632a8e8d094206e60d2829a811700140358209011606e41e8842f1aca0af457184f68373022c2088005041206e4224842d0d0219dc52c8224889300140458411037208244bc81b9000a022c4ed8411089201ac21a88f31cee2f6c70484ed0822082432c8ead0cae276c2d68cf911f22ca446e8bf10f86164e4f2868f1c2d1126104856b0aea0d4c32b8679193d06e600289db011610440dc8393085a164c5ed8e770de61774104855d0892121c2f0813919b11e7e10482b300d1177610485dd19f204e42ee8cd9090e145460546f3811610440dc8393000a10b42c98e7717b61d3c28186f3147e1782379c08b000a06e41c9842d0bae164e2ba835309ed06e60458411086a0124379806b000a276c3cf81b90b262f6c104855d19f2335460541b9809208242b5857506a6171c66a8c9f057a008453886f10526271c0dc8e6a8f3f0014045841100d61e7a379c06b000a022c4478411086a1bcc4fe8bdb0bc239dc3a78503147f08242ae813902b637ea4fec411086a23ce02485938412164a447c4110f3f10d437980490412175c2c9c34d0b251bce024820906a6164e15e84859ae20082045c00500d6022c5088eb71425022e03580051d7a08244ed879f07260e3c1ac83550ad615d400e801f147e112447985c30b8e1204242820711be223c37982090116164c2a7408b80fe022c4fe488f911e3352479c005041201ac75e879f07260d642b5844906aa00742ba89db11e612042e8867719c233e432b8ec7181511262098449094523ce3cf839306b215d4002820911e61a0423e8ab891e701ac0028ebd0f3e0e4c1ac8575067a23ca4aac227010a0882479cea5090a08242d68ec10bbd201601581591bf51e7e002806b1d7a276c19e85ad11e60d6c00e879f19e233e4761829d165223742b18955100a394672888f89d8708241498e7982363382728c68f0d4a234425f88a28ef3029c28d877899e3276c10e8e088f3f00140358ebd13b63824479879f000a276c728835b003a0a0c0358ebd04120cf42d681e311ee2ca474986690ca233c43f48ec3147e1f1409685689ca323cc1ac879f06b6007c00e800513b601ac75e85ad11be39447658e7904120acc149811b147d39e62e682070de639e42c9c50304121574015815f033e07bc14d8593093a195a765c88f1d253946002806b1d7a33e247eccf10ace32d472888a711fa12fc4694cf199e223823cfc79f11e60d6c00e800513b601ac75e85ad0bb233e4605813904123a4c3268a3f1bca1be476486d7093a0a6a3cfc00500d63af44798359072e0d6c00f801d13b60d7419e85ad0bb21e7c70448df814e141c253479f93b6082428284a3094e152c2a4864d014e1b9c36d810f19f204e459482610c4a19445f68cd9040600cc0c1814d11be158c3e18955131a1fbc2c4879e91bf237c20f889e91e700140358ebd13b608242b5857511e6170c2e88bcd003a338470482090cb2195c67c8ec79d923b1c0954ec98512067c3bc8e111cd93b1e0b0812116760a6c24e86da91e700140358ebd13b623cc67c82091d7a15ac2e283550aea007451f8ec318153b1620985750ad6390c151453f8de615ac2a48d890a0614fc6054dfb9bf600aa151c64d05461d92761c65f19aa223c37c8b010dae361c31e8e6c911f197c282888f094e34a46e14a3f84120acc3978a3e9d6312744b9802a91e700144ed806b1d7a23cc7044ad58bea3ac432448f3800a01ac75e89db1d6e0d5400e83cb067a16b456a8cf911ee19a43f489a711e61a3c47c4ad580d63af42ef857504122b5419e85ad0a0a129c2a580a7021e3b0666c80331d7f05c447b4eb78aea08241a782bd1d6d3af610483c505ae0af42ba8eb78526271c27b81990b513a66433882b02ca21a2737cb63116d00160028e129c0310447428ddd163637b6013832094e73ac462d8a72906f129c2768dec800b390400286dd158e1abc35883d1142224f40e3856b17991f9646c883710fa1f944274c2985be21f2550c131154122be45788ba97772294210ce0111f1087632c86e318510016709821d000a39042678a130ba617142ba833d0b5a23dc734893d099e12b47578e6f0cd210845a58a89114220c474c8bba88430b3c75980330fd21f9c4d389230842228455b88309d67082c1134eaf951221d255bc153156d3ab633086cd15a20fdc1b944498892195a002c0051c253a96209850109453a762388ca69d2f02a425348f391e6233c62f88a28c4f189c4794e83847a214a66bcda119ad26de20989b69c9321c443284bf10bd3896071845a94c723e43468a629c331a6434688709b13141c25380db0a9d352e022843498b70eb462d4c8183f60732486cd8f121931661d68c58985f217c34988a8968b) (ReplayFast.packedGroup 6 0xd6400f83930baa0b6c54d8dff04d61a3c4288779114520d619e88370baa37bc6ff416582ca292c41a483786ae176c00f82db0efa07f41348dc0900b15ac32b4779916a295c40f4751872e302a379c397000e001403586b50de617741068d708de72dfc3a78c0b0a3219de1068d0f00550e5e0038005072e19dc25184a5125a25b405381c7075a157c4864677800a01ac33b4397800a01ac3204291852217ea06bc0d7000a01ac1cb867799f2199624f81b88c83083453c4627851217ea0dcc20d03710e5e06b8005000e24b40ce84a5014e128c1d6806b187625b40e3855f168e2cec015425182b207ba0b2c8eb1656236206bc25118161ad4002800700d6022c0b280d704a2189c5bf84a9014a175c3a78c0b058200841a682b905120a741cb83930c82176419e8e03009e13b42d685030a0200ac0ac8ddf03de05fc715810f0de5189e106833d0b5a189a128c005000e094405280a7041a035c0b2808b00d60cf42d685d90bae0e4c1cb83810d9a199427685190a0a00ac0cf8293053a19dc1608c2d0042044c1a6804f0de7377c4298e8f011e1bcc4538eb911711bce710866a8cef094405386650a3200ac0ac80a5067a3a4c1a68021026e07e40c182351a351996106833d0c4f17740cc829305820ad470e40d7800a001c2b5820d0cae059406b8c0b1c061ad416086650bbb128c25283c5014a00822e3c2e510fd035e00280070ad6083432b857502ca022c035833d0b5a094405380d70946146428286c11bf600ac35781590bbe0d4457588f711f235bc347862681af0944052856b041a15d42b085ad078a2c6c010802907b206a40cc81771b7a0a4c0a68163053a0ad447b89050cd61fbc3f387d51246214c118898f045a04d406b87510e4a0b840ec858910f90596002806b02ca2c1c242cc25071f08340d2835d80560a8e053829a85070b0435a416582ca001c002808b00d60a0c6ee80a7054612142e68e7706ba0e3a2ccc55d14f514fe1fa83f90b550d760ad855d041a140c015835d033e05e472e81ee890b08346ee80a50bc20d34010819905260b046fa42a38cbe3a5428a85191c8600ac31f876485070594003800501160d6c1ac82d70506007c2e6874f0946052c1518485093708341ae44858a060e3e7018c0a86bb15746fd815f00550a8e32f85190546194c72d42a38aba37ec2cb876482cb001c002856b0aea05946ee8353014a0084106865703c716640bbc199025505962e28005000e15ac2ba8e4b0952396c10686570b32351c35a82890255042e34688f8800f0014208800705ae33e400384110116042c1ac85d502da001413c833d02ee078c35188e705460c6434a885102ca20e2151c8e31082059442c41e3981605de0858411000e0d642ea839707260d6c00f801d02da1934002808b00d60cf43bc8a37043a052c208804f0caa193432885ad165205dc33e86e511ba044c2b1809705461f2a003c411021600142e78e4b19f2194408584110aea2f3400e841302da173c72585d10c9a001404585ad03c62bc435786dd0cf619f437488ef009e0d740898b190d2a23b44208897117a221c003882683c7194408584110aea2f3400e816d000a022c03581e318150d760538836854726bc70f41e38822013c2e78575082619543268651043a1de40bb867b0cfa1b940898b19116e173c2e888e7112620ec4408007104105ee156888082ef1b5c57f8519167619120b6c5c30b920d62085c0050822042c16b8cf902ee042c2ec800503c6104414182d706ba01ac0bd8e030c82237c0fa84490056046c0bc816d03dd05ee19e808b0c9a19540858177000a078c2ec86b505720a74208835b003a013c1ac839305ae194403585ad18ea3b243bc8113071e04ac096817b1606214c719898f05450e3e2ec85ad02ea2c0c4298e331c460a8e4538c091045078e0bb841102160d641cb839305ae0d74045800500d616b42ec8e0908220b5c67c864d08220d6c00f801d067a1de4208864d03c6112401485190dae23dc5948dfd0dce0b6c1018ae7030608d466141e388221954096811b11fa0a4c28282db0dce15220bbc41102160d6c00f828305ae0d741ac8005011617340a581e30d6a05dc1518e0286eb04c44c742a391be194415185030bb9078e085841101160d642e682d7000a33e46fa4177811610441ad801f06b217340a5828305ae001403581e302ed042e1ba849b000a104408583931c9615d40358cf902ee302a1bac0050aea042c1c98411071e392c209848111be104472583750009042e045810b093610442e283550796392c2e3857508260014035833d0b5a33e40bb848511be14fc76285030a9603c40868e23107a229c45c8855104608e4519803b00a633b2242c411090917762ee86550ca2129c1fd82891be5177632a86510b2e0fe40958289094d05de32a864d0ca21de40bb8ae717f237ea24dc0050d6a10442e283550796392c2ba86550ca201ac67c81771c06237c7628503094e0a24095859b0b2e07d20bbc6550c9a1944764829b025612742cb86da821715d408581770822392c00288df06aa0f2c1bac41306ea16b42ef844903ea189447b82ff85fe19a20bbc41102ee0cf4242c5ad1c1505de208810b06aa0f2c20983751c9615d4002817718ea237c2ef8cf90c8207d4224c6550ca220120bbc10b0aea1044725800519f2)) (q (ReplayFast.packedGroup 6 0x23dc6a384650bb216b447f82c904b6366c35a8cc51341366e12d82c9127a050c4d04cc58bfe33124bdc1ff1bf523fe6a388ff0dee34dc61148ff984611942d6897b0bb2175c6a38e9d0992366c00e8d710bfe3ac466285ad11fe13b41058175803a35c41688221044e05d405f84a70abe17bc0954eb1803a006c0d28d1e9d3b3a746cd8c229d5b0ea41bc4d9b899224840028d9b0d693a7623d8261008604245814d9b8992323460a86a91ac3101c533497b9a8e11942eb841312f61bdc69b8d61099e117c5e884350d660afc7004d619a8e1bdc69b8e9d1c5e1a5415f82091146366c35984ad09a624f452d80331ac13a766a386f71a6e11942eb85d904c2003c2348e9d09a624f40a18c9f1c5d3a7669b8413158a1abc359851715920afc60a811312de3a1404b4d379a6e32324bdc5ad0826140410584c9094a3a9461183ab182a35c42ff861314a216a44bd4e9b8f6a36726eccb1f1ac92ed61058bb51c9a37640344dbf82b236fa3d9c01909871ecc2614e95847a08ba749c1a502553a0606280c7044539ae0528de49cbb131c20385489cb70ab43844e4d88ea329a721c11f023637ca6b7c7190e021c943ca80f51add05de1068176934b159c4d28ce69c47079414a47c98f9229b2710c195052536465e08c3c8a7714ec0868d90843308643f44e1f9afa0bb41994e1d849e1c2270bc29f049e0c32705cd7d1979382620884309bff0aec0a18209044137f610581391bc937ee09b819b039937ce68f83ab0bf5347e1048d1f004114c6295870107b61e542984b478abe08345a34deb99f219041d58d7c81e70064380879701e537a631583670b0d03ce48b840101e53706200852a9b670bb4177802a8a63245c20080f50a6136766b28d9c9b57287c61e8e87064132ce33487f10f7e1fbc3ea87e9134e12b4544852b076e32cc31583db0b0d32ce256893d083a14bc29581a91965361665e8afd1bd135c660a86b48f271c943c985329a1f0af41048cbd852a0a4c0528d0e8a6b1fc43df87e90f8a03ec65e8535076e359a6b7c4010a69346e1e085629a1f0674010492d927a24b2533c3ab07ad123e208846d091d022e2d6833d14ce022a5c1c70105622e0c48b4cfd817a043a678cc3d08ea2f02676c01f1b55119623288fa9987052449e86b4968308d46618b4088cb11947234665804e141c55444659a8e19943058c2288a7104c280846508a5336623a890e9987010c114490f8822243a640c45b0712115262cca791aca2f62595c41100922caa61dc411098a3a72616c5730115302615a8bf9837e0a4a53ccd65143d222644a8889097e222a332c0050cca379c2ab857f14f224f45df82c300422fc61d58cf894f3155c0e384eb14f22efa524c11b0bed1dd60a9877514912fbe106829b03de370a5d7c9db029224f2332cc0b0aae2ebc62c86651bf203b4015466598b2199456a4baf9816155c5d78cf9075a12840d281b90bee37e43244baf800a302c5d7855719f20eac1d681a5027e17dc49680210c9237e46424b2d99f2069409583ad0bee07ac3244b2b9aca10e258cc4111aca10e4641843095b700142bf4aad856a2b9c0bb4a578a9e0e642a64a0984ba2b6a4f1c655053520162638aac8ad733d422d448f898a10c2145c4310872011c24341e398023592035c01f19f9001e0e382da800b022c002800707a2170c504400580d6022c247828b1bae197c36d8e8d0c7a34a400381e3000a28442088dc309550a2e003856b099e0a2a2b5ce37000e01ac58c8d6514ae2c64045800703c6359419e855d0b5a29dc4f141e3800e2c640458005082215ac6b28575041a078c4024b198516001a379ca891141022e00383d101161bcc1ad4aff8cba116a174c2e918052b8e00a8e4c92ab30544aa46f38aea15ac045800707a22f343794a598caa125c60046f3800e022c1454291857a0824670417b814e24320b2c17b10a5022e00384cf1c82022c247800707a22b8c52c806b0cb21b6c31284cf1aca10bc20884ad067a16b413c86f306ae1754486849905222ca4106819905260a746ff86a510061f1c3e98b2b02c90a462af829095c7296404586590822201410680048de713dc10481bb0de5022e00384cf1aca123c1e8806b067a16b452c8aff000a022c571820d03320a4c6be8e1c95c7157c5714aff94b2001c267848f07a201ac2b580051be22b8e26284cf1aca067453b8499192e28e46d94aa182b23a8253cca5714ed296600384cf00d600146058d65033a157c52c4a639afa190252ccd650bf6295e24c890c947335f414b4a379076229446e8aa110a528262e4835693fb1bac504496b858225aa4f1c10b1659123e003806b000a0f442498c97091e273c1ad820d1009273e2498d65121b083460048fd8412195a479c8a5111f22dc52b8820906f0824159825f106b0a4c0ed832e872f35f41cb80208f3331fc4e74779955e3a023a8c65f1b0916462c888668de70af41494397832a3202143c243048e20b206bc26b10a622dc4528bbb0f322082003c0d7000e001403583970de60a1c25184a50bba25b458d828912f20b040e380290ea239dc2ea8dbd0c963a5460547518ad6278a143c39701ae0a1c35786dd1bcd0a1e00286f3000e0e5c5bf84a9050e02943a784ed053a035c13c808b067a25e43a886590a32145401588051472047c092883506b6) (ReplayFast.packedGroup 6 0x1fbc3ea8731134e1f1416e86b50bee0a9414e8abb031e06f4069827f004202bc001887b10fa21d443c884510ee35a4116802f87ca055401b40038cd21fa43b087e713ca248c3f787d515a2214c33487f30e2206b43f487c5150600bc04e87470e921cd43a98705026a17b400188a1055e1bca2f6c3bd1a350d0e44086690fd21fcc388873110a6194414f830f150603c401980d101321284685827e854b17dc5848d8e84f7194449e84950f69064652280191c82058c0c8827b094a247c25183ab1ae224842f685ef014600ac0ac8a9284f71c6c69b41f78cc22c9a0c8c7f30e221f9c4f289230fde1f543f487310ec2269c3e280191c823b342eb85e30d461ae42d6848b0d42241454b82a50c960d0c5e583ad07561c6c252819101463b2a0c8c0990bc607dc422802b039e0b7c0c841f78132178c52981d110f621f443a887910ee00ac13d8d69045e0f940e78b7503ed074614f8e170322074413f471b927a1a9c5c2427b90f621f413d887486872b1449e84d516f206f46aa42a58fd21d84482848b0d721a8c2f186a10fe61c443f389e512461fbc3ea8731134e1f1436986db054a0bec69086a711fd000e3f489a70e360d0c001471b913e227429a8040854b0b740e78e5f094a02640c8887b10fa21d443c884510ee35a411782a5169e23620c8cad1035a0644426884f1096211c4248b4f07ca02d438d822e83ef016448b4191835a385c14f827f03221d6c0fb4e5f85ba12b449e86a70d56397c0968ad11d5f21ec43e8875108a09ee43b8eaf07ca09ea568ca2f109a213c4238849196a0f941a28d3c952f19846408a9715a13b3e2ff80549087220414f88528d431d844d387c510ce21a4432885f1086216c350824f169e35a45c087049d9b104426784a50e1a128c05183ab1d9724847434ec9804e00943224b098c722c22763c5e90146129a5c8c3f717213b161b486cc8adb194c2b682209d8713446b2816916fa06ec2fb4ec1875a1ed275ec6610dae07b4209856b13062e440154eb981be03a404a4eb7882612940718c809527082c549427b868a24ac11e8ac304f62a024a6c3ab12993ac632286da9d370bcc73e4d1d83fe0cb2219c6611a390c8619084329cb31b6c70ec029004e0bea70dc8a91452215a3b8cab70ee234ba6d1c0db1b4536ee55b882889ff036427f4d61943e30f407283208ff3155c3fc85f699670acc3cf8dba992b0eb474d4c178cc22b425f1c49f07ad23661f2871b80b21c6a446c8d91119078e24981e297430da46a94b7b919e1a3c5954b5390f6232c4588a9d10352cae44288d511762a7441248cf919e22d246cc8d9144e22c24cdc0a913352546433885d12a2217a2b5c51501d203942b584aa919f21fc467881f153b03ec4f84a5f910a21c442b8a2b853e38722b5c661190215aa4e0c2f7168d1c36386892988221294190843891ff157c2fb85f5024e2a723bfc01b16551c8632782228e27363c2fe46bb8a2a2a122fcc2f50a361b622c6c58d1175130e72c88e08033006447d4465808a334a157c039125103fe06a80fe84b7133c20886b30d5e0afc60a83d307923a1461e401988ca237400c88f684ab248426a808b92761aca02ac5651252158a00cc01911cd00d65e084348033308c00c84650bae351c12d80550bf217fc49088530b5a1aec4108a2b0fd21f140458d67006a104461e8bd11782032c50f8c17095214942f787ad1c8d00d62ff882114a204cc51587e90ec2095449080af0d4622947238349125209e449d8721006a1acc3bf86f7060a0aba00cc4650bae351c12d80550bf217fc49080af10a6149c35185ad0916208412a866b0fd21f144d3808b0aca359c2478133114a0d24494801909862eaa35dc93d0c26308a2fccc23000a351c23285d70bf21aec00e83ab1ac2299c2018ad50ca2380c5bd46bb88ca175c6a380050bf2386c35d8eb10d691aee37b86ae8bf3351c26784ad00aa096c2d68a5e8733134c49c86b080ab23dc47384650bb2175c6a388ff04b6308c1338055057226cc5a984d3075600141eb839908062b5432886af1d0a0cac581405597c616b402a85f908d219a418f88b70fde1f9c3898c9506ca0d9c3ea89610b1117e602a8be311a2099c00785ad0bf218444908107012e025405f80510cd21fa43f787e70f8a1f544f2808b0b0e2e841af88b7073a270420545f98b5a001435a84d3127a07fc33487ef0faa16242c3814d06be060c1ce811b0786102c1f685f880ab2f8c468885306f616b4315862d0d7611d42348669114a0c7c45b87e90fce32cc3e289a713ca2d3c5d086b50bfe24845288d67015e04cc494870100aa245a35dc62510a6099c00785ad1d6e1ad44908107012a014433487e712461aec74a4eb7927a184c5c24be384ce003c26486ed021a11ec52b8be30a0e32aa47fc8ff18453a7623a843091ff23fc47b4cd38822334a47fce9d11fe096c6a384650bae16b44408853049e19ac3f487c501163ae437b8eb70d5d3ae67588eb79276391a758cd611272391a74ec8ff1a8e3a7437b86b29d3b23fc12d8d470d4616b4473888110a6093c33587e90f8a269c66286b50bfe15946b381331c8e04240578527091602940688033008a22941a487b30839331649086b491ff351c49e88ff0582391a47fcd4709921bdc26a8b788eef184c3bb81f91aaa17ec1f9864884b7))) (q (q (ReplayFast.packedGroup 6 0x1d4c5ab8d090c7602222dcc8930b7220ea5cbca2310312e161e4857896c3050464e49459d460ef43d9423b807608ec4a24b0f88fa2c3a5acc54f19fa129a54bc579152e15ea587c26d0d151a06340824110212a5e7258bc4948b09b43ee4a43894a345c25549518f061ed247fc0030d052396377847d16c1150e2a18e6507491ed61208a428ee70b5c1cd83ef06f11a0611b823b102915ae37287728113104c233802b01ca03a447f84aa809b02fc0264003800639040448411158e133c33d8435143e10c405f800512423802044ce410006384c044856b0dba1d6c37f8b57153e1abc30589bf0e16340c0608e108ad7000c0448e131c821b7437f8e69185a24f40e38b7d108d02260018e411c261b7458780890992293463a81cb152e0b4c15280c11375022672080031c262a7c36e8b5703da18942d686810baa15ac044884705f603944dd84ad11ce22dc44988a511ba0d1c3da89de8113000c3408e130baa15ac72086dd16ae2a7c31286590b5a27f41348b970bfe1a1c681848307e62914256893d0d5a07fc0e483370112060c0a6895110d21a7447249518b121f444a8869d11b6228c51088909423254c4734681961e1a042f949bb8dba2a7c35785e9094d17ce41d886d11ce23744298881137617ca340c5db1c26390400186dd16ae2a7c32c89fd142a2e1c5cb82f51a060fcc1f68a45127a1ab40e28b590d0209ac0088a1107392d66343833708fe044258fc687011a120a587ce131c82000c36e8d37161e2a4c4234b0f9c82000c70986dd1a6e27a44234a458dba2d5c3578ac914892bfe269893d182a07243584ad18dfe1d6c60a4aa3808626fa54bca4d09922e1c4d9896f079e362474b4a938dd6366c4ec4a5794ce35c2522ce311d2d27a64fe86eb04be2e1c4ec8d97127a27a40268b1e8f631ec4644456b8826000c32c856a93870d1c449497791ba22dc452889316c62a8a4a9c8a511ba2884449493f965223e465888dc91ff33d457f48d99c362092467c3d50c451e8645287a11041227612f884690ab156454848478cb22d5c3698e1d1a05203e20884c508de10c22b5c80f0cf62d5c3a98a850ad634244bb47d79d5623b2122c7d7048a014c61b480f8826203c22a482d90d21a4c475480f88a233d43a347b5999e1f423bdc411099e2b123a9c661150a1d4c36b475b8c2a134c35745f99d9217e211cc23910a91d4e5c88d028e8f128c3bd84aa8007000c47b42af807a0aba39ac05700723012391c617027e15fa38dc93d0d4e05242bf470b87e60ec2379cc3d0efe26fc4e186b48d4321b447385f391022adc41d4495937e1ad42bf81c705a50d0e45a8953103d0c3e2678928854b1b7c264802f1d920c3c3268a4d0dae2abc1528d02861f132436f8ac4854b0fcc253427d9a061b5a13dc7f10e822344452888110a6319441041d1919e1a740c841a98e1620820c8c86510b6218454e881282eb2b2435a4003800623a2058c21310a502665df84a5038e030401040039c82000c2ec80191cd2155c3058c2d0afe04b40a0811b0bee16b45dc87ef0faa1894436809910fa292c41640998fce248c3f48761145e36ec42740039c82000c616860b0aae04ec2bf40039c8200642eb80030dbe132452b802f1b46129c01bc5e918e900be26486df18662b12001ce41003202bc00c80370c7618e42f18e410d4616b4245802f0ca2195420884130cd21fbc3f387d513ca04d400180b1027205d44908de51ae20a741d584a70bf602640c78b588163189435c886900562184069880f0e45000e2d680191c8200dc31c863b005e104420981350cd21fa40b185e30d46122c0d489050056000c35a8ec71241000e06986250bc6122c14e88810cd21fcc388819104fa000c058830e83531ae43504135927a1254309876a805f006401b863b0c4a175c0b185e31c821a8c35c85ad091604d456284a509461afc04c83ab0bd2001435a8d71053a2abc06080d31d6e0084482866b0fd206f435089050cd61f9c4f287ef0faa06a42f1802f032221f443a887910ee16245ba83e5127d064633587e713ca248c3f787d503a2213c42485890b0e0b7c11783650321074633587e90ec21fcc38887e713ca248c3f787d50e62269c52981d0837b33c47044135803200dc72081351a6e1afc593419187ca258209ace41127a184c26a84cf095a006401b863b0c4a058c2f186a30d7216b424581351d7a2de4334829d0fd21a84017c6690fd224143f389e50fde1f544d381a90bc6122c58780d303222134427884b108e21240178588832306f45298a830cd21fcc38887e713ca248c3f787d50fd21cc43b089a7061e07440598002826b3904355893d0c26133c2568019006e178c35186b90b5a122c09a86690fd21a840de82df032106f633487e713ca248c3f787d50fd2269c75741918cd21fa43b087f30e221cc44298e17053e28bc0f8812d039a063c2f98bd504fd04d6720803700321afc267863b0c72175c2f186a30d7216b42458c8100a200ac02e89051c721fa43f386a11246294c11740379c82006401b80af8dc22e5a01bc0191c823b342d681910ca2193432a8c330db609ec01b80af124204e40ba40af9ae20eac2fa403782c6241413d86690fd20b7420986510bc61a8c35c848b0d4200dc49086a9068500de24586b90d46178c33487e90d421d843f389e51246) (ReplayFast.packedGroup 6 0x3661b285868077214c07a88a50012199c38d80f310a600ec47c88d10f3a214c3e9876f097e2eac41d82e302a6322417089190b1d00ee32c879d0076291446888f908422d8c4498c5f067e1ea422084f5088a03643ce8bab0fa6257c2c7412f814a0a6a07ac7a90ede23ec18f80f481ef146c17c86d680771d8c39f803b055a03dc5cb403b904a00ec1268b2a81ef2fd441040f38dba03ae37f80558eb624e2004c85311ba0024440400d81ee14ba004c8b7114a00345a888e7063e002441d81310b6601545138caf1315015612588d1063e1e6c47d88e70d4601543c387bd101a1a546ad86bd01d606c430483bb078231da075c5b30262092c536878d0f861f2c3e682a913ca26bc3ac876908822d3c53285850e0232ec0b340558b6604c43e3876f0fa6159c6f4834500a9002600688a511a20c7c3cd88e711f6058c09787870f7a203434a88ef01d62d8c25c889308820d1c1ff87a70f561f144d387910ac6262c519837d036a0022075c00d063e239c47d82e711a22d441bd8d5b0d7a18ac075882101f62c541dc82a901e503ae2ea80eb0ee504be3b787a901eb11041b3836500ab0b9411b8a80801b23744298b510cce1c6c36e839904aa17fc44088d1116e229400687bd0dba239c4778055095a1acc14e812f01ea20ec125878c825f1b743b8889309da2a943128a9e81eb1964577882111e6019c2768c6a80ab288402a883b14da1f0c3e587cd131a27944d78769142a16cc41d8a3706920f940a8812f122e1e5407a84f9080214b202ac95314522bbc3d188210e5a014c632400d8dba1e7450a87630e7e1f1c4738a6d107628a425686b3053a01542d884b9001a2e7a02aca6d1076158c02a83471ac62e7c4494a299452254c5cfcaef10410e661cc86ae96a3351c5a888f8973300ac5c3c2f915952d46333871b0d1e23bc58bcabb15db25a45658ae5938200aa565c0a703712aee1d6863912fd2a4e03588ce95170abc1094a2388f2173c34549fd866e077c19849e990da27a4044850513fa13243748c8d1c5d27f64fe808893d302242828ba8912b182c0a08777185a15fa38dc71b11ed1cf607d82410f6a1cf44f8475f9cea34cc54989e88e3721b438d8b99162e1b743af47d784c62bb23afc8531a6e0b6238dc2cb11ed0c9613485d50d150b2e38d82cb0a0a1f5c436871b0596141428184ed1446132437486af0d661d7c73a89b307a60f3c45283250ee222da192c50308f2154c192868b0baa0de429d475f8dd2132435786b303960a741078abb05a6031c4528a8b0812154c23e88b70d32225c3af889495171ba423c85ff0d3238bc443860b11c631a442085d519ee1a0a511c71b059627f62828b9e928300444c84895910e288c41347358c16292450642cb91ce1c6c39a886d05962c5c6998e2e859721b428c88a509da0b2c45b826b0dca196444a8e7518ba2a6c2d6847f1281225613586e50cb21a4c74d856b15361b542d6847f0c4a2a2c1b188948d6f0bcc68242cb8dca146c28c820f0d6e2e1c59f802b13fa39d4372865905e61b540f08335066609a44d982cb14c2052c1e48a97155e12a235bc6e50cb21a4c0158e9b0daa18ec35b47358e6a21b23b8c8dd0972250239ac735173103ae23f800f0baa2d2429280eb01c22b9239ac71b114a38fc2768c9d116e220439a865911f21b745c48acb1076224c5b18770928323744498347144e25045a887a68e6b23e436e829f041e234446e8a530be608dc39a879b15de12e44498a2712821e9c25687c51d9e1aba64ec71b09da220414f88f2959709b45654b518f8a2d423afcca90ebd2bc61e7840a8e9b11ec081854c807b00f420e471b811223da379c71b0de503260648af0858f0b1c3a64c918b62277a50bc6611a1127566ed8a168d7718cc35d855b1886275433086d30a3e00ac0f285fd1bf20f244e88d2d0b551e2e376878a801b093400647b1846e1ec22a1ce4d10a515062a085428a7714f429d41bd899e06f23bac24b0ee920d61768834955b083455646ad8aba3852064c6ad0191186e2f7861a8f3713043cd4c818aae3b0a38dc71b15a120de176883696832d044564c37885e3802235c65d08d530ce2578d1488cb13442324bb5881e2ed24e0c63b138126a622e89a897d7082c5f54c138aaa348a602c43d1ba52fb61ea8d5c97ab15646954bc38cbe34a2174c27905d11a0618286808e471564391402f8a0a00ba5dcc4cf1c112e761078e32952f19445f647db8cbe1f6a530c1cb192128f61338cfa942b00f451e4a0d8c162e724ddc4f90c5b03d429742e785ce18b435e46298c5205542c4489d8c162a5a3d0c29f19cd1dde2ab860b19591dce136847f0d12192c32687730c1615e42bd834f028a24f404c477384da11fc344864b15de34cc3b984d5127a1aac35387771bf51e0e32889848ee711fc344864d09460f0c3b9476b8be21ad406082d28be30f2430e40898112384a2dfc8dd10a6208444985bf1075022672080030cb21b7434280891a6e2272044ce410006196436e8685046a2a7c5ab81ed011234cc17d80e5137612b426984d5127a2de4490829d0ed617c4609878304da17ca3c1c7a110a50c565e187831609022672080030cb21b7434180890d0a2d5c54f82a5108e340c506826904d6285418a83ed0022120c3598e71073d236e46d889114c220e2044c65d150a)) (q (ReplayFast.packedGroup 6 0x132435986af0f520b0449c82850792052c25486511c0d059609782dd05020024293848b05ce0aac0b2823a889300243ad8d46877708342df42e5804a00a409d8448855722ec480888510ae20941728b0505560aa43b689a7128a236211bc479001e09b475c8301005208da097c12f00121e6c140423b916e22944108d5b0476214a097c12f1a8d08de23c85d5001e2c3c13689910a8e32aa097c7b1005204bc004828108f21ba426486b30d5e05e4577829d127217fc20383d306f20e6c2d683bb11da221c4718859108208dc3c6479b85ce351a172c88505ca1e6a3d8c0091a8e1ea63d4839885cf11e437484c90d660b0c49c840717f504be00482810b9e1d6c09787bd00121d6c14085cf05ce05843d842e785ce00223dec0090eb61ef460587c3841a2f545a347bd850200243ad85cf05ce1564558813b03b21eec2be8ae7069e05dc01047bb83b20ada173cacb0056140c173412f8ab208340cf8293053604bc05282b70af51d6e264875a85cf0eb417384cb0d9a20123d8c5590f761ef43e1834f0aee1ec23e1ccc70af91ef6663857a8f771eec2be857903b2001a3ddc34f041a04bc2bd87b182ee187a097c11b025e001a148c01b05211eae10489c70526029473c429183920a423d4c5030a0e00aa3d3c19f13c612923d1c64d192e12923cdc8bb1152215c11d88248b1f131c265858f10090a06004866705020b2e16589e88f0f07ec70f477184d23a423afc50300550a0600482810992351a366c557033a05a42fd42818ee2302c3b888fb0ebe002437486af0bfe0a04366477591e6214a3b9c47d1842176c341477180121da46a3476f8d2a228c46d88508ed31ba40bc475f8012351c3adc6e900ab0154359473f88d624cc2bc46ff84d6043423e80908d9b25dc47342e799f20b9c253458f82920a42259c4ad142111ae2be81c90af1119e6a383998dd21324526839919d60b0c49c83cf12de153c2a488df08fa043a004c0090826197406b8515011211ac23386cd08aa0d7c1b48bb70dba1cfc01582f71382305c312820d0bf206bc594829d00be163c46e88e709661f443ff8e508a5b0bc436b446b8dfe002406b8515011211ac3ad8abb0a591d6e00480d70a2a0224235873f00561d664e08df08e7f256c17c8acb1d9111ae28a865d0dba2a7c0bc86d701ee340c4c183f308d51bfe00480d70a2a1bfc04442a790da0a9c429472d87aa187a37fc65d0c63104c2fc462b87aa15e2064c6eb0191181e05285be8bf3156453d45bf9c460a62235c41308d612aa2dcc413164d16ce3cb84008773104c228845519ea0ee22d8c3a307420f2c205458f8baa09b456b456b8aca159c2ff833d14ad035e06b8e128a5b24fc47344bf91f6220446e828111ce293c41d4237846e08fc41440d781ae379a25cc6b507ae24e2210c237045d093612683ff8d2a171a1efc3ef09550f062dc88e687773914473885310761dd4477414589aa24f44df81450af50ee65fb84aa86fb07240a5433f8826114467a84a285b707840c542b783960b6a14bc1cb036109562df88d082f309541cc40d780121974106855f159d00ee0a88a76801322dc00486670e3600ec58e82b304be035c37282f10ad620dc19781791b61035e004803b0ebe351a01dc03b0012199c38d8297067e196437282f10dae17e436a85190c8a07841a486e50cb20bc436b84ed11ce035c59486e50cb20bc436a86250ad62a6c19783350b5a0adc0888a8d08fe2224508434985e21b94064c0c919d50cfe6f382978cce1c6c58b80091a66351a01dc0091cea37c400486670e360a5c32c82f100750b9e0528168852f002473a8d4683af09ac3ee40f38c1a2fc2004c6670e3600240eb80f3052e37c410482bf0dba1ac43598ac915fe338214bc1d71bcd093614086bc83af199c38d8b170abe199c38d80091a8e069410482bf19460a64052892119c213ac72141b18c46233c4b840f38cce1c6c00481b103ae03cc6f841d9803a0762125c57b0afa0f4c14881d98036187a0ebc2090aae27040eb81610aae08240a08e92836306c4333871b001203cc60541b18012199c0d8871a83af17441318bfc83a7082415e8c9f0446052402180208363155c1048141034a2cb4307860d1a3d03ce1048ad1057e03cc0d881d30d4e13545d78ce083a7276c4df86150c2e029468f89c5033e0c040768027155106c62ab860b175e059e2bf80050af5054624c8296801322dc00488e68077270462b838e8013234444086670e36002401d8151114a059c35c88f910a60ab40e981b109ea13e438387e10d1e18c20e9c1d303b2075c3d841b1855a12fc11b8b950d72092c3b1876f19ce0b8c34781b10c0e1eea125c6b90f7a26ec34781b18a560f7c498863082cf3514333871b001200ec47c81518c4a03cc47d828101eb155c3058a748077220446888530cce1c6c00481510496229401d837b0b7208dc0b382ad097e2e5407a89de82cf03cc47c403b8cce1c6c004815101e6092c01d8803114a059c2d688f9097e06c20b3c237100623e415684bf18e61a3c5ca85ff02ce292c07ac7d10ec203d20b3c82f1072173c2ab816682a300ec40681508497214c00485d10076203440188a50cce1c6c0a880f3084223e40d8c68f11de155c0b385ff18e5059e156857b135615e20a8c8fb063e356c35e40f58c0e339a01dc03b1101) (ReplayFast.packedGroup 6 0x24003812f020a08341ac804f1b5e0fbc25c84a70436009c564811315d60b2c2e5859b002a097c359867b0cfa025c0bb42cb8cb605440ad8ae7140a0a743548685046a1dbc4558887112e216442088e3068e04c44d2404f809e086e15f87aa809f001c0138009041a018c10d8781002a0414027859707e6129c0528aeb0226097c359867b011e05da12fc2c105123122027c007004e0024031821b0f0200545d38ae7053a24e416183a90226013c1fd83cf0d5e19ec047825e843700240038781002a04141ac812f004e196c0a882810b422b9c25383ed00c60a7415f82c309722bac08986a9163e08d43b788fa825f18d45a340078012157409781050012196c0038a9304361724242820d0cae057c24b8c470c8d086e0978c0b0012196c56582ca800f04bc37a80090cb60b9c19285c90d0a083432b815f0c8e2a5c3d3819f014a0a4c10d800683d7169c2d081eb0c8d0c961b8840d025e041417386190637002432d820d06b2195c15186470f4e067c54b80a509420a4c1eb89ee85cf002456582ab85562d1a165c3710eca0aae31b802a825f04bc125c55d001104be004865b02c204bc08280090cb6092c15585c914f619540af8647033e2a5c14982c11946052a0afc5a302be04841ae42ab8012196c125812f020a1034155865506e20d6415186470f4e067c54b84a10972328c1be42a38cb62e9c3b2812105450aae00482558cb629ea0bbc255114904be004855d0012196c0b0812e8077134c49c893d09aa24840ce803a825f00240bb85cb0cb6092c53d865502b6168c3238025033e078451f8293025e09ae14e825f863e1dd2125c24b0caa361430883ab0d6a189c253424b8cae24b44b686130d6905de0bb80088477169c32185a082ef0dc43c041058012196c31880090b86155432d81050dea1a1411d802700520544140817706d62e244ff8781023218d4125826e82ef00242e1865b0d0a265c241817704ca2c4c573423b8012170c32d81050dea1a142aa825f171208ec13782911a1e09ac1a7862a8523170c2aa8141049509ae687834f0c1a2874533423b820a1bd4004865b04be170c2aa87d7047601ac58986410e5a2ac211dc0090b86155432d823b15961f0c015425f8012170c32d80898aaa0dc40448984820b00242e185550cb60414013802902a20a04135836b1af60fb40ad8d57069e097a135c26b02ed0a061f983ef0b4109ae269825f92722b9a0bbc4a302321e0a0a8c5a307ee169a082c0090b86155408281510b86155432d808702c324f452c8a7a810f021c05289bf0af2058435a415182f2182c50681770d56046c0a885fa8477021c053802b05ca17e20bbc60b177e15e40b0c34f1271041600485c30aaa196c0b0889d0209058600485c30aaa134c49e835508d504162aa8087014a26fc2bd8371011304642d34087894e2aa41e28b848013041400485050112087417c86590dc61b4c4c18c190732058423c86830d0e173c4b484050c7215242a886190996001408780870739058600481050a0a02241cc81610cb21b8c369821d05f230643b989690c720fcc1f68b2909662d620b0c161020a00242828089043a0be417b865918321b8c369817700560fcc1f6858f16b105de132898882c30024082850501120e6410e82f90cb2306437186d302c211f44b4863907e60fb45ac880502ca195424b8a13027e066464987bb05310596255828d12cd0586282821d05ee196437186d30d0617440b0896907da152440285f90ca204fc0bb412f8baa09b43b34105801203cc2808467011103ce00486670596002407986ef050211e4192810504122c74159825f106e36c419b8223023604340268298820b002407986ef161a0a0423c8325020a0bbc176812f0056140c20285490aa20c6c2568805021a1a1c32581650bfe13ac594416582ca214a097c2ed05de1bbc23c8a230ebe0bb4177831b080a00aa082c00901e61bbc1408479064a0324097823b0c3204142818507005609ac32782910556001433c88351afa131c1eb85531d5a14ea155c6ef08f20c9447289408523101c29e8d7d0f0e181c010426b825e0024082850701e61bbc1408479064a0324281802b047618643418687000a09ac008820d166614ec1ce84071afa387c0ed8292820b03cc00486ef050211e472e8d7d020a192c32787a30526029408d8aad004104160798009050211e43778e5d1afa0c94064812f04762ca4429868704d6059403084ad020a15242028676847703cc0048853114a2b2c11d84ed0a0600ac0d1829100c6193c149829b053a2bac37f888e852303cc00486ef050211e4192823b1bd61a1c1358011041a382c20383d3183d08ee004828101e611e43778e5d14c505966a288eb11c220fc3e488d8825f002407986ef050211e419285cf11ca1a0c008864f025e140c2838991080e14f46be83330526076c015412f88f21bbc2e786830c9e192c72e8d7d0f460a4c052811b004230245e640f3825e059411d80f3097e0024097823b01e61d6c60540f380121da407982ab05ce0a4431142e7898e0eac46f8c4d12fd0aae2af82aa81e7155c07982ab0c1e201468f81a30bde237c18042ab89d606946f9423b825e1eac15f8d46846f082415e8bf90c3d059609782810012351423c85d504c61a2c37488f8825f0a04004812f0892059411b8d470dd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243c002868882cb23e4440882111a222dc4368951117d02060b286590102075e208831082cb19640b2832502ee2b1c0eb826305962d5c00182dd0d0611bc14642cb8cb2020428c851b17fe19640b2832505ba2b1c0bb850504c6075c146ce3f10e2221446a882510ae0c5445d416581021964208831102c9091628c896882cb19640b2846f0a0a23fa0b2c08102ee1964131828d0006146c0b2851917fd059632c817704c60a3400181d701021b440b282450be50a36341868508ee09ba0b2c41102ca11dc34185db185a32042184165958e23e4208826f0d0a176c6168c81087200cc0b2869310b5098e040865908222c9a0ebcb710a2a3af4542416585461a4c430882b10ba075c409408182ee19642088081005214645ab86d30ef60b741f984a3095612b46b282cb02ca0a34142828f1652186432b82e704c60c6c192c47718410c6e44088f910a60ab43408c731006201c3b18711061a339c0f88d2484c7098c6ff42e78ef61864102811f03990b2e040851902ee211a040c6590102191473686d284d30394521408184d20202155c8cb1036219c39e88b08547207446688b30e7a21a2134c411098a203c2828ce48103196404086d505ee09a2040c65903da1b5c28a82a308ee020410ecc0d1771020623b821d008a1a1c04089eb0d06308420882ab0cae083472042ab86f2156430c85db000a2c641ce801f081508763418411179e10dc10e826a854737c420884cf04b61acc6068a07087109a65638b36843b10443418c2d086d05de372821d02ee097e28c89d282ef1b9410e825f02ee00aa12fc2f30ea109162e78992843b05dc37286590822087428c8c190555087616582a305ce08740bb877d0dca196401582f304be1b5c36a801109da14540f083790ab2091423985b10f3209a2122c5db04890b9e372834905990b2e2af82a2843b13142378505043a30d463142a382ee1b9432c84110cae0834151802b0a320aae36983f31a210a8e32c86e502ee0aac2088657041a2b1c105877d05e6087436b86d504be13b428a81e1054631fc02542ab8d6e00ac28c8d06854709a43418473188909a62088269185a09ae30c800484d310e421b8c7d14f9097e13486e50cb20bcc3b881fd0dae0cd40638b3e848b26f462241d786c634bc0a9824482ef1b9428d82f516ad05b631b8c86822f0dc411d408d8012196c003808d0a360be407b8dd70dba37c2046c08d000e002432d86e505e230643a88946811b001c004865b011a145428c81170b92057e015813586e23ad208bc007011a1464004865b01931574106802b12d218fc0af408d8192001c004865b011e02342d685cb0b86172400a855d041a00ac0b6863d13a604d454f86db0cf619f43398b290c32104c03181d7022e097c04a88dd02ee229212fce81022505de0048135000e18f4106855d157204b408c811b027a2e9c14c8d1f07d20fbc14e83d711f212b40bb89150d49045e00a811683af0054052828502260254026822303ad023e17b8bc2811b00242ae80070cb600ac31e815105021b6c4ff8119011a1e0c0b2408d8056002432d855d000e18f44ff86db02a2048408c8a9f026a0a04106808d011e129c14c84ad053a2ca447c86a510061e74125c14b1149023e052828519c1023601580090cb61574003863d0b420dbc031815102b627fc00a8121153e0a044e9820d0192092c12f80a515d6023c089867f0119097e2538b130531023e0528aeb0226023a125c4831531045e71581d68193001c00486e30a0a08744e98968800f00242ae8007022e092c07680c91a8d045e0038009022e097c209826b026a1492135c49d08261954004850304d5097e12581171a66001c00482a30556170c12f813500550aae32d829708521492151c0091a66196c28182a30b86097c01542a38a0601ac15541178496001c60581610926045a14bc3f507f21682125c0070012196c125820d12f22b3c24e826b004a03b40dc864702be306c1514291888222da135c65b0056067c14d806b03da17241b88b3884bf309431b81a30bfa127c14b83ba8497001c004865b0a7e1f7c01480270caa12743db421b91622c1440d41eb917a2164582882683af214c45288dd104220ec4d6889282ef18040bb400788ce001a0a5c14b11b904d61d681348297270c20d41358c6a25fa097c4a7022f0834269893d127204160cc8298800f001c6a3406b847627444c185a280c307b432340078012001c10689791bce08346a88135034a1ad449782988077018408b80ee800f00240828009000e0324125814b03ae01ac01d8c0a80d701ac32d85c302a204bc39681190af5075e00380c91816052c00480070192075c549848483af121430681691c16029464286550bde12aa0a5c00700120584125821b000e0584004865b04be195417381d70c3209ac2e481eb02be167c32381e1152e079c3d3829309420acc6be82b50706052c134818a84d7001c0b082e703ae186420683710635075e004825f0cb60b9c00381610caa170c044829102be075c32381e704d60a4a12fc04f0011095615a864082c31bac67540078012001c082c413009f157412a40078012157400380090cb600a4013804f0b9227fc31a8de6809f001c0828009009e00ec60580090cb6058201dcb0700762a4a027c04f0012001c10dc12f181505de5c58890809f) (ReplayFast.packedGroup 6 0xada03fc04f04c603dc28a850508220a2c13486cf0d82193c3258c3d0862121c042807f0a32146c1368331066a0a740158411051607f40ed81dd078204ac0968b4484db241447c88531cb62202134c2ad0101098e04084111bb61b042fc40818102395c040851b01ee013c134833d1bba05d4131426b95922fa2131c90304c505d65578175165d09a60408e410102141428a804f08220854122c28b11ee21b44298a2b1101085637082cc8103020409ac4cf1be1020602780f7048a240c28a850501021b04134890308220a2c61e84310066121c03f8085026a23dc47c8853047a045c3848bdf110104d667586b3053a04a648188f70cd224143f4876105b5020602780f71206020419e8263009e03dc12281350ca62524040819f05260a740928357076a15bc48185150a0a14642768411082e328c60789990d8a23dc5f7866903e21f9c3f989e50e223a3c42988b71102263c1898a8300662ec40598435090e019402087370e0a04cc46e408181ee04d44a48653009e09144818505166a145428d851908220a2c61e84310066121c04280450106020430c88f70cd21fa43b088f910a608f410b81170e1204b4440829d072e2f8c14a40818516175c09486d50d5e0a3404041298dc223dc1458653120619a448287e90ec2214c10a829d02520a4a134c33d04c6099660786b284c72ca447b823b8cd2063e3f487c51ca504d62088a7a81ef098c07b81350a2a063c11d84c5050108ee6eb855b0cbe104448f84a51ac2039423e806a831f03dc13185151bae04d432f84111cee0f7c26289cd136a11740748320826b18cc2ad8515011e32544ad802a81ef098c07b813502f6197c28a8e570aaa104432b84a31d1a120a0bdc65f055904d632f80f70aaa104432b82630a2a0b5409a84d1099a09a40ad8dca826b305c20885150946129423b8d6101ca00ac23e826c81ef03dc72b813501ee098c28a865f0822128c2528bdb1252038c2ae845508c61c2c00f84110cae082c132413581ee098c28a8411070639dc1878e4081ef098c09a80f70a2a10440c7863d0aba09ac6b2823b05f205ea11dc63d0cbe260411d426b8cbe09aa0c7c515011e197c027841112b629ac01584cf062904d628a865f082227344da89a901c60dbc4c0813512d2305a07bc325099e2cdc0278325099e098c28a8461165213342d6865f082229ac312863d11ee00ac07b82f9014e19a437c84ab0fd228e41d387d9031e179c477432584c6145432f8411094612945ed82d5064a1654712870c864b14541fd42638822098c19284c50a0a26d448f8dd701ca0dc44e88c7a864b098c1f483250502098c16a83251bae18cc2ad865f0822247c6b0837108fa16821f4c26305aa10441928e7707bf375c6b082818c66197c3698dd70ab6013c6b284cf1d82118473e86f884c7197c208832507be0fa413184c5081a0a0425142638852197c1f485550822195c1ef832505aa0a0425184ab09a202a40138262850315541408b1b0af2076439f442987d215541ef832505aa197c0278411099e39a4251847905022c6a1f4c32505aa10a41f443ed849219b21f4c46707d10e0e32f802707050fa6027832505aa10442518bdb05162cdc20884a317b612943bd86e107d20c3a1efc2d51cae0fb2134c04f0cbe104436d82690246266c05483df1b990fb61f6847d0cbe10442aa8657064a0b542518d6109061b6a242c40d1c81120e08e870b079215fa23ec573000911e620884a5051624a4051849488ef10442518029004a2c6c4944269804e09a21f6c3ed08cf133c16a8b3688c3197c31f8bc308931b4c17986f887db0c9416a83ed0853103459b43fb8cbe0fea206c6df0ef50fb616a83ed166d0fee6b086da87db013c208832509462f6c14584a505aa1dec370870d07d31dac013801f07610d76106855d19a90c9632f8324856b0ad40fd832c869319a43f389e5052106566b284cd099e124c0ca8a390df10b5632f82d4862b09b425142d588221662136c65f04d90ab620885f884db1574140426b894a029c0644177814e290a08bc2ad150502062ff8252809f045c04084730cb217240278682822f196408b8515139611845db804f8dba013c72041358e8e0ec4521801d1a4d045e04081770822045c09a83490c6619641be83710d5904d620886590621045e04081770cb2104409a85550b86195c027811706fa098e1b881230b4d045e28c851b022d04d609a84111cee04d4027851b04c60d5c3fe8ddc84c713341ab4135809e09ac04081770cb2104418a8bb9086218646b2835d04c609b416a8979024e04740e68205005204d21aec3151772013c407835c873305742d24315809e203c135817708ee19fc563816485b70854429426b81021964208826b0aaa170c32b812316bd09ae16d8c6302ee19641cc8477009e0c543428ac704d50e6632c86870d121b74135438384d21b6a16dc34905b6013c63181770cb20e0c6b083150dad0e0e027817705b6318c267816486fb18f472c435d82ee05921a4c65901020c9628c831b8a36057a18ac6dd02c90b9e42d86931109013e0408411009d00ee053803a85b711dc5dc8df085970de42d8426588223162040c0810dba23e4132865908220c446f74035882229e46b28034851b00ac32182da84cb020436e8e4084c711dc2088ca7008e09946ec847704ca)) (q (ReplayFast.packedGroup 6 0xad403f818f06a210440ee84370066020412d8d6503c217fc429823d0ab211ac2bf85ad025a26c20f0c08103ba063c03f835104b607846b284ad04fa193c6ac823b0b5a174c1478e0c84fb10442fc818e83bb02040c7817b00fe0d4412d84cf1aca13440278475056a0a9c13e85ff0c96193c2bf811b038e077215ac02900fe0d442ac846b027e06641068e04854f01fc23a8081031e0d4412d804f099e07840bd8d6509a212b413e864b0c9e11ac11d85ad0cd20a3e3f487ff0d4a0a740f8427d94d63b243228d030ab2044436b846b0df2174c13a82b4831f013c0c788f684b7104425280a5048908ee17c80a71801063e6f7818f03c3133c47c418f8822020425280a5094601fc0278245067a2c6c74683ef0d5a240c0c781bd965208ea0c7c04f0822128c03f84a5014a09147468b1b07de1ab4481833d051e0ab449c89050d6a19ac2ff818e8103013c04088f6810b03ec12089f081030204730808481030204042c08503c2096c59b81e10a3614640de82b303e106f620880850a2a01fc5d6847506a230f40198249037a0fb212dc07f06a2156437941e3854e23e20f0c085082201fc1a88c3d175a11d45e084a90a3201fc14783b0832b1714507811918250216027808511ed04d66b88ac90151021628d8519005601fc09a86c5010a1b44365851b0a3210440ca81e1069a2dfc12d81e30951096e1058657023e1de415e81f083c3065409a807f0d8a021436881e103c72cdc10481e283c3065428a804f00fe04d436280850c7e1dfc66c81e10da230f40198b37196609f20cac13500fe1b1436882cd010a273c59b4085899e096c35786b3010a072c30e41358a3614640158135099e065459b42158cbe157450d415d8cbe05720cac493099a013c17b8195192e1b520bacd71182a357a09ac135166e04d428d821502ea377210ac411009e01fc166825b0d820c4c09a82150a2a0b6c61e431392060c3e2ae8a9085b7393412480330ce21fc43a08191116e2344410873d11010b561de83b70a5505762e6815d0aba168a129c563120616940ae82528437164410d42cd826a146c1668ddd165e2abc56486b5166d0b3628c807f051e04d42088c3d07623a1215bc5d900220e7a147c01d069a091209ac51b0a3200ac09a8df084fb240c33487f10e8209245bd4255864e0cac6554245882210c46418c3c826b04d403f89db0d6a24e416082c3069a2c6209ac2f70c3204d40cf8ca283ef00cc1248671037b1fc43a088b711a2208454e8880836723340d988b3153a21f209ac51b0a3201fc042893903e10216208834d079206f4254407f826a02141228485010a01fc2628411123e2bb207bc14916f9021604280f700fe10440fb40f784aa38fc027807f048a021412a80f7000623e420884cf0eee39dc1454255962e01fa04cc4111b221292042c2551c8203dc122800300fe104426784a5055a128c04c83ab0146008449086b5010a0a745ed89050e12214a12ac24500fe367413e82f104a909f603f82451b3a0a0c13e804f0df201fc147863917310a3e03f82451b3a0a0c0278a6b0db2192c17c8c9500550a0e267861305050a264e08e4084fb03dc122807f1382000c0128e4101331044267830f1cee0d4c04c8a0c84db1b845ad42699ace130a131c51b0a322b92122c04f11ee03dc27685151126239c45b85b51461075e36081d6834f16d44494083910222dc3da882080ff23bc347807f0106103447c4083810604d602788f6810704d40414127920a19b43f487ff11f2214c6398ce30bfe257459440858ab204fc2bd408381ee104403f84a319ea129413e807f0822128c252826901060ab472082f1014a029c106802b07520e42041c08501063902042c0f70106220402786f904d2104403f84a3094a0294053820d00560fcc1d48a6b0db2008432582dd050a0a3c1368bdb08fa04fc484812b1b7a053404281270cda1f9c49182331bc222da042c66d0fce248c64488528107013c134841100fe129425180f70106000c0428263186e3a3458d8bcf004e069c17d86da834f121c1e2864b0c9e377c092801b017a069c440824502822552122c90515c604ec095814d10da19b416f8926824b26fc01086b5038e15ea042cbdb0489020e03f877b009e09a420884a5094603dc05280a7041a0a2415b86c3050a195c35a856f0bfe26fc1458c3f1772175c5e08125010a020c0c48252856f0a4c49c83a900550a2614489750d6909a603f82691be20ab6370877a84fb198419f845b08c62fda134c02900fe03dc02782690df20ab4330827d15090ab60278269082201fc2518029163609b6145826c84d300a4208807f09462c6c01284a501ee013c61f8bb9125200cc05f82f7033e328c025846304d226fc2ac857f0af204ec2ef426985ee240c33487ef0faa239c13486251cde161a134c6db0c9e2bcc0944263882230f42188e85090e01142ac873e846f25946b341f1841a00ac0cf81dd92d20a4a03fc07f099e2cdc03f80818926359428c8969121901fe03f8081166d049e1308bfc8103013c47b80811bb61b042088855010201fc7348ddb0d821b14364851b0a32104401589670246049c482888103de07c4436866d05be1fcc3888e1710a501fe040851b0a3203dc027826311ee01fc61683531bba0294010820d027e00ac0cf89690ab22ab42bd8293046e) (ReplayFast.packedGroup 6 0x88c09c82768183146c28c802b010201fc07b834d000a030428d851906a2013c208863b1d122c9c10581170c4607140e581c9026a1b043678c9b1c9a06041138111066629c2060c4111a6e1b0459340358b7a20ea002c081000a00d4051c411157605ca01ac081006a028c05ecb871c8102a64ca8a788147001403f8411014602a4330845f1c9d02a60518035009e01fc07b8351000a0344481834d067a0204576855f0056363c31d815d026a17dc49a864f004204442ff81c5039204ac47b81151d52274413a832c814700d40028081009e028c330802b0c760572051c07f01ee0d34232802108ea013c1a88035000a0344481833d01022bb400182cb001e157c01588f71d3e38342ff80bc806b013c03f80f706a20014068834d01021044267877b094a0ab401a80a70146000c01089210abe1ad4743829d0386071c35f8657024602a413981850be502a620884cf06a2240c669854300662e7454188f6806b104400284cf055a129407b80d100fe0d341a8833d0102013c054801b014a119406080350d6a17fc22f890311ee045633487e90fce1f1449181151ace22cc40e884f10fa21a40298a40822b086c42640a980420a0c05440d180fe0d341a880810822197c1408dd70ab618cc48f8e3b00d62f943b24005809e020407b833d00fe0d440c7800504c6240c28d8519129218ec74485ff11ee19a405ec7e90f8a09a44734005809e145403f808101ee063c1a889030a36146419e8411099e09b405e8195000a09cc08a8435072a034414685f281a3133c208833d06a2240c08a84350d4603444908e88822b00cc50381dd032e1ad42ff817881a30d4419e842d072a240c13988f7005619a43f389230fd21d843e28905022a06842af8e890bfa17fc24f80d1053a074409687e310a63a6410d81bd0fc907462b4821310990016027851501ee065404080bd04da01fc1a8818f12060cf400283930bfe2f3c01981dd032e05e60bc81bd846e19a20cbc2a310f90656267807f0102146c28c846512423aec357418f8a36146432f86330eca25241c0821481ef03dc7308b17010105ce01383ad1a21057622486da81ef03dc040807f009e104448f84a3094a0eac1e1815d1c9a1dfc5e88c3d004200cc0b78dc31ac2375c2af820b027a066c001837916fa36f40958cd7073e05340b98c9b1b5618940ee817911ce09243e7416f804a2704054415d81ee026403f40f781ee020408bc9490c76157c3fb40f782de1454040807f0822057408b8e4d0efe30f474283ab07862ccc01080f70a361464040807f009e0adc0158181832e157c1058aa0826b007400d86231d11045e4a4851502ba05bc2088c3d1d0a2ccc1e1813500fe013c0c7864b0d821b3c0c08c3d006610442188475048a281c0628191002209d41cf83310b5a23dc4568a5f10a61a4c08b885a8323174c57a418f810205bc2088c3d00fe10c423a804f026a06042ab8657048a281c08e857d0ba6344c5a0885303c61c220c0c0810c7601fc09a851b0a3210442188475187a2f040c0824482bb05744a44181803606c4744415d810218cc2ad865f00fe013c2088431128606540ae8123100105be28c8aed010104d628d85190a2a020403f804f0822133c5dc8c3f08ea02f474283ab026a05bc3bf89211ae105be136816f0aae12540658bbe82df00cc13684ed120605bc0bcc8d310de220c45c873d104505be33487f10e821f9c4f28905032205bc5158db682df212c4088849010a211209ac65f0c6600ac3b28389042902f60eb8178810301fc027841101021314282846d136a2f7420684a30c3204d458d8005004e10141f785490a960e8c37380bd021e30ec0078df4826b0204247807e8103013c47b804f00fe063c1a8808102de06040e8834d026a0cf448181bc83a3197c208830e826b104426784a50946395409a418f831e06040b78081099e30fc019807f17a20ab466c824903a219b20eec2ab10f507463f8874103a106060c7807f03020d440b780810822133c25282ad09462c6c3b58027003602a20d9c5c50aaa11aa0c0c181099e063e0b78b36830301fc040809882f7099c588409988223a7404c416f831e05bc0bd81810412359415d823b056a07c20c0c08102de063c03f835102f6104425184a5187a060400f82b5076106062d483c902fb0504649416f809e23dc0c7808100fe05f41a681b30c3205bc6b2842f030105be03f834d057a082402784110946177411e83b107e6066409e8a6b0526073464f864b05e205bc10241b3831e01fc0be834d057a0cf4104820f01020dec0278411082e133c25282ad13b6128c72685dd159a17fc0e483b107e60fbc0ba8d73120e10cc356803302c6240c33887e90fe21f143a081b31ace2d4a0bec18f041201fc66c81e10c3207746b284cd0476082415d81f7033204f40158293039a327c27b82f1040a05f4215817f19e507de17b8e2083bb078430c804f0102063c0ee807f19b2082420884a3078607dc00f82bb0e160ec40cc813d14d60fbc64f81cd0c960adc0b7c16f1d4108f60cf8c4e83ef104425280a709460f0c61e807f17a23364104804f0b520ea475682b712d200ac0f881590272067c159812b0df2192c36b41e1809e02040c781dd120601fc66c84cf055a2f440fb8c3e83bb08244ee418f809e23dc040818f02f601fc1a8825b1aca))) (q (q (ReplayFast.packedGroup 6 0x5e402a815f0222241433687ef0faa060420986610bf20bdc60b8625005201542098661011e0094481858706be1e242288d5300be175c03c807b14960a3441d4181801622da0bcc055011e239a0b7cc410b0a08c2005c16f001639020b7c00b0eb105b627c8c30801705b4005888110da02bc16c416d80aa002c440811185ee1b8415c86d70c9e08f2005c111001623a404ec025005218ec3058e888017045c005843d000a044438d81cf0d72122c48186690fce248c4f2816b11ce21b41218ab500020274220400189ea0b7c69f8001002d05ae33487e713ca248c3f787d5119a21940b6844118820f9427f4111822223da0afc209057e08f2088c9c1001600a402a81110ab2057c06dc8e7034e16dc06d883a82bf044417b8055060a057c0f385591946189408b89c104f2002c0e78029091619a43f487ef0fe6269c3ea816b11ce0364468885309f213d42c489df142a1c7c2c388930e9210fc06d809f00622db441d416b801619a43f389e50fde1f540888055060a057c312844111ce02742c4415f81d60bdc01486db0c961934327823d0d561aa4160819f0bba15fc08c8bef0276081a088c2f713820c1400580051206057c0f38ca30221057e4e082f7060a015400286db0c9e08f415f8111887a04420abc2430ce21fbc3f387d51246036469f41358db21b6c325864d1795036e2e98145010d02761b2836712c2110a005c7db110201545e1811711a2036c47b84f509f2002a00bc4f509f2090c33687e90fe6269c3988711016a1c7c3928749013a21b409a80170e3104d6150830d035609fa00bc66d0fd2269c00b84bd1745002e014843d0cbe18fc0f482dd0b02073c012855d0b5601ac0af835f0b5a0dec62086690fe61c443f389230fde1d5c3f489a70486015c02980b50046245c39487550e2e002c116815702d62dd45d140db80aa2f0c0f4808f11ee090c33687e713ca11041af8c7b11d1015628c851b0056036c02a89c11c7d036e02a80db000a002409a8c430dba23e209ac0050012156c32c851b0a3214540f4806b024f306c63d40db80aa036c057828881b7001428a80db026a13b402a89c10e3630bc2c682e7039e05bc416812706ce0d9448587e7124634fa093c127121505be432886910e2392448587e90fe2049c4d387bf06ce0d8c62f89bb0a561c1c16a85b2826b015406d816f0aae240c09a416f80aa270428a800501b61c6c0b785ad1206182c3bb8a0d1d3e214c096893d177e0a744828ac282df036c09a41658c162b6c50641359102059424586b9000a13b428a81cf00aa178c4e0871b0d4619a43f389e5026a248c45b88e714a60d9c1b28d3c82db23341b383651a7d059600284ed0a2a01544e083490e3504d643488610882110c1b3805902531cac48b40db91ee01542ad865f01b619b433485ad02da0a1a06dc0550a2a270427687e712462794440886d05220d7c63d814d14a6090c11640559be2015447486e105e60ae406d86b2824f1f9c4f284410b19015602a800502470234474405591de015434788f90192146c28c82bf03e1045e00288a480ab23dc28a805509da22dc440885311ce27ec3f3892313ca11042218515116e073c08ac2e3154d044633487e713ca248c3f787d50fd2269c3e281cf114a234445b88ef1102214c46e88e7142a2d3c1f2830b0e320b8c392405580aa23a2064c69d10d9015602a80c9022223da064c65f0a3614642e280c88223197c28d8519022216b40644111800a18fc02a837b0a2a073c27686690fd21f9c3f887c5134e1d844f287bf114a2344477888110a623741488b4f142a093c185835f0a6203dc068883a81ef04c46388419196903462e6839880ab015447440c191261bf446e40a98d6609ac35740558a2a13b417b80a90c4a1b1431f80f701b6015447b890305fd02a617b85190a2a13b400280c10cbe1b041bb80f701b602a406840f791ee220447c890b0b261f9a068c6b30d5e0a7416185ff137e04a447b89030cd21fa43f387c513ca214c446898f114a0abc12940c185ee1b5437c80db01a2030453d40db927a124c4b540d18caa12744b940c18a2a030417b86d50df22cd400284ed0ca6156447b89030cd21fa43f387c513ca223445280d10d520d6425c849f12e5034635a85ff0dfa224a060c5190a2a0c6a054c2f7000a02a437c8b010daa23dc44085d7185a192c5dd8126815302a432f86c100aa175a054c51b0a3214540af820d0bae177c172896681470094014865f1bae156c0354081801e061a03fcb4b0cd9013e17b890c800b020420880050a0a131425183ab009e01fc5ee840d136a247c23680a91876123c19e80a3170e38ec06d8b271bae153435f89030dce3a1c2ff882d1a2638e43f487c51ace2372051c0a3005502a604080050a0a26d403f8bdd081a1044262891f014600ac71d8dd7000a14142068411010213145c3807f08da26d406d854d0dce013c5ee88f71206128c1d58d4f0066241433587e90ec2078c75340a3804a18ec09a816e800b01fc07b80c101a200141a680810822044408a80a3170e02a42af8b270416066c09e86611b7a335c66d8164814703dc00280c1022a0204051802a822b020403f834d0222028c1a88411004a270431d8e890416188c0e581c90ef2089c21784a4822301fc0278411099e0ab46b88c151c9a2484024820b044e) (ReplayFast.packedGroup 6 0x1a9c1b68355164e1fe4482866d0fd2269c1254081810223a204ec413125a0b04044c9690c81020600080550016104c0444001800223da02bc9a70ec22a2c20d403b8c9a05ca000c09d10da1a4c00088f8802b18e401d4001802a000431c8055013a00ee05783ad1c3a04d2000c001116d005e09687a08003005402a809d000a005c3198003000239a42ab860b112a28342bc8905025a0cf433687e9134e1d84452841b095a2efc14e80b0800300540578015002e18cc481809d010218942f186b909162204351866900ae00ec3f389e502da000201dc6690fce27940b689230fde1f54434885b0076036404f8d3c8103001433487ef0faa18cc312885f1142161c1b38157015e21d200bc09d002a01540518117002e000c04085570e69020600a80af1102122c35c809d002a02bc481805700160bec06986a30bc621b4000c00111cd015e33487e7124602044664017802a045c051809d05ba02bc440855b0cbe090c33687e71246005c4f985a2802f090c33687e713ca248c2ad865f091623444368ab5045e053402b85ab06be0dc422085cd002e053c41d40a3802a02bc440848b0d72001404e801500aa02bc6eb80030db6192c005802b01a6229439a89030cd21f9c49188e701021a8c2f1886d0003090c33487e713ca00ec491809f045a055c0aa85850002110204fc2df05c204a2040c879022205ac1218080813b005455d809d002a028c325864d0c9e027c31c8b09123e29844a68cbc813f027c00a40a3802a2b2c0058c570055027e005838e813b002c686408f823228f2044c1770055019e38e87190e06019c02b81d4802b00546f8408785c202060aa822c802b015400a88e900631b8417882b90dae1ac43278c09127a33aa00ac8f711de22dc064891300aa0054473811711a219b43f38923006216dc2da8881112620ec481808101d6021c16e86c702aa08cc029808e810f002c47385b50b6e16b433687e713ca00ec0b687e9134e1fcc38889230ec2224c41d808105ba02d4116814d0b0611140298821001e0624130808910a5020648185ad001601540408645010d023e2d688931076240c410808705ba3224429826116c1021e48185ad01021b6c32580da806319b43f787d50c52220433687e713ca00ec0b687e90fe6248c3f787d5000a021c2c480d91496269c13c848b1076245c4b0895f0e8a08bc16e803110a6082415f89c5027239aa018ca15013e00c2043c08710a6082415f808710a619b43f389e5007605b43f489230fde1f540b785e500a6208404781530b0a258441d833b04c20d14110814711b9023e02b89190b15021e33687e713ca00ec0b687e9134e1fcc38889230fde1f543b08a1502de021c115808997ae2e3a043c1150b1500ee1b3803a8103021c36d83f3010224f452c85f88103129c2ac8080810f193432585d3028a1294040cab1014a26fa00ac00b00aa197c00a86e10dae274c73e4015802a23a2033c7250df6015c1f0403b89ea110200ac65f0016001401d82dd05f2020407585550d8e35ec6ea808704e2005445288d1116e220442980671041005600a84811956044c06280630a89021e0028209057e05044c28c53044211f413b8aa30afd0206002800b00760b7417c8087114a0dec13c86a30102234447b888111de237441d8d0d0486095c2de83d90fd21fcc3e289a70e22180c05a80890b7a095c3f487c50c061fc43df87e712461d841858c8901ee053c6b74089811218140d68a5081132e0c15881f30619020632f800b0b9a02040154087800a021c002803b05ba229444088d111ee23744498853120a0d1c2dd89f913f6399c20f8131026608443f784bd18961e442948dcf06fd021e45288f711ba224c1a385bb13f2107c096803318a502062ae815b02a100ee32f80550db618f404e8651011200ec2e2808714b224f201dc089013a195432f80550db6002c04780a70476271414d82950406046c090829d058600ec05c8081014600d647b803511b902e62d685cd014723dc46e883b06ea214a044c09d0caa194432f80550db618f436b800b000a028c044847d0056029c14d829502361aa42bf40a38cbe015436d863d013a0dc432a8651000a002c01580a7025e271414d82950762048414e82c3076a169c01d85ad0bc201940b188a511a222dc47b88dd1126214c4828669068e2a0c4c787ef1cce02e401c81330f222dd438c871506821bea04ec65f00aa1b6c31e800b02ee023e31e802a80bf23dc46e85bb1125002e02a8005001600240468659178618fc0f28a9f0da6023c209805f0ab6028c6fc85fd0b8619ec54983c90c461154252801b1a4d023e02a8005001600245e181e90052017c09380a280bf001400580090c7e01540468a9f166d002e47b8055011e18ec02f800b02ba198445b405f80be00a402a808f0c7602bc0af8003013a240c0c084130cc2305c16e81e903be0614473888111ba19a473d82430fd21f9c41d87c5124608bc028878908aa0dcc1c5838508d2061c0bc8784830b198420980050006228443a889f0486291c73d87e90fce20c43e28923045e01443c4845506e611a41c2838b0316061c1398179825a050c49e856a82bf0154047863b0016001432f8bc30ab6028c0f481e50b5617dc2d685ff0c1622dc1b686690fd21f1406088a48223219416f8878811f23a402fc9c11be2)) (q (ReplayFast.packedGroup 6 0x13640e58c7481ef101c59140eb89b210d206dc46d09b22eb206cc01b033a355206bc4d715bd034e327864d0092322a064c3d1044e39cc21784e4818b00cc023841d115502f62378a0a8163300c1748e8a815f24e46d2409d91f6024e34a86971181023e1068104810313f447d407b8d66184c55f400d896a003203bc6b10d5e0b0455f405594c2366201dc267001e00ec02a40738c6a302a02ac05500f601cc23a80ae80ab0154133807700662ba4078807308ea11fc234847b010216b400c88d111ee19a43f887bf011e22a445d88c7095e27da047c3870a5e230c27788b6810301dc019813900aa099c5748229065228f203bc267014601cc23a847f08f601da03dc05504ce010c0838ae880ef240c45288f70cd21fa44d38bbb083901ce02a8267001e05ec080807b016201546d48077001e099c02a8093008e00cc04e8a0300e6000406b8019010207fc0108403074a0cf41a788f7120605c2040c07700aa003c50182670126011c00080d70032020203bc09d001e17341b583a3080600840a181ff147901ce02a817b0202003c0398aef04aa2faa039c07300aa05ec078800f04ce024c0238033140602f45b080768103023c0c5407791a2240c062808100ed02f62d6807711a20314040c6690fd21f9c05e89a713ca020444c889b087e31b2062c8a7118a22e46b5808109de3072058c055001e099c0498047006602c45a483f507d616b42ea839d067a3afa05ec7e90fe2269c3df80810a5e0e1c45440b180aa05ec080800f04ce01ee09c8dbf005501ce02a800f04ce024c023809d015d018e29080010a4901560398063176a0274057805480f30f54272405580f202c4031805d00aa01ec2ea801900e602740558267001e02f406281fd03d204e40c140c586060acc6a140bd85e600ac50b820b062e364a058c07900f6175402a8019180e0bc459b409d84ce010c0838b0280f301ec2ea805500c6017400c8079003a02ac48e8e4080f301cc133809d1606041c03c409d84ce010c036809c80c702c4666810100c502c602a807b0baa00642d6807300a2099c00780b1195603c4086807791a201dc44c88a711361e94630407791a201dc46288b91ad613bc3dc8c6080ef19a403b87e68033000400c40b180e6099c0808b03008602c203bc9e500ed0206040841c816302bc6fe82b31c8102be09c820b0592379203dc05500e6099c007807b004e01740808b61199a340203dc073015e01ec058802b06d2018a058c1fd027228f2057c07304ce003c023813916c21f8c015806306d233fa04ecda11a3a0082039c267001e00ec03940779186234463088b680e711a4039809d00ee0bc46ef89c680ef01cc133846900ee027400080af0dc2027a057c33105ea018a04fc97d11f10276039800104ce028c234847b08fe014416482b312062da43f389e51c7e22ec46a8c61118d01ce1338073014611a423d847f00a2027411482c90566027a051c5d316c1027e48188d111ee19a43f389e5164a33ba04ec05108fe11ec2348147120622dc47b86690fce279418f844281030e1c25788c680f7099c0078b0307460e8408383cb00f336846e8802080ab099c007803b8b9a346201bc6af079e154a018c4dd182900be1048223193e012469840158d8a1b1c077400b996e31d406589be800b00046f340038482208a000c00300021414002800b0c722aec01d86d28017000c0058aed1c7d002e001800511f20004282800b002a1b5c0158001099200bc01b8e30800b000c00085050dce00140138029157600ec17d8c56800b000c00086df15da3902001cdef000623e400280010a0a00c41528001005e015432240318062097c01540558002141400586d7099200bc1f98e11050a2932018c0010a0a002c36b84c901ca38c44b78664802b0004282802f001607b436b40059bde001459b80010a0a00bc31f82a4800b0014000850505ee1b5c47c800b8c9a000428284c9158900166f7800380021b7c47c4001800a0004001808d1c81000e02a8001000a002454f86330245000647b80550006000400a841302e6002a00ac0031576002e6f8800b1cd2000c0008055002a2e4470e8c16802b002c00086610c61002e001805500162aec00a400b8102000c0008055004e002c0188b910ea6332460b40318102000c01380010cc2104c02a8031174219840028489077100c60018001006211a4762403180aa000c00086610102240c00284130cd21fa43f389a71246229401882dd00f21e24228805100f601cc74a8853057e0824111407980aa104c1f784a3095a052a018c0030002198402a8081120619a43f787d50bae00c4209800b182e18941fb88e70b121e242288a4b029a01e403d81891075020600080550cc2000c12f86e106fa104c1ae40038102000c00580bd0055000e02a800b0002104c330802b0006027c04082f5013a03a43c483730172001416e8b271c59000e02a80010102027404f80030cc2028c2ab8a0d023a2b3a051c09f0102240c00280010cc202bc005802b014626dc028805d0b7209ec71c40a3813e020402a89030002305c31280af00160274209866100560d7c05180b90b7238e43f98711016102e602e8c2a816302c453f8c291c5102c6433899f10d1028e1b9809f80aa002c00080810826198401580051bae18cc35d82f501d234843c484ad09a6) (ReplayFast.packedGroup 6 0xb241108101020e00ec0348bb500e611a4123852308b201e41af836d0646050408d8d6d1946024e13a866a80c3018401d825d018a1a9c0a28069176a01cc04e4061807601a45da80730592097433386b502ba2804110804309ca007c1e683d1078e03f4030811f00d2091c01d8667055e2b5433587ef0faa052c1af80931475052e234839b02821762030c2c9007609742ae836d0cc6046408d85ab0bf602ec030832c81fb11a41b4811907360e74037823b07f205042ec811f18f1031616481ab038a2782039c2c904ba0ad2034c03b04ba01cc0008069018a0b240e982b4818b07fc03940698002097423a8047041608940348a011b420d3421b843b0ca229841e38bc503c101ce062807302960b140344073818a01cc123825d00ca23ec0fa80fd0566386207ecad306f60c1433687f10f7e1f9c4f2892310120a3c457868d11a238646fb84bd098205b410f80fd04120a341ec8abd005603c40ed428f9c32296c1048ce883eb031447d8de7028a24f4723813d0e5d051616482c7198903160398081848e07d412e866d0fd2269c60382c90102082450080330086031414784ad02890a3e662809c828b296c56e40c591ae051406241f58f3e384a039c07303a71bb41474073980e11ec08682cb056e36846338e37021a0b2c23d82cd0076091c61d82b71b42319c16a802b080a152c40284ad04ba074c16c8033011e126416d836b00e607d216dcd6d0cde229216cc2090452024408d8ddf05310b566d08e3704120a32166c47b021a0b2c15b8da118ce0974086847b056e36840ed8e368597097428185070056043447d869905960acc43642cb90da076e1768ad903b60cb2034c20b00d10a3e164803b04ba043414742b58dc201e435881070389091e12382b4857726fc66142b7880e131c2a5428f8d62071619b81c50355087614781aa83a3043412e854d043a07442848407005636844fe42b5807620ea0a8c25d19bd033e23886df020a136465b81510862033c60782d2843b14343a64009801211bc374821c85630be432042af8b5a15e448142ad95f61af2155c65116bd0a9e069843906a6305475941778572193c67581770d610a9609c8cda854719a42578a248543315429741b1822e06c40ce82988513155c08b828913ad0a5e0108d4d0fd50a5605281a08527081456341678aae059a100c29704010a463768b5a851f007c00d84e8851b029c4ab40638e9e018c25142898b8a0062142c049137d08de27982368117022c3574281898a029c2838a1e84fb157c13e427f838e032c010427d8bee17ec1f983ae84f72cec324421d843a002213ac7ef0faa391c51d41a1834216fc25284a907e200aa0d0c0a712b1034e56082cf158205247598ac1085e1c8a064c1e30412034c56084cf0d4e0524064872281a7082412989db137e185402480d309ee068432b42718cc22a1436a82f71b8d09ae0f6844684d31b5436982f7034d099e0008d3a84c719846e38241017200aa06ec26101b9097e28b851281c7038c055425b9d36371c36b425788e62d72101c36d0826140461c40558406015464642558bda32fa0b6c9e502d9094e0a08b3c84971b9c0e84245800229ca0a5c4110295002e26c800a81e700040794241881e10ca11ec63314b908ee1b4846908b108de257862c846712dc1db8a888437011426d89f48213042410d41df866e077c19841178002351430588f8819b033456084cf0376045a118c2c913b21ac40668aff137e072449083d50c422fb4272422b887a149c2778211063d03f607e8792843f0bac57c86bc83bf077c6d841818002060210dc54d0aa6143c204421591f21a446a382118002230a012c025031104ae516812a840f1b740bc420584060b0449d8b6684071acc2718b7883ff07fc47c420181da01aa0ffc0010d22230a06ec04701b907f60008e1283e7032c0e3821f05a507a6002818083cf21fc34a888683cb214434a885883c735dc5608617191d063e362818f03c32cc447c418f9b1e063a0eec44b0a3e1b143b24145828a22aa0ebc863156621aa0eac209057e314c14c80bf022d05de1ea8a6102ed0746086847b0aa505963058557177a059406440798d6601e4358418585a206120e7c0431765070e0768062837b06f416782d1137e070a0dec6df0379070e55f8c748193032435a41bd8d621acc30b8abe834f143c0d3404d809a088a0dbc3f900c506ae198833703be08020d3c511005506862b88438832f082414c41958ca217dc1f985fa832318d4585418f8ca2104c0c5c5f70bfa0f241d740cf808a033c21a4145895e2322018cc8d006205120c4c29905260394180418792961eb20c2cac90d610606461817b8d3623ba0bcc69711f505de14a8c09018600820b9c8ed110e210455b887282e3069449b416f8ca205ae1a8819081d303a436d41638c9e08820afc2ef052505761048e1282af0a647094155887610e4207848682a71a4447c40d18a3a147c1b680d100550546023814f88e203aa0a5cd651c99028e13080a2828b1acc26f8b78826b387436a83f90dad04be56084271b1504a61e98430824f2ddc21d4123886210d41e985a8800f00042678006822f082415f8d81194504565a485b0816f2b0c2b28cb5042e02dc0db83be82271b7c63a80310d6104462ab8bc680f70714101407780ee24ec03d4105996e)))) (q (q (q (ReplayFast.packedGroup 6 0x280203ec20916b624845a18049063a314c08d8ca280c7133c66280a5041a018a004c6a909b2032c0e58021006e0f3c2a480e1001201f46da8ccb009501f62a480e101960084125804700fa0b4c07b826913022cca07ec00f194903ce429809300661944213857f0d6a04b414e80ef843219aa076c4e11582133c0cd827c81c7194421a40dd801e09840e780dc818b012c21c4097812e234205ec81709de206205dc1a70a9d02e628e8240815b1bac137409f8d4e352c490409d8d6a07345604097845622da030c84500c22122049c43b0e462b02048c04704c2244472640818caa0a9203cc1f30afd01ce4cc86b109c226ca037c475087501b607d8259139219c2003c411000e0c42034c8ad047220f2031c4110341010e37082f102ed00263268d4d02520082003c1e900c6001c32d865d0086193451a80f3101e02f4004865911f6193c325869910da0a0401581a31bc601a41e98021039606c465e861b03da1fea034c65b0cba010c3268a3501e60a0401581a3017a1964327864b048a32642fb83ab04fe09ea031c0070cb61974021864d146a03cc40780bd0cb223ec327864b022e0d4c0b3811b04fe17dc3248c991c8d01866a48810800f197432d80f300c611cc03481e90cb223ec0858e470cba196c079800700c101a632684cd0fd5018e0f4865d0cb603cc034864d022e192c0368d6518b6018c1d580210cb2384c6ce80a5038606e2036c069022e04fc0b3406980d219646a340698cba196c079864d0c9607a426782930cea2ee45ed82450952184c09140078586193c326800705290186141802080871314079401999f20f1c13e400580d2001423480190406074c603401984ba01a400281d3021a11a45da803b0cce010c2808019056e082c6d0806100f2114c111822100de077c1d0854105ae3a92021c069000a074c02182b300da1b9c603406d83a604342348bb50076097410e81d080c3082c0a84043800a074c04f4005800a018402182b3013d010e12e89a1023e046c105806d00d23144002820b00860074030809080db010c00e8061000a01a45da803b04ba194432686550442088c0a0811b00da01cc080809301560da414c802b1c6e0bcc36d863b03ad01ce08c811b003e0074039808105ea01740af80ad01dd020633380970bb2027474d8081065902762348369047601bc67f409786da36b463c407382360074048406d823619540368073012302440af8e36812302ac03ac2991c6d01ce28e851f031e077a036c44b0caa19342348667020201f40558cff053238dc28e8dc705e617640ee8d86808709740218655044204f4504404380c201a4234825d00e6025c0368043012204042918b4900ea01f43908456812301b4034846904ba027404880ed08ad0276021806d00d201840398097176a11a412e805d0a460fac05c404380da0014034806100e6025c5da8469048e00ec12e820b012630e422c805d04460884504804300de04b40dd81c90292070407183a11ada0cb414c833d05ae19ac1818a690fd239fc3e28567063101b6034806100e6025c002846904ba199c1b480bb013a041c010806d08aa04f40b1406d80da031204ec66704ba38dc07e805d00560bb404e40fd81221154076c0431c4e058a05dc25d0a460404076809d8de20cc204bc469176a097404b851d0176041c010840b018a01f404e83a4818b04f411440bb9b8e0bcc28e8469176a097419681fb081600840218091089e02e61cd809d96c20d6a04bc66108d22ed401d825d150e02e422a836900562d84179835b08160e9403a832d03f6020605d86da80e701a4123803b04ba199c0398107004202040628661020e00842d6803b04ba199c6e381fb05e60cbc362866b0fce248c04b836d07021764105809c812f07ec12e8469012e115c0dd805115c207ba040c06101010316105809306da0e042ec809d8ada33b204bc22902c601b422b4073800a01a4234825d0cce01cc1b4838d012a025c02e8043005600840fd832d066e0bcc37840738b5a0184002806908d2091c01d825d0cd61f9c491807304161164028822114120704547832c80e709743338c070cc2371c1798331065a1b140fd8da71b7221542ec4061800a01a42348667082602746d0807900c200640398c3880c301a423480050002018404e8da100f22ed412e8b6106b60e6c71b841303b6097c1f34079800201a41058e37051a01e204ec061000a199c000803b04ba007c37881ab056638da049c46904161164036822280f30acc1b4802b05da067c56c4061820201a42098001000a2ed412e86670de201cc10583e700f20da40fe8061005501e620984691872116400c8075074501ce034825f0002001433386f104ba07f41598209106901861598834800b01a423482470076097433382c900c200042098005020e01cc03e806d1726006403c820b08b208841af823105760c8c08d8d6d15b2024a03cc469022a1134590407388260b243908b20800b0974002820b1401001603484130592097402180050416088415d80730d6a051425181c90be101ce164825d0416088409e893c800b0b2412e800504be0514490893d092207ec534832c80c300ec0348bb500e6057403082c900d211a401d825d0cce2804110807d00da01e41b4823b02322d241f583f9073a15d46dc85d880f3018412e8a0100da) (ReplayFast.packedGroup 6 0x20c436412987fe0752092c285019903a606e80e9081e117421880ef96ee1ad2074cbe70092360a06ec11f0d6501be023806e81a71ad46628b770092052a03ccc15057e094c30a83530ab201e421c40d18416331402480cb844e03261118139025502e620780c8805f0afc4ed8cc50c2200bc024812b027213da039c0b903ee25a46e38dc91d61006e359840f0cc2006c0958b208037103c330830f0035001e06981bd019a15640038049137e35c435a835300f101be1a6806e80e304a4143812480bb05a402e8bc10342067c1e2853680bb05a421a84390a720f140a8404b8af215fc2d6812d01dd010608080408037103c22f81530416013c60a8143044e012c00d404f8c3a032a025c1530dc2117c330840f01a204cc025804f03961aac039404f8a3e02e40f885f280973054590401b80361b7c22f8661081e246c22a804b00e200ec1838ec901d1012e04681530dc2012c1058c15027a04fa025c45f0cc2103c22a801b0066084442980010096037402e81610156013c43640718036198420780d108aa012c007816100e204dc0ac81f90305037601a8843150503466e381f903260372039c40f02a601cc5e984350d6a35c4019829d10a602340008a8301c200d448d8dc90c7e034206ecdc70d921b1412840cb80422b0421a80cb0d6902be34b80dd015e0ae472340af9c8e075c34b81910d6a07646118cc50c22029405741d78d2e06440b4819f0d2a391c05281d683b31a5c06e819102d21a5472382b91b660fc40e281d7998a23ba06ec19102d21ae408f86b30d5e0a7406e8e4700020994045870903c9075634a834283a706845978150832b067453b8db3032a28e20d1c1a30c7617da0e8c4ed02a1073e2fa816b0041073634b8190838b02940d041c39d0602320e0c16f13b506ee0cd818f0041039e0a880e7034106e65bf8b1b1bda067a0dbc4750fd5047634a811c836b084434d811c815b20ec2e08892811302b40444129848608fc0944009801236320bac01f02e9033612980cc80e71b8403941578cc6055a0d9c01b0d9902ae24580aa8363122c20a41ab89160eba0d2c48b0765068625488c2833f1294461419b89aa230a0cac4991185029605288c2814f029c4614191899e230a0c7c4d31185062e28388c2830f140c46141778a02230a0b7c4c9118505b61d688c282d70eac46141698822230a02bc057172900260048cb680b30164553403789ba00da060c0c10119059e2368296819b034c066415f8b5e2942012c15f0049058e32682aa82c3103c131415d88ea086a0abc55b0321035e23680d682ab244c046415389c22fca06ec0dd0429054625188c2829b129c46140c980920322000c0011d1d00d60008034829700040aa414980020aba02fc00100bd0516000828a827f00046b94133800229c2095c00104ed04a6000883c824b0004441411f80021bda08ec00111e1045e0008272822b00042ef410d80021782070c0011205032621a843908be2dda061cdc70d922bda050c5bb1749000e00082490006220a046c00111ed001e15f80c88003001c4368001000e384a000c0011a71006643b87c11029001e0f48007011a230c0a98007011a157c0d280191276248432081710186028404581610dba04340704019800e02340d288c30032081c3574007800e230c08a81530dba081208ac0071a8104363938c4c805f0af40174107895e2342072c24f1015037e50a8b4f0dfa27e40da860881bb0afc60a861111d1033621c82a706a615dc6b840c5829a31ea05fc0471c79010e15c86e105e2010c29686d5030e06da05ec661142e1adc12d40ad834a065204cc9210d5235fa049c0bf18a502463b08b81134e1f1412a809101261074495805714a20aa43044093883231bc3d940919512159c09987b280ff0afc474401d803a11c40228cc080eb32dc6c6846d001203aa01dc03b08ea0374048406988ba142c4dc8bb7150d005611783090541002e086800a802313b42788d650131002e2e2855500160d44507811d19aa17142aa800b1432275c00889bf06a206cc56084390c2a11d45078049023a046c13f8bc102ad00462e28351141e05042e285550016286423a801106a206cc50789d70232046c08e801517da076406240158b8a15540058a1908e637141a889d7051200542d2836b0315005631a865715e216741cf400b86a206cc2e28a0f0aaa275c32684110232046c609800b00d2024c21d8d4d17da0f542738633002901a623988f708e611b42e2855506a2283c0b789ed0c9a04642d3806908ea0d7c035c4111aea19b43f389e50882111402980bc802b195453080c300e9002e211864d02de0d442e28a0f13da046c32a812d0aaa275c03581070c2a02b40088bc1179201a400a829b0f16002c4298033129e085c4b1807e80d719342088c070b8a03340f040158846109c0b783510b8a283c08c8c13130e10442aa89d7040201ac00a83a50022041c022816903c1005606f80e504d6046c50e840b04fe153414c801505fa309c71b410d8ab205aa056c7f5015a095a085c435086201141a985590249041e4df804501250406016822e81ef04c466e40e19c1e062a066c0010ab618cc2d185a106d604840c5407d8caa194464883630c4a162c2fb814d0255018e164826d05222d6c6ca820900c601f47018ac1033a2bf40ea831d019a)) (q (ReplayFast.packedGroup 6 0x2794491880903ce1a5445a85c708820b8c10f86bd055a0f8c011862e804b00940c8800700c211d401381e4804b002446840118322001c06e82c112720d34008400b91f6007c005401d896214d2009c11f0409002e70988fb011a07340038009023e1acc14e805f04ca10e4019820503ce07941278a828013002c36f8009081e1984034400980161b7c26c8c75020a32dc108801308da01d4004843b01c619341a8834d181e04d4010861d0356031c2a685110e4e1c4a009c00b09b231d465b8211002600740da401389b2002c63a8cb70422004c00ec93b00371a7c436401380161b7c26c8c75002611c400d89bf0c2a042200dc0cf0caa11c436f84d918ea041410880070c3a02a456483cf006e1524081850f034e02ac4b489728027001c00584d90dbe070c33687e71246004c6bb80828027002c65b829d0dbe001c42984d918ea04140e1805f0c3a02a456483d3079e2fec4c78709025a1944326865504d21ebc59d80ba8017023447d801b002611c400381c309b2002c00e80250052007c26c8007029e06dc0198045004233140e3829d15562a0c2d680e101fa00d2014c01f004f08140db809f1af100960038852801711c400381c301b6002c1a8815d137e19440a480f2803b391c00f80070036004c23881c309b2053c0db8431008a24e402786b5039206fc106866d004a062404787e70052202424d8b1b03a2093200dc08d11f6136400984711bce0074723860b177e001c0e1801b127210941a9813b015a03ca00ecde70026019400381c30a4e105c02f866b0fce1fcc4918711004e2164443801d016221cc210829f0eba2a0c05980ff0e66010200ec47109b200746628921053a2a0c019843b01c62f6c65040279bce004c72384d9003a331449089390d2e05ac67c401f8d2e05a200dc43102160d4c2b98d7880270234003801302f2006a009c8fb07da1f9c34b8923005e004c23684d9000e05a40758bc10342067c0b6818b0056007c01383ba805f004c236800702f213640b4843101d600665e080ae802702340bc80070386136400d866d0fce248c0098019005e2efa00cc0070386006c33687e712460064017c027003d006600980070386006c33687e7124613643598cc50032007e723801e803305a40e280a517b614dc0cf4013800e070c00d866d0fce004c013812880270064003801b02d2004c08b81c309b21acc35a805d137e185c0178bc1014a048c21c85390ae615dc0a883b1005201ec0c680ad025500be0b4819f015e14da013c16909b224e402e896f181e2f640d04019800e006400dc16909b22f9c0bb8bc1033d006645b805f1c721f9c491801910a2207c47a80530b8e3a5200cce390fce248c6ad869503d5001e00382bf1cc6001c60a84e10032301445b8155000e023460a84e100f20064037802700be006c33882bf11d21f9c4f2892304222344636835f045a03145b1401b824e044a00cc007182a0afc14e808d02aa009c108801b005e054c00c8e630075006643c866d14aa006201dc1a911a100be0038c150036138403c82bf053a0234731805f11a2220403688208037009c0038c1509c201e416882bf011a055436f811300aa0f3c00d8bfb00be1174095402782f2009c0038c15057e1384168816902d6074a00fc887003e209a013c07f000d007e43987b51179006e60a84e105a20b3c1a6846d02ce101c0b48bfb0d520f5c0d283f1004e043c06b4007811a01f4003804708ea082c0668227017e04b4040807d000e082c0238227025a02fc0668475011a055435a843b0bfe0cf400f4007800e006c02a86a701d9006e01d8007198a012435a85ff177e02340aa802f00e602e421c833d0416089c4a1812d01c2006c338881b11621644492403b800e3314024805500fa047c23680c901d5007e01a88dd003726742b4400780fa023400f8007196e006c0238475041600ec668812d00d602060978437067a00d471a406b8416011c03786b502ea187200dc01b003e001c03e809900e61ad4035843880e71954065406b869a020430e401b803e01f400d8ac100d61984105807311d1006e00f800700fa006c035c01f196e00cc0038211011a055406889e500d600d433887f10e820214468406b803e32dc03e808d000e0554069820b00d5034e06880e10ce21fc43a08211006623444f2808580321a6c40f8085116901ae32f855d0b9a3354035815b0fd903463f383ec803f007c0bc8190803f007c03e80d11c99007e00f820b0195032632a80c91afd02be0d08b7f033d023e0cc808f004a02aa00fc01f011a02bc47d401f803e136403e846d02f205a407381b90861007e0aa808d09b2276c092807d0092007c0b380d182f205a200fc20b003e04f40cc808f004a0624055802902d20ec424d815101c213b447d86711346093204ccac10103082c040407d80fa0264560861301d902660c0807d03221a5c6084081827a089a03ec0e901a2034c0688cb7042203a45df86b500be01540468155180a19c43f487ef0fce1f143ea89e501de05146ba80990102046c08c810d02c604cc44588cb00fa2332077c0e9177e03ba069ccb7177e034a068c0e9177e1ad402a811f024e0342099cb6318d904ae33887e70253248c04140e983020374074808d02aa1ad40928127025223ea093c04708e2049a094c05f0ce21f9c49181288107) (ReplayFast.packedGroup 5 0x6c44a140258012000c00e81070421008e15f8209056219843938271018606bc0158943004624840444023857e055c08c809302e1007e0c08002803b000c36f8031030a23a408986df04220afc3598abf037e328c0cb82f90155005e200803f0e721e5a009c7f10f7e1fa44d384af16e63702001c00311f6379c08f86970d3221b4045819b031e24e45bc400f991a066c0c78d34801712ec01e4009800e2292001c00f001600240e18003014601c2004c08d001e002c6f380090026221c33687e90fce1d8449180170b8a174c0b9401790e61ddc506801710b1004e72380099bce003c0bc8008801f003c47d401187b60f744f3400f9c8e02344408de70bc6149c00386a3114a23740078853000219b43f4869700220384048400f9bce1a5c15f816f0382003c66285eb014a065a007c1c10c26003a005c00b011900462ad816f003a004c0c5818701b2004401582c3014a0eea005c8fb00162202009c6370c6a004c0c5802a803b05bc2ad801301b2003a009c6370c6a00ac053814d02d617a46bc40119242073a007c97f02d624e4010800d814a05c2005ce471ab6379c003815500161a5c004c60b001233e40b589388017178c3518893114a23741a3805f0cda1fcc38887e9134e1f1405a870f11ba017c44989f9018217b40d68608801305bc35a4007811a0024133800b000e00244298001001e182c07a8727001a1094158812d053a2b0a007c181001100362ab81e310a6003456080d90d7e0c42006c5570c161ad414e893906a610e4019804a80130024005811f13aa078c474400b801a099c005400d811a002c004800d1aea001c000866d0fce2794108800f18da2342007c007001a003c004800b0ca219346ba80010cda1f9c49189e500220844468888111ce318404380588023001c0008633168e25fc16e896907de27cc2d5400d801a002c108817b0cc20c42007c1810015003604688b70012001c000866d0fce27940058211002211041af88530026234463080510fe21efc3f4876106f62374440869b01ca23bc102801d01c2239c27d800d104211d4013809f16de29bc2568ac10d5620ec09689f70a56067400780f107fa027404a817f0745007610689428027023444088dd0022001c00480010016017c4688853116e19ac3f4876101ca1fc43df87e713ca248c108801911260d845b58012803303e425a89f680270b8c03340118012025a005c8fb1c8e23ec00f800b11f500363f887bf01f600740068be10a65002e0048013023a1a5c0058009000e064400980290022117c5e8801908690046004800b002600440118024805306dc49c80dc8047001c000866d0fce))) (q (q (ReplayFast.packedGroup 4 0x84442988dd0cda1fc43df88d1046e1fa44d384af171a2d9400587610f8a1f9c2f18b4d01be015c07287190e021cec3ca8011087a016c4918014802319b43f489a7169a12bc3f887bf012e22dc00980110a5500660018211003e006c36f8076802f023400180170422001c00f860b0aae0074004802500461ddc2d686690fce248c00c84af15120cf45de81470d41009600182110012001c00b801f0c1600740de8561004a1ddc2d686690fd21f9c3f88743124627943df88d1095e0a8c544833d02222ef41d3814700e20454419837b18da318461984ef13ee0ce406a802d04661234059834b0d3e026c3a5878e804b000c00b801f037a0afc104814102c9008e33082bf011223f200ec5570cbe18cc11e85f70242304c725817c8033000c00b81bd11a1005e00b82670005005e46e888100120074001801f0422009415f820905621c9c00b866104e2030c01181af0db6038401582dd0cd22a243f487ef0fce1fc41a289a70faa248c3df841d0066314c09688d1046e08240198223046a0f6413880c30cc20404473815f12be17fc2c58cb901122a5200bc0090006007c1088025041e00a448587e90fde1f9c3f889a70faa1efc01380e1083a2d3405088e7116e279427787c1186600641f28bb1002d00a600e88d0804f000c1048211000e) (ReplayFast.packedGroup 3 0x1fa43b08697001e237441d88a510a603dc410400f80020ae4104800f0012066c0c78021033a2bf40cb831d0099003634b81910011002e61186971c8e001e003800980020ae40068cc4800f000415c819b031e24844bd802080072d54000c08d1102000c00b88530002002c33687e90ec2001c4d38211001212bc20d833d002205ec5de812d04260aa414e8a2f0c16155c6cf80390fe21efc11b8a150fce248c473886d010e068c5cd83d9056200aa008c0030422005c000866d0fd2269c004800b095e106c19e817b000e1554001860b0c6629245de400b80322342003c08d002e006400180070d46007c00088a51102)) (q (ReplayFast.packedGroup 2 0x8440bd800500021b8410880bd0006010c00d400591f6308c34b80051c8e182c00080090376063c2ab819502da06ca002ce47184623740058001000e0014031872f1126229409689f8800f237413c8001060a1a8c0e188530d2e001c01a8e0d10761fa409887c50ec202da005ce471846002c01a800d0cd2) (ReplayFast.packedGroup 0 0x10a808d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h81 h91 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1212 u72 72) u120 120),(R (R Z2034 u8 8) u56 56),Z2758⟩,⟨⟨Z567,(R (R Z4098 u56 56) u120 120),Z567,Z567⟩,Z1455,Z2270,Z3098⟩,⟨⟨Z771,Z4167,Z771,Z771⟩,(R Z1585 u91 91),Z2409,Z3320⟩,⟨Z997,Z1828,Z2594,Z3613⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4028 u56 56) u120 120),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1317 u122 122),(R (R Z2143 u44 44) u58 58),Z2804⟩,⟨⟨Z609,Z4117,Z609,Z609⟩,Z1483,Z2320,(R u61 Z3129 61)⟩,⟨(R u81 (R u65 Z830 65) 81),Z1622,Z2430,Z3378⟩,⟨(R u81 Z1043 81),Z1849,Z2641,Z3713⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4047,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u27 Z1381 27),(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2853 u120 120)⟩,⟨⟨(R u70 Z667 70),Z4135,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1516,Z2342,Z3243⟩,⟨(R u81 Z880 81),Z1696,Z2473,Z3437⟩,⟨(R u70 Z1095 70),(R u6 Z1925 6),Z2667,Z3763⟩⟩,⟨⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z4080,(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,Z1415,Z2252,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z721 71),Z4151,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1539 27),Z2372,Z3294⟩,⟨(R (R Z949 u67 67) u91 91),Z1748,Z2541,Z3564⟩,⟨(R u71 Z1146 71),(R u7 Z1976 7),(R Z2699 u120 120),Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3880,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u121 Z1249 121),(R (R Z2060 u72 72) u120 120),(R Z2777 u56 56)⟩,⟨⟨Z571,Z4102,Z571,Z571⟩,Z1462,Z2275,(R Z3102 u122 122)⟩,⟨Z778,Z1590,Z2413,Z3331⟩,⟨Z1001,Z1833,(R (R Z2616 u49 49) u59 59),Z3619⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4032,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1321 u122 122),Z2154,Z2819⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4121,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1492,(R Z2327 u125 125),Z3199⟩,⟨(R u81 (R u65 Z837 65) 81),Z1627,Z2450,Z3385⟩,⟨Z1057,Z1880,Z2645,Z3719⟩⟩,⟨⟨⟨Z466,Z4053,Z466,Z466⟩,(R u27 Z1385 27),Z2202,(R Z2857 u120 120)⟩,⟨⟨(R u70 Z674 70),Z4139,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1520,Z2358,Z3247⟩,⟨Z889,Z1710,Z2482,Z3446⟩,⟨(R u70 Z1102 70),(R u70 Z1941 70),Z2681,Z3780⟩⟩,⟨⟨⟨(R Z552 u44 44),Z4084,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1419,Z2258,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4155,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1547 27),Z2380,Z3302⟩,⟨Z976,Z1777,(R Z2567 u58 58),Z3570⟩,⟨(R u71 Z1153 71),(R u71 Z1991 71),Z2729,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4016,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1286,(R u121 Z2096 121),Z2787⟩,⟨⟨Z576,Z4108,Z576,Z576⟩,Z1471,Z2304,(R u61 (R u57 Z3111 57) 61)⟩,⟨(R Z787 u72 72),(R Z1612 u64 64),Z2418,Z3339⟩,⟨(R (R Z1027 u5 5) u17 17),Z1837,Z2621,Z3656⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4037,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R Z2164 u122 122),(R Z2830 u56 56)⟩,⟨⟨(R u6 Z635 6),Z4125,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1506,Z2331,(R (R Z3206 u122 122) u125 125)⟩,⟨Z860,Z1636,(R Z2459 u64 64),Z3410⟩,⟨(R u6 Z1073 6),(R (R Z1901 u69 69) u97 97),Z2650,Z3735⟩⟩,⟨⟨⟨Z474,Z4058,Z474,Z474⟩,Z1389,Z2217,(R u121 Z2942 121)⟩,⟨⟨Z682,(R (R Z4143 u56 56) u120 120),Z682,Z682⟩,Z1526,Z2362,Z3257⟩,⟨Z905,Z1733,Z2486,Z3488⟩,⟨(R u7 Z1113 7),(R u70 Z1949 70),Z2688,Z3786⟩⟩,⟨⟨⟨Z556,Z4088,Z556,Z556⟩,(R Z1423 u91 91),Z2262,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z739,Z4159,Z739,Z739⟩,Z1564,Z2385,(R Z3311 u120 120)⟩,⟨Z984,(R (R Z1794 u67 67) u97 97),Z2577,Z3577⟩,⟨Z1163,(R u71 Z1999 71),Z2738,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4024,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1295 u58 58),Z2135,(R Z2800 u120 120)⟩,⟨⟨Z580,Z4113,Z580,Z580⟩,(R Z1479 u125 125),Z2311,(R u61 (R u57 Z3118 57) 61)⟩,⟨(R u81 (R u65 Z821 65) 81),Z1618,Z2422,Z3372⟩,⟨(R u81 Z1035 81),Z1842,Z2629,Z3707⟩⟩,⟨⟨⟨Z431,Z4043,Z431,Z431⟩,(R u27 Z1377 27),(R Z2168 u122 122),Z2846⟩,⟨⟨(R u6 Z651 6),Z4129,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1511,Z2335,Z3211⟩,⟨(R u81 Z873 81),(R u1 Z1644 1),Z2467,Z3420⟩,⟨(R u70 Z1086 70),(R u6 Z1920 6),Z2657,Z3758⟩⟩,⟨⟨⟨(R u27 Z493 27),Z4062,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1394,Z2221,(R u121 Z3026 121)⟩,⟨⟨(R u7 Z704 7),Z4147,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1531,Z2367,(R Z3261 u125 125)⟩,⟨(R u81 Z925 81),(R (R Z1743 u66 66) u97 97),(R u121 (R u81 Z2523 81) 121),Z3515⟩,⟨(R u7 Z1130 7),Z1958,(R Z2695 u120 120),Z3803⟩⟩,⟨⟨⟨Z562,Z4094,Z562,Z562⟩,Z1428,Z2266,Z3087⟩,⟨⟨Z755,(R (R Z4163 u56 56) u120 120),Z755,Z755⟩,Z1576,Z2389,(R Z3316 u120 120)⟩,⟨Z990,(R (R Z1798 u67 67) u97 97),(R Z2588 u122 122),Z3593⟩,⟨Z1190,(R u71 Z2004 71),(R Z2750 u125 125),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z3876,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,(R (R Z1213 u72 72) u120 120),Z2038,Z2759⟩,⟨⟨Z568,Z4099,Z568,Z568⟩,Z1456,Z2271,(R Z3099 u122 122)⟩,⟨Z772,(R Z1586 u91 91),Z2410,Z3321⟩,⟨Z998,Z1829,Z2604,Z3614⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4029,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1318 u122 122),Z2147,(R Z2805 u120 120)⟩,⟨⟨Z610,Z4118,Z610,Z610⟩,Z1485,(R Z2323 u125 125),Z3158⟩,⟨(R u81 (R u65 Z832 65) 81),Z1623,Z2432,Z3380⟩,⟨Z1045,Z1850,Z2642,Z3715⟩⟩,⟨⟨⟨Z459,Z4049,Z459,Z459⟩,(R u27 Z1382 27),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z2854 u120 120)⟩,⟨⟨(R u70 Z668 70),(R (R Z4136 u56 56) u120 120),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1517,Z2353,Z3244⟩,⟨Z882,Z1698,Z2475,Z3439⟩,⟨(R u70 Z1097 70),(R u70 Z1935 70),Z2675,Z3775⟩⟩,⟨⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z4081,(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,Z1416,Z2253,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z723 71),Z4152,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1540 27),Z2374,Z3296⟩,⟨Z951,Z1754,(R (R Z2562 u49 49) u58 58),Z3566⟩,⟨(R u71 Z1148 71),(R u7 Z1977 7),Z2700,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3881,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u121 (R u81 Z1251 81) 121),(R (R Z2061 u72 72) u120 120),Z2784⟩,⟨⟨Z572,Z4105,Z572,Z572⟩,Z1465,Z2276,(R Z3104 u122 122)⟩,⟨Z781,Z1595,Z2414,Z3333⟩,⟨Z1002,Z1834,(R (R Z2618 u49 49) u59 59),Z3620⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4034,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u27 Z1339 27),Z2156,Z2823⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4122,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1493,(R Z2328 u125 125),Z3200⟩,⟨(R u81 Z840 81),Z1629,(R (R Z2456 u44 44) u64 64),Z3386⟩,⟨(R u6 Z1060 6),Z1886,Z2646,Z3721⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u73 73),Z4055,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1386,Z2207,(R u121 Z2936 121)⟩,⟨⟨(R u70 Z676 70),Z4140,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1522,Z2359,Z3254⟩,⟨(R Z897 u66 66),(R Z1716 u2 2),Z2483,Z3449⟩,⟨(R u70 Z1103 70),(R u70 Z1944 70),Z2682,Z3782⟩⟩,⟨⟨⟨(R Z553 u44 44),Z4085,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1420,Z2259,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4156,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1552 27),Z2381,Z3303⟩,⟨Z977,Z1778,Z2570,Z3572⟩,⟨(R u71 Z1155 71),(R u71 Z1993 71),Z2730,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4018,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R (R Z1291 u25 25) u58 58),(R u121 Z2102 121),Z2788⟩,⟨⟨Z577,(R (R Z4109 u56 56) u120 120),Z577,Z577⟩,(R Z1476 u125 125),Z2306,(R u61 (R u57 Z3112 57) 61)⟩,⟨(R Z789 u72 72),(R Z1613 u64 64),Z2419,Z3341⟩,⟨(R u81 Z1031 81),Z1839,Z2625,Z3689⟩⟩,⟨⟨⟨Z421,Z4038,Z421,Z421⟩,(R (R u27 Z1347 27) u59 59),Z2165,Z2843⟩,⟨⟨(R u6 Z644 6),Z4126,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1508,Z2332,(R (R Z3207 u122 122) u125 125)⟩,⟨Z863,Z1637,(R (R Z2460 u44 44) u64 64),Z3413⟩,⟨(R u6 Z1074 6),(R (R Z1904 u69 69) u97 97),Z2651,Z3749⟩⟩,⟨⟨⟨(R u27 Z484 27),(R (R Z4059 u56 56) u120 120),(R u27 Z484 27),(R u27 Z484 27)⟩,Z1390,Z2218,(R u121 Z2943 121)⟩,⟨⟨Z686,Z4144,Z686,Z686⟩,Z1528,Z2363,(R Z3258 u125 125)⟩,⟨(R u27 Z907 27),Z1736,Z2487,Z3491⟩,⟨(R u7 Z1120 7),(R u70 Z1950 70),Z2689,Z3787⟩⟩,⟨⟨⟨Z557,Z4089,Z557,Z557⟩,(R Z1424 u91 91),Z2263,Z3083⟩,⟨⟨Z746,Z4160,Z746,Z746⟩,Z1569,Z2386,(R Z3312 u120 120)⟩,⟨Z985,(R (R Z1795 u67 67) u97 97),Z2579,Z3578⟩,⟨Z1168,(R u71 Z2000 71),Z2742,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4025,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1306,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2801 u120 120)⟩,⟨⟨(R Z601 u5 5),Z4114,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1480 u125 125),Z2313,(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u81 (R u65 Z824 65) 81),Z1619,Z2424,Z3373⟩,⟨(R u81 Z1037 81),Z1846,Z2630,Z3708⟩⟩,⟨⟨⟨Z437,(R (R Z4044 u56 56) u120 120),Z437,Z437⟩,(R u27 Z1378 27),(R Z2169 u122 122),Z2847⟩,⟨⟨(R u6 Z653 6),Z4130,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1512,Z2336,(R u61 Z3226 61)⟩,⟨(R u81 Z875 81),(R (R Z1661 u41 41) u49 49),Z2468,Z3422⟩,⟨(R u70 Z1089 70),(R u6 Z1921 6),Z2661,Z3759⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4077,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1412,Z2222,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z714 71),Z4148,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1533,Z2368,(R Z3263 u125 125)⟩,⟨(R u81 Z928 81),(R (R Z1744 u66 66) u97 97),(R u121 Z2525 121),Z3517⟩,⟨(R u71 Z1139 71),(R u7 Z1965 7),(R Z2696 u120 120),Z3817⟩⟩,⟨⟨⟨Z563,Z4095,Z563,Z563⟩,(R u61 Z1432 61),Z2267,Z3095⟩,⟨⟨Z758,(R (R Z4164 u56 56) u120 120),Z758,Z758⟩,(R Z1581 u91 91),Z2393,Z3317⟩,⟨Z992,Z1799,(R Z2589 u122 122),Z3598⟩,⟨Z1191,Z2005,(R Z2751 u125 125),Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3877,Z141,Z141⟩,(R (R Z1214 u72 72) u120 120),Z2042,Z2760⟩,⟨⟨Z569,Z4100,Z569,Z569⟩,Z1457,Z2273,(R Z3100 u122 122)⟩,⟨Z775,Z1587,Z2411,Z3323⟩,⟨Z999,Z1830,Z2613,Z3615⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4030,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1319 u122 122),Z2148,Z2806⟩,⟨⟨Z616,(R (R Z4119 u56 56) u120 120),Z616,Z616⟩,Z1487,(R Z2325 u125 125),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u81 (R u65 Z834 65) 81),Z1625,Z2433,Z3382⟩,⟨(R u81 Z1048 81),Z1851,Z2643,Z3716⟩⟩,⟨⟨⟨Z460,Z4050,Z460,Z460⟩,(R u27 Z1383 27),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z2855 u120 120)⟩,⟨⟨(R u70 Z670 70),Z4137,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1518,Z2356,Z3245⟩,⟨Z884,Z1701,Z2480,Z3443⟩,⟨(R u70 Z1099 70),(R u70 Z1938 70),Z2676,Z3776⟩⟩,⟨⟨⟨Z527,Z4082,Z527,Z527⟩,Z1417,Z2254,(R Z3050 u91 91)⟩,⟨⟨(R u71 Z726 71),Z4153,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1541 27),Z2377,Z3297⟩,⟨Z973,Z1760,(R (R Z2563 u49 49) u58 58),Z3568⟩,⟨(R u71 Z1150 71),(R u7 Z1978 7),(R u61 Z2714 61),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3883,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u121 (R u81 Z1260 81) 121),(R (R Z2062 u72 72) u120 120),Z2785⟩,⟨⟨Z574,Z4106,Z574,Z574⟩,Z1466,(R Z2298 u41 41),(R u61 (R u57 Z3106 57) 61)⟩,⟨Z784,(R Z1609 u64 64),Z2415,Z3335⟩,⟨Z1003,Z1835,(R Z2619 u59 59),Z3623⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4035,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2158,Z2824⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4123,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1494,Z2329,Z3204⟩,⟨Z845,Z1634,(R Z2457 u44 44),Z3388⟩,⟨(R u6 Z1069 6),Z1892,Z2647,Z3722⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u73 73),Z4056,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1387,Z2213,(R u121 Z2937 121)⟩,⟨⟨(R u70 Z677 70),Z4141,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1523,Z2360,Z3255⟩,⟨Z898,Z1730,Z2484,Z3470⟩,⟨Z1105,(R u70 Z1946 70),Z2683,Z3783⟩⟩,⟨⟨⟨Z554,(R (R Z4086 u56 56) u120 120),Z554,Z554⟩,Z1421,Z2260,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4157,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1562,Z2382,Z3306⟩,⟨Z981,Z1780,Z2571,Z3574⟩,⟨(R u71 Z1156 71),(R u71 Z1994 71),Z2732,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4019,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2112 u73 73) u97 97),Z2796⟩,⟨⟨Z578,Z4111,Z578,Z578⟩,(R Z1477 u125 125),Z2307,(R u61 (R u57 Z3116 57) 61)⟩,⟨(R Z790 u72 72),Z1614,Z2420,Z3352⟩,⟨Z1032,Z1840,Z2626,Z3690⟩⟩,⟨⟨⟨Z424,Z4041,Z424,Z424⟩,Z1375,(R Z2166 u122 122),Z2844⟩,⟨⟨(R u6 Z648 6),Z4127,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1509,Z2333,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z868 u2 2) u17 17),Z1638,(R (R Z2461 u44 44) u64 64),Z3415⟩,⟨(R u6 Z1076 6),Z1905,Z2655,Z3756⟩⟩,⟨⟨⟨Z487,Z4060,Z487,Z487⟩,Z1391,Z2219,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z691 7),Z4145,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1529,Z2365,(R Z3259 u125 125)⟩,⟨(R u27 Z916 27),(R (R Z1741 u66 66) u97 97),(R u121 Z2516 121),Z3505⟩,⟨(R u7 Z1127 7),(R u70 Z1951 70),Z2693,Z3789⟩⟩,⟨⟨⟨Z558,Z4091,Z558,Z558⟩,(R Z1425 u91 91),Z2264,Z3084⟩,⟨⟨Z749,Z4161,Z749,Z749⟩,Z1570,Z2387,(R Z3314 u120 120)⟩,⟨Z986,(R (R Z1796 u67 67) u97 97),Z2583,Z3579⟩,⟨Z1174,(R u71 Z2002 71),(R Z2747 u125 125),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4026,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1307,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2802 u120 120)⟩,⟨⟨(R Z602 u5 5),Z4115,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1481,Z2315,(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u81 (R u65 Z826 65) 81),Z1620,Z2425,Z3375⟩,⟨Z1039,Z1847,Z2637,Z3710⟩⟩,⟨⟨⟨Z440,Z4045,Z440,Z440⟩,(R u27 Z1379 27),Z2170,Z2849⟩,⟨⟨(R u70 Z661 70),Z4131,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1513,Z2340,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u81 Z876 81),Z1693,Z2470,Z3432⟩,⟨(R u70 Z1091 70),(R u6 Z1923 6),Z2662,Z3760⟩⟩,⟨⟨⟨Z507,Z4078,Z507,Z507⟩,Z1413,Z2250,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z717 71),(R (R Z4149 u56 56) u120 120),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,Z2369,Z3291⟩,⟨Z931,(R Z1745 u66 66),(R u121 (R u81 Z2529 81) 121),Z3545⟩,⟨(R u71 Z1142 71),(R u7 Z1967 7),Z2697,Z3823⟩⟩,⟨⟨⟨Z564,Z4096,Z564,Z564⟩,(R u61 Z1444 61),Z2268,Z3096⟩,⟨⟨(R Z760 u8 8),Z4165,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1582 u91 91),Z2394,Z3318⟩,⟨Z994,(R Z1823 u44 44),(R Z2591 u122 122),Z3602⟩,⟨Z1194,Z2011,(R Z2752 u125 125),Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3879,Z161,Z161⟩,(R (R Z1215 u72 72) u120 120),Z2048,(R Z2776 u56 56)⟩,⟨⟨Z570,Z4101,Z570,Z570⟩,Z1460,Z2274,(R Z3101 u122 122)⟩,⟨Z777,Z1589,Z2412,Z3328⟩,⟨Z1000,Z1832,(R (R Z2615 u49 49) u59 59),Z3616⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4031,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1320 u122 122),Z2150,Z2817⟩,⟨⟨Z622,Z4120,Z622,Z622⟩,Z1488,(R Z2326 u125 125),Z3198⟩,⟨(R u81 (R u65 Z835 65) 81),Z1626,Z2435,Z3384⟩,⟨(R Z1054 u69 69),Z1852,Z2644,Z3718⟩⟩,⟨⟨⟨Z463,Z4052,Z463,Z463⟩,(R u27 Z1384 27),(R (R Z2195 u44 44) u59 59),(R Z2856 u120 120)⟩,⟨⟨(R u70 Z673 70),Z4138,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1519,Z2357,Z3246⟩,⟨Z886,Z1707,Z2481,Z3445⟩,⟨(R u70 Z1100 70),(R u70 Z1940 70),Z2677,Z3778⟩⟩,⟨⟨⟨(R Z550 u44 44),Z4083,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1418,Z2257,Z3052⟩,⟨⟨(R u71 Z727 71),(R (R Z4154 u56 56) u120 120),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1543,Z2379,Z3300⟩,⟨Z975,Z1763,(R (R Z2565 u49 49) u58 58),Z3569⟩,⟨(R u71 Z1152 71),(R u71 Z1988 71),(R Z2723 u49 49),Z3858⟩⟩⟩,⟨⟨⟨⟨Z187,Z4015,Z187,Z187⟩,Z1269,(R u121 Z2093 121),Z2786⟩,⟨⟨Z575,Z4107,Z575,Z575⟩,Z1468,Z2303,(R u61 (R u57 Z3110 57) 61)⟩,⟨(R Z786 u72 72),(R Z1610 u64 64),Z2416,Z3337⟩,⟨Z1004,Z1836,(R (R Z2620 u49 49) u59 59),Z3641⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4036,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2161,(R Z2829 u56 56)⟩,⟨⟨Z633,Z4124,Z633,Z633⟩,Z1505,Z2330,(R (R Z3205 u122 122) u125 125)⟩,⟨Z856,Z1635,(R (R Z2458 u44 44) u64 64),Z3390⟩,⟨(R u6 Z1071 6),(R (R Z1900 u69 69) u97 97),Z2649,Z3724⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u73 73),Z4057,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1388,Z2214,(R u121 Z2938 121)⟩,⟨⟨(R u70 Z679 70),Z4142,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1525,Z2361,Z3256⟩,⟨(R u27 Z903 27),Z1731,Z2485,Z3472⟩,⟨Z1110,(R u70 Z1947 70),Z2687,Z3784⟩⟩,⟨⟨⟨Z555,Z4087,Z555,Z555⟩,(R Z1422 u91 91),Z2261,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z735,(R (R Z4158 u56 56) u120 120),Z735,Z735⟩,Z1563,Z2383,Z3309⟩,⟨Z982,Z1789,Z2573,Z3575⟩,⟨Z1158,(R u71 Z1997 71),Z2736,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4023,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1293 u25 25) u58 58),Z2117,Z2797⟩,⟨⟨Z579,Z4112,Z579,Z579⟩,(R Z1478 u125 125),Z2309,(R u61 (R u57 Z3117 57) 61)⟩,⟨(R Z791 u72 72),Z1617,Z2421,Z3353⟩,⟨Z1034,Z1841,Z2627,Z3696⟩⟩,⟨⟨⟨Z428,Z4042,Z428,Z428⟩,(R u27 Z1376 27),(R Z2167 u122 122),Z2845⟩,⟨⟨(R u6 Z650 6),(R (R Z4128 u56 56) u120 120),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1510,Z2334,(R Z3210 u122 122)⟩,⟨(R u81 Z872 81),Z1639,Z2464,Z3417⟩,⟨(R u6 Z1077 6),(R u6 Z1918 6),Z2656,Z3757⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4061,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1393,Z2220,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4146,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1530,Z2366,(R Z3260 u125 125)⟩,⟨(R (R Z921 u3 3) u17 17),(R (R Z1742 u66 66) u97 97),(R u121 Z2519 121),Z3512⟩,⟨(R u7 Z1129 7),Z1952,(R Z2694 u120 120),Z3792⟩⟩,⟨⟨⟨Z560,Z4092,Z560,Z560⟩,(R Z1426 u91 91),Z2265,Z3086⟩,⟨⟨Z752,(R (R Z4162 u56 56) u120 120),Z752,Z752⟩,Z1575,Z2388,(R Z3315 u120 120)⟩,⟨Z987,(R Z1797 u67 67),Z2586,Z3591⟩,⟨(R (R Z1186 u8 8) u56 56),(R u71 Z2003 71),(R Z2748 u125 125),Z3867⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4027,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1312,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2803 u120 120)⟩,⟨⟨(R Z604 u5 5),Z4116,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1482,Z2317,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u81 (R u65 Z828 65) 81),Z1621,Z2427,Z3376⟩,⟨(R u81 Z1041 81),Z1848,Z2639,Z3712⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4046,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u27 Z1380 27),Z2188,Z2850⟩,⟨⟨(R u70 Z664 70),Z4132,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1514,Z2341,Z3242⟩,⟨(R u81 Z878 81),Z1695,Z2471,Z3434⟩,⟨(R u70 Z1093 70),(R u6 Z1924 6),Z2663,Z3762⟩⟩,⟨⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z4079,(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,Z1414,Z2251,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z720 71),Z4150,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1535 27),Z2371,Z3293⟩,⟨(R u81 Z937 81),Z1746,(R u121 (R u81 Z2532 81) 121),Z3563⟩,⟨(R u71 Z1144 71),(R u7 Z1968 7),(R Z2698 u120 120),Z3824⟩⟩,⟨⟨⟨Z566,Z4097,Z566,Z566⟩,(R Z1449 u25 25),Z2269,Z3097⟩,⟨⟨(R Z761 u8 8),Z4166,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1583 u91 91),Z2406,Z3319⟩,⟨Z995,(R Z1825 u44 44),(R Z2592 u122 122),Z3603⟩,⟨Z1200,Z2022,Z2753,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
