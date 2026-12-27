import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2466175 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13946306041455445753914) (lf 155653) (lf 155653)) (node (lf 3615787041520735256611) (lf 123155503644696) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4094074925) (lf 549489187821797402)) (node (node (lf 385055) (lf 3326217) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 125358956118106) (lf 128105521225897) (lf 128105521225897)) (lf 6644342851) (lf 6510215200)) (node (node (lf 1677910035) (lf 3260747) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 8560226109437932765320) (lf 66527500738601)) (node (node (lf 981886983952629915) (lf 1105937) (lf 981886983952629915) (lf 981886983952629915)) (lf 855785096552431766) (lf 101553310987325458780586000) (lf 8523735119))) (node (node (node (lf 1089541) (lf 69826438225983) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 138549740404776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022429913260) (lf 16980386005)) (node (node (lf 401425) (lf 3277077) (lf 401425) (lf 401425)) (node (lf 12550774955) (lf 139654083887216) (lf 12550774955) (lf 12550774955)) (lf 55531042054213) (lf 811075)) (node (node (lf 819742003734659206) (lf 3244399) (lf 819742003734659206) (lf 819742003734659206)) (lf 1080961229026295952) (lf 14698504387) (lf 1117024664621449416)) (node (node (lf 1286293) (lf 14630838362) (lf 1286293) (lf 1286293)) (lf 66524279119897) (lf 5704933443) (lf 508967238281003088))) (node (node (node (lf 1368199) (lf 140203773386943) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 119858981978166) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 53332690034719)) (node (node (lf 10134659219) (lf 3227941) (lf 10134659219) (lf 10134659219)) (lf 3984766962290204688420) (lf 8412634141899923931268) (lf 128108474179749)) (node (node (lf 101715631349897) (lf 1089553) (lf 101715631349897) (lf 101715631349897)) (lf 33538661834773) (lf 15906513101) (lf 62129722662989)) (node (node (lf 12819112095) (lf 11275477032) (lf 12819112095) (lf 12819112095)) (lf 1116994424628740264) (lf 119311307415701) (lf 9445818464107210014896))) (node (node (node (lf 630813) (lf 1157563659344281824) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (lf 1144019320927797406) (lf 123710025195679)) (node (node (lf 83418980840616371454885892) (lf 3277107) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449485359) (lf 1646665) (lf 60480119423014)) (node (node (lf 10404224882845128286226) (lf 14630469637) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680295) (lf 16040730831) (lf 16980484301)) (node (node (lf 6509830169) (lf 15302008932) (lf 6509830169) (lf 6509830169)) (lf 105015911211163) (lf 119311307448473) (lf 2039929)))) (node (node (node (node (lf 548899) (lf 68727664902204) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 138548666662936) (lf 93469629776035) (lf 93469629776035)) (lf 8389107741) (lf 122610245001371)) (node (node (lf 1433745) (lf 3260685) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 139652607492186) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 123710025113761)) (node (node (lf 30238650327059) (lf 3244369) (lf 30238650327059) (lf 30238650327059)) (lf 7583703087) (lf 1663051) (lf 62129453998121)) (node (node (lf 1946378261) (lf 11275395112) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 123709085573321) (lf 16175194319))) (node (node (node (lf 565253) (lf 572024230268092478) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 109963242962996) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 16980287693)) (node (node (lf 1450129) (lf 3277079) (lf 1450129) (lf 1450129)) (lf 12550758563) (lf 97926681115943859833552900) (lf 59930162520101)) (node (node (lf 31337759301653) (lf 3252619) (lf 31337759301653) (lf 31337759301653)) (lf 3557187603) (lf 5167996997) (lf 1117024664621220008)) (node (node (lf 2214846487) (lf 15301927012) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 679955) (lf 132507192107217))) (node (node (node (lf 79790579942186610048679940) (lf 141304359002337) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3691323431) (lf 136351656640566) (lf 3691323431) (lf 3691323431)) (lf 69823216672799) (lf 69825498701903)) (node (node (lf 1220629) (lf 3309863) (lf 1220629) (lf 1220629)) (lf 15906218155) (lf 4899528771) (lf 127558718357668)) (node (node (lf 7969822190145161576596) (lf 11274616837) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524986900) (lf 1695823) (lf 68726792429645)) (node (node (lf 14966579355) (lf 12215001142) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 6376022039) (lf 9445818463007429755056))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (node (lf 57727649128487) (lf 131954818023496) (lf 57727649128487) (lf 57727649128487)) (lf 4228259873) (lf 140202699612319)) (node (node (lf 99516339626131) (lf 3309885) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 44535120437257) (lf 7047258185)) (node (node (lf 87421711769747) (lf 15301640197) (lf 87421711769747) (lf 87421711769747)) (lf 279253966913945638) (lf 14966972615) (lf 132507057823917)) (node (node (lf 725166411895472272) (lf 16644186232) (lf 725166411895472272) (lf 725166411895472272)) (lf 103366643761306) (lf 136904298930329) (lf 16712016089)))) (node (node (node (node (lf 1597573) (lf 17249050861) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 102265856147496) (lf 29140078338083) (lf 29140078338083)) (lf 103916399665325) (lf 16980386011)) (node (node (lf 1695879) (lf 3211535) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 15101272225)) (node (node (lf 84022336846697872777953286) (lf 3318163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7583703081) (lf 1486237360290619458) (lf 132506789388457)) (node (node (lf 4093878293) (lf 12214919222) (lf 4093878293) (lf 4093878293)) (lf 8120639543) (lf 132505178579145) (lf 17114718415))) (node (node (node (lf 1613957) (lf 17249067231) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 125356405981236) (lf 99517413531813) (lf 99517413531813)) (lf 8523341883) (lf 1135030266031145116)) (node (node (lf 1812111379) (lf 3277083) (lf 1812111379) (lf 1812111379)) (lf 3020251173) (lf 117111747289283) (lf 59930162274341)) (node (node (lf 252215324504653832) (lf 3219847) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959840803) (lf 7315497029) (lf 16040681643)) (node (node (lf 4228112411) (lf 16644104312) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 46734814781461) (lf 132507192074417))) (node (node (node (lf 6198790635083801870468) (lf 141304224751857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3691372583) (lf 116560715481146) (lf 3691372583) (lf 3691372583)) (lf 140200551866551) (lf 6376087583)) (node (node (lf 46731190509587) (lf 3260715) (lf 46731190509587) (lf 46731190509587)) (lf 12684992677) (lf 5302181955) (lf 7047012391)) (node (node (lf 1269787) (lf 12214255621) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 7449747535) (lf 13429788191944442740780)) (node (node (lf 8191210140627843104918) (lf 13422960712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487963) (lf 6308904982) (lf 811091))) (node (node (node (lf 1679493) (lf 3293443) (lf 1679493) (lf 1679493)) (node (lf 3837174995301750308872) (lf 119860995244116) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 34088887451680) (lf 1144037465621381278)) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 468418346611146760) (lf 7584161833)) (node (node (lf 120407060603027) (lf 16643981317) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091735) (lf 1712209) (lf 139104127590573)) (node (node (lf 1335331) (lf 17046839422) (lf 1335331) (lf 1335331)) (lf 4094124077) (lf 1117015867454554264) (lf 141303956054201)))) (node (node (node (node (lf 1335443) (lf 2089087) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 123156577386536) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 14698586269)) (node (node (lf 927837191354318982) (lf 3326223) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 138553766936676) (lf 102816082665643) (lf 102816082665643)) (lf 55530505150531) (lf 9445746397715736690848)) (node (node (lf 100615985488019) (lf 3244397) (lf 100615985488019) (lf 100615985488019)) (lf 132503030849705) (lf 14698520779) (lf 136905372803273)) (node (node (lf 10805813397) (lf 13422878792) (lf 10805813397) (lf 10805813397)) (lf 3825639449) (lf 8855446076609906966672) (lf 62129856946257))) (node (node (node (lf 319495) (lf 141304358756543) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 139650057355316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341871) (lf 1826911)) (node (node (lf 3422740499) (lf 3244321) (lf 3422740499) (lf 3422740499)) (lf 7315267629) (lf 125907840344261) (lf 486444291670442020)) (node (node (lf 119307817394327) (lf 1089543) (lf 119307817394327) (lf 119307817394327)) (lf 33538930286643) (lf 1679563) (lf 15839346858)) (node (node (lf 6375858207) (lf 17046757502) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 46734747664404) (lf 141303419347153))) (node (node (node (lf 368657) (lf 1157564759124410608) (lf 368657) (lf 368657)) (node (lf 100617059377319) (lf 131953878499386) (lf 100617059377319) (lf 100617059377319)) (lf 860289795624386718) (lf 8523603999)) (node (node (lf 46732801155093) (lf 3244337) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 113812943986883) (lf 7449665575)) (node (node (lf 50031738724379) (lf 13422362629) (lf 50031738724379) (lf 50031738724379)) (lf 101167217803412) (lf 7449862223) (lf 16175177901)) (node (node (lf 6509830175) (lf 14630920282) (lf 6509830175) (lf 6509830175)) (lf 4501275802401721630746) (lf 123709622493385) (lf 2089209))) (node (node (node (lf 918828892453732484) (lf 3211529) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 136353669906516) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 6510329936)) (node (node (lf 7822230220957683957892) (lf 3342661) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 128106595131529) (lf 66528037642341)) (node (node (lf 120409073901723) (lf 17046683653) (lf 120409073901723) (lf 120409073901723)) (lf 105015642742935) (lf 53331750395977) (lf 7584211023)) (node (node (lf 6644080675) (lf 102264782405656) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 52232909905947) (lf 8389615675))))) (node (node (node (node (node (lf 548869) (lf 2072701) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 125354526933016) (lf 11208532131) (lf 11208532131)) (lf 4094074909) (lf 14967070923)) (node (node (lf 647199) (lf 3178765) (lf 647199) (lf 647199)) (node (lf 128105521160329) (lf 131956025983066) (lf 128105521160329) (lf 128105521160329)) (lf 5033746499) (lf 15101321433)) (node (node (lf 30238650343447) (lf 3342667) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 8560262138234951729288) (lf 57731139051561)) (node (node (lf 981886983818403986) (lf 1187975) (lf 981886983818403986) (lf 981886983818403986)) (lf 1515577) (lf 101553901283135817486237712) (lf 8523735087))) (node (node (node (lf 73733) (lf 69827176546398) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 139649252048936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1135011022429913244) (lf 15101239453)) (node (node (lf 663569) (lf 3326229) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 138555109113976) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 811043)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 981897982156300482) (lf 1117024664621449384)) (node (node (lf 1548445) (lf 15033171975) (lf 1548445) (lf 1548445)) (lf 3825541145) (lf 5704933395) (lf 508967238281003056))) (node (node (node (lf 1630343) (lf 1153061708313116862) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 123157516910646) (lf 2751782947) (lf 2751782947)) (lf 69823216705583) (lf 6510338127)) (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 119309428007049) (lf 1187973) (lf 119309428007049) (lf 119309428007049)) (lf 29140480991253) (lf 1679557) (lf 62129722662957)) (node (node (lf 14966595743) (lf 12080021521) (lf 14966595743) (lf 14966595743)) (lf 1116994424628740248) (lf 14295802005) (lf 8892402629997261095088))) (node (node (node (lf 630829) (lf 3162371) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 119860189937736) (lf 26940786663461) (lf 26940786663461)) (lf 4228358193) (lf 140202833862863)) (node (node (lf 86321931657363) (lf 3309875) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 44535120453701) (lf 1908841)) (node (node (lf 10404368998033204142098) (lf 14630821978) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307680279) (lf 13893198023) (lf 16980484269)) (node (node (lf 87046200935750735069642768) (lf 16107044881) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466222637226) (lf 136903762026649) (lf 17249018089)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389607484) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 122060489179290)) (node (node (lf 1695889) (lf 3293453) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 125359358771296) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 141302345490593)) (node (node (lf 2080563219) (lf 3260753) (lf 2080563219) (lf 2080563219)) (lf 3288703017) (lf 50033081294923) (lf 66527500509225)) (node (node (lf 4093878299) (lf 12080021511) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 132505178595529) (lf 16175194287))) (node (node (node (lf 1122437) (lf 69826371108926) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 116560312827956) (lf 99517413499043) (lf 99517413499043)) (lf 4228341815) (lf 16980287645)) (node (node (lf 1712273) (lf 3162395) (lf 1712273) (lf 1712273)) (lf 837765199746654370) (lf 112713432342723) (lf 55531981545509)) (node (node (lf 18143619768329) (lf 3162491) (lf 18143619768329) (lf 18143619768329)) (lf 3959873587) (lf 7315497035) (lf 16040960203)) (node (node (lf 4228128799) (lf 16107044871) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 6107586627) (lf 132507192107185))) (node (node (node (lf 79791760533807327459983364) (lf 141304358969585) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724199971) (lf 138550679928886) (lf 30239724199971) (lf 30239724199971)) (lf 96114251522628260181950494) (lf 69825498701855)) (node (node (lf 29138736029715) (lf 3162411) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 5302198343) (lf 129757741613220)) (node (node (lf 7969822186296669536392) (lf 11275378728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 252230719546621972) (lf 5436465227) (lf 68726792429613)) (node (node (lf 12819095703) (lf 12482723857) (lf 12819095703) (lf 12819095703)) (lf 34638710399027) (lf 5570617367) (lf 1007715))) (node (node (node (lf 1679505) (lf 3227907) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750325284) (lf 136352864600136) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4094107681) (lf 1144037465621479630)) (node (node (lf 117110136283283) (lf 3162431) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 468418346611163204) (lf 7047258153)) (node (node (lf 102815008792731) (lf 15301910628) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945622) (lf 16040714439) (lf 139104396091597)) (node (node (lf 1008894837821505680) (lf 16912449553) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 104466155389082) (lf 136903761928345) (lf 16712016057)))) (node (node (node (node (lf 1204359) (lf 17249050813) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 109962437656616) (lf 55528357404707) (lf 55528357404707)) (lf 103916399665309) (lf 15101288605)) (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 25841543503907) (lf 139653010145376) (lf 25841543503907) (lf 25841543503907)) (lf 46734143692867) (lf 17248821457)) (node (node (lf 87421443301523) (lf 3342687) (lf 87421443301523) (lf 87421443301523)) (lf 91882494582086001678942224) (lf 113813212455107) (lf 136904835899593)) (node (node (lf 10537361557) (lf 12482723847) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 132506252353741) (lf 17114718383))) (node (node (node (lf 1105927) (lf 17249067199) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 131953475846196) (lf 125905692598437) (lf 125905692598437)) (lf 4228309039) (lf 1135030266031079580)) (node (node (lf 3422724115) (lf 3326235) (lf 3422724115) (lf 3422724115)) (lf 7315234859) (lf 125907840311491) (lf 486445941139456068)) (node (node (lf 252219172996694024) (lf 3277179) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959840787) (lf 486432745389113412) (lf 15973843146)) (node (node (lf 6375596059) (lf 16912449543) (lf 6375596059) (lf 6375596059)) (lf 136901614297257) (lf 5704925252) (lf 141303419363537))) (node (node (node (lf 7379382255801213173892) (lf 141304224751841) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88858040197222780681601030) (lf 119859250413626) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866543) (lf 69825364451407)) (node (node (lf 46732801122323) (lf 3309867) (lf 46732801122323) (lf 46732801122323)) (lf 15906218149) (lf 5302181955) (lf 7449894983)) (node (node (lf 32437673631771) (lf 12214902838) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163456660) (lf 6375989323) (lf 16175177957)) (node (node (lf 1318945) (lf 14227767313) (lf 1318945) (lf 1318945)) (lf 2287666513556575436826) (lf 5503500310) (lf 811059))) (node (node (node (lf 1417373) (lf 3326211) (lf 1417373) (lf 1417373)) (node (lf 101716168335497) (lf 123159530176596) (lf 101716168335497) (lf 101716168335497)) (lf 34088887386144) (lf 1144036915530023070)) (node (node (lf 117110136348821) (lf 3178821) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 128106595147973) (lf 8121032777)) (node (node (lf 120409073885339) (lf 16644087928) (lf 120409073885339) (lf 120409073885339)) (lf 12819308727) (lf 53331750412361) (lf 9298240007367613317292)) (node (node (lf 2617548835) (lf 92369177608216) (lf 2617548835) (lf 2617548835)) (lf 4094124061) (lf 1117012018828214424) (lf 1153058409375531192)))) (node (node (node (node (lf 1597587) (lf 69827243663455) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 125355600674856) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 16980336845)) (node (node (lf 1187857) (lf 3178773) (lf 1187857) (lf 1187857)) (node (lf 11745468587) (lf 139653278580836) (lf 11745468587) (lf 11745468587)) (lf 55531042021443) (lf 827491)) (node (node (lf 711652314142883974) (lf 3309933) (lf 711652314142883974) (lf 711652314142883974)) (lf 132503030833321) (lf 120410416439491) (lf 136905372803241)) (node (node (lf 12684894365) (lf 14227767303) (lf 12684894365) (lf 12684894365)) (lf 8120639541) (lf 8855446076609772716176) (lf 62129856946225))) (node (node (node (lf 581639) (lf 17114718431) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 102266795671606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341855) (lf 6510338139)) (node (node (lf 5570224147) (lf 3277089) (lf 5570224147) (lf 5570224147)) (lf 4094009381) (lf 125908377215173) (lf 486445941139210276)) (node (node (lf 101715094462601) (lf 1106053) (lf 101715094462601) (lf 101715094462601)) (lf 31339638579237) (lf 15906480331) (lf 15973564586)) (node (node (lf 3468267126628559306774) (lf 10200743953) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136901614280857) (lf 5704810516) (lf 141303419314353))) (node (node (node (lf 630801) (lf 1157564759124410592) (lf 630801) (lf 630801)) (node (lf 783718705347707014) (lf 136351925076026) (lf 783718705347707014) (lf 783718705347707014)) (lf 1144019321196298414) (lf 105785658228184424664121374)) (node (node (lf 46732801187861) (lf 3309873) (lf 46732801187861) (lf 46732801187861)) (lf 3288719403) (lf 109964519030918) (lf 60480119652422)) (node (node (lf 32437673615379) (lf 13422862408) (lf 32437673615379) (lf 32437673615379)) (lf 103366241058964) (lf 14027448523) (lf 16980484325)) (node (node (lf 2214830105) (lf 15033171985) (lf 2214830105) (lf 2214830105)) (lf 4501284809600976371738) (lf 136904298930389) (lf 2039991))) (node (node (node (lf 253969) (lf 3227913) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 138552693194836) (lf 101716168319113) (lf 101716168319113)) (lf 4765294659) (lf 6510329888)) (node (node (lf 7822230220957885309060) (lf 3162443) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226791) (lf 119311039013001) (lf 62129454227529)) (node (node (lf 120409073868947) (lf 17046741118) (lf 120409073868947) (lf 120409073868947)) (lf 12819292327) (lf 62127843418185) (lf 7584210991)) (node (node (lf 2886000675) (lf 109961363914776) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 549490837693284426) (lf 8523833435))))) (node (node (node (node (node (lf 286739) (lf 68727732019261) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 131951596797976) (lf 11476967587) (lf 11476967587)) (lf 8389107765) (lf 14967070875)) (node (node (lf 9961593105864873607174) (lf 3195149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 136354072559706) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 123710025179345)) (node (node (lf 2080579607) (lf 3178833) (lf 2080579607) (lf 2080579607)) (lf 3288719401) (lf 8560262142083443769480) (lf 66528037642313)) (node (node (lf 1286173) (lf 10201653272) (lf 1286173) (lf 1286173)) (lf 3825655861) (lf 101553901350691461298487312) (lf 13503584177088541343790))) (node (node (node (lf 172037) (lf 69827176546366) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 100067638165556) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429847708) (lf 16980385997)) (node (node (lf 1187977) (lf 3211543) (lf 1187977) (lf 1187977)) (node (lf 11745452195) (lf 139654620758136) (lf 11745452195) (lf 11745452195)) (lf 97926090784102505085681668) (lf 1876069)) (node (node (lf 18143619768341) (lf 3309935) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 1679437) (lf 1080992018976014504)) (node (node (lf 1302559) (lf 15033491552) (lf 1302559) (lf 1302559)) (lf 8120639529) (lf 745555) (lf 508967238012370992))) (node (node (node (lf 1122313) (lf 141304359002361) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 125356540198966) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 8523620447)) (node (node (lf 10403111059) (lf 3211559) (lf 10403111059) (lf 10403111059)) (lf 11611234469) (lf 8412670172896167501956) (lf 129757943210180)) (node (node (lf 6789122479188201341064) (lf 10200743941) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661720085) (lf 15906480325) (lf 68727060930637)) (node (node (lf 10671579287) (lf 12080783412) (lf 10671579287) (lf 10671579287)) (lf 1116994424628641944) (lf 118761551593620) (lf 9445818464107209818288))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 123158724870216) (lf 22542605918217) (lf 22542605918217)) (lf 4228358177) (lf 140202833862815)) (node (node (lf 99516071190675) (lf 3178813) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 40136939708425) (lf 7584161893)) (node (node (lf 10404369013426501156891) (lf 15033171973) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 30239992635415) (lf 14966972619) (lf 139104396091621)) (node (node (lf 123705863954585) (lf 16107315312) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637210) (lf 136904298930377) (lf 17249018073)))) (node (node (node (node (lf 1204357) (lf 68727664902204) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 98967321215016) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 15101288661)) (node (node (lf 1302663) (lf 3326221) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 131956428636256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 15101272273)) (node (node (lf 3691175955) (lf 3342673) (lf 3691175955) (lf 3691175955)) (lf 62125695672361) (lf 1486230763086635074) (lf 136905372803301)) (node (node (lf 2214830101) (lf 12080701492) (lf 2214830101) (lf 2214830101)) (lf 3825655849) (lf 132506252353743) (lf 140203907735759))) (node (node (node (lf 1220741) (lf 572024230268092478) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 119858847760436) (lf 125905692565667) (lf 125905692565667)) (lf 4228341807) (lf 1135030266031145164)) (node (node (lf 1204243) (lf 3195163) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 117111478853827) (lf 59930430971973)) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (lf 3691405347) (lf 5436448837) (lf 16040960171)) (node (node (lf 6375612447) (lf 16107233392) (lf 6375612447) (lf 6375612447)) (lf 101717107974297) (lf 6107586579) (lf 141303419363561))) (node (node (node (lf 79791760605864921497911300) (lf 141304358969569) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154436131) (lf 139650191573046) (lf 3154436131) (lf 3154436131)) (lf 105015911309487) (lf 6376087631)) (node (node (lf 46730922074131) (lf 3195179) (lf 46730922074131) (lf 46730922074131)) (lf 12685025453) (lf 5302198343) (lf 1062977070777794724)) (node (node (lf 7969822190145161576584) (lf 12080021509) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524872212) (lf 5436465223) (lf 13429734148748914294828)) (node (node (lf 14966579351) (lf 12483436602) (lf 14966579351) (lf 14966579351)) (lf 34638710399003) (lf 6375923735) (lf 1007699))) (node (node (node (lf 1286277) (lf 3260675) (lf 1286277) (lf 1286277)) (node (lf 3837174991453258285064) (lf 138551887888456) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4094042145) (lf 1008928926708908190)) (node (node (lf 99516339658901) (lf 3277119) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 468414498119122952) (lf 8121098345)) (node (node (lf 120407194837147) (lf 16107044869) (lf 120407194837147) (lf 120407194837147)) (lf 252231819058266134) (lf 16040845519) (lf 139104396091565)) (node (node (lf 1008894837821472912) (lf 16912621692) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1548349) (lf 1117015867454554312) (lf 16711884985)))) (node (node (node (node (lf 1335431) (lf 16980484285) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 116559507521576) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 14698586317)) (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 1342097980676988962) (lf 131956697071716) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 55530236715075) (lf 15101206689)) (node (node (lf 100615582834835) (lf 3178861) (lf 100615582834835) (lf 100615582834835)) (lf 97318524526761) (lf 13893214411) (lf 136904835899561)) (node (node (lf 12684861595) (lf 12483354682) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 132506252353737) (lf 1144046262788145326))) (node (node (node (lf 73735) (lf 141304358887647) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 136351522422836) (lf 125906229469349) (lf 125906229469349)) (lf 4228309023) (lf 1135026967093543068)) (node (node (lf 5570207763) (lf 3178785) (lf 5570207763) (lf 5570207763)) (lf 3288703013) (lf 125908377182403) (lf 486445941139456036)) (node (node (lf 252219172996677640) (lf 3309947) (lf 252219172996677640) (lf 252219172996677640)) (lf 92484965266054652776169490) (lf 14027432139) (lf 15973843114)) (node (node (lf 4228112407) (lf 16912539772) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 5704925204) (lf 141303419347177))) (node (node (node (lf 7379454313395251101828) (lf 141304224686305) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 123157785346106) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 69825364451359)) (node (node (lf 29139004497941) (lf 3178801) (lf 29139004497941) (lf 29139004497941)) (lf 15906349229) (lf 581699) (lf 7449894951)) (node (node (lf 32437539397651) (lf 12482723845) (lf 32437539397651) (lf 32437539397651)) (lf 103366442524836) (lf 6375989319) (lf 16980517101)) (node (node (lf 2214846489) (lf 14228267092) (lf 2214846489) (lf 2214846489)) (lf 4501284810151336230954) (lf 6308806678) (lf 679987))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 125358553464916) (lf 101716705222821) (lf 101716705222821)) (lf 34088618950688) (lf 1843297)) (node (node (lf 6641530511650192507012) (lf 3195205) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 128107132035269) (lf 8121032745)) (node (node (lf 102815008776339) (lf 16912449541) (lf 102815008776339) (lf 102815008776339)) (lf 12416639143) (lf 62127843434569) (lf 1957999)) (node (node (lf 2885984291) (lf 98966247473176) (lf 2885984291) (lf 2885984291)) (lf 8389107771) (lf 1117015867454455960) (lf 8523849851)))) (node (node (node (node (lf 1597603) (lf 69827243663423) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 131952670539816) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 16980336797)) (node (node (lf 139273) (lf 3195157) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 136355548954736) (lf 102815948431523) (lf 102815948431523)) (lf 46734412161093) (lf 6778806339)) (node (node (lf 819738705199775878) (lf 3342701) (lf 819738705199775878) (lf 819738705199775878)) (lf 797232803100295312) (lf 13893198019) (lf 132506789159081)) (node (node (lf 1319069) (lf 14228185172) (lf 1319069) (lf 1319069)) (lf 31339638497305) (lf 696403) (lf 62129856716849))) (node (node (node (lf 1122439) (lf 17114718399) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 109963377180726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148527) (lf 53332690034767)) (node (node (lf 3422773267) (lf 3178789) (lf 3422773267) (lf 3422773267)) (lf 7315234853) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 101715094446217) (lf 139269) (lf 101715094446217) (lf 101715094446217)) (lf 31339638579221) (lf 14027432133) (lf 1941613)) (node (node (lf 10805829787) (lf 10201735192) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 14564368581) (lf 141303419117745))) (node (node (node (lf 368645) (lf 1157564759124345056) (lf 368645) (lf 368645)) (node (lf 819750800968704134) (lf 138550948364346) (lf 819750800968704134) (lf 819750800968704134)) (lf 1144019321196298398) (lf 123710025195727)) (node (node (lf 83417800140907063963435012) (lf 3162419) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719399) (lf 113263121064070) (lf 60480119652390)) (node (node (lf 50031738740763) (lf 14227767301) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 14027448519) (lf 15906676941)) (node (node (lf 53328528777241) (lf 15033573472) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559979) (lf 123709622493337) (lf 2089143))) (node (node (node (lf 385041) (lf 3260681) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 139652204838996) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 53332622835744)) (node (node (lf 1237015) (lf 3195211) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 8560262142083443769540) (lf 62129454227497)) (node (node (lf 837756402579759250) (lf 139271) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819292311) (lf 62128917192781) (lf 69826572574799)) (node (node (lf 3422871587) (lf 116558433779736) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 423388398255423514) (lf 8523833403))))) (node (node (node (node (node (lf 548883) (lf 8389607532) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 136349643374616) (lf 11476983971) (lf 11476983971)) (lf 8389107757) (lf 14698504347)) (node (node (lf 1302673) (lf 3244301) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 138553095848026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 3615931174303144902723) (lf 141302345490641)) (node (node (lf 3691192343) (lf 3211601) (lf 3691192343) (lf 3691192343)) (lf 62125695688745) (lf 8560262142083443753096) (lf 66528037642281)) (node (node (lf 2214830107) (lf 11274616839) (lf 2214830107) (lf 2214830107)) (lf 31339772813353) (lf 114912858317001) (lf 17114734831))) (node (node (node (lf 303109) (lf 69827176415294) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 102266661453876) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022027194524) (lf 16980385949)) (node (node (lf 1319057) (lf 3227927) (lf 1319057) (lf 1319057)) (node (lf 12550791339) (lf 139654889193596) (lf 12550791339) (lf 12550791339)) (lf 97926681079912863791333380) (lf 59930162520133)) (node (node (lf 13745439023113) (lf 3342703) (lf 13745439023113) (lf 13745439023113)) (lf 3557187619) (lf 5436448843) (lf 1117020815994978472)) (node (node (lf 2214846491) (lf 15301640199) (lf 2214846491) (lf 2214846491)) (lf 8120639513) (lf 680003) (lf 508966138500743216))) (node (node (node (lf 40134926082057) (lf 141304359002353) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 131953610063926) (lf 3154452519) (lf 3154452519)) (lf 69823216672815) (lf 6510338079)) (node (node (lf 84672462880915) (lf 3227943) (lf 84672462880915) (lf 84672462880915)) (lf 12684992683) (lf 1630279) (lf 129757943210148)) (node (node (lf 7969714099905612644488) (lf 10201636888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524986916) (lf 1941709) (lf 68727060930605)) (node (node (lf 12819095707) (lf 12214255633) (lf 12819095707) (lf 12819095707)) (lf 1116994424494424216) (lf 6376022087) (lf 9445818464106941382832))) (node (node (node (lf 1286289) (lf 3195139) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 125357748158536) (lf 26940786663433) (lf 26940786663433)) (lf 4228325409) (lf 140202699612367)) (node (node (lf 117108257235091) (lf 3277117) (lf 117108257235091) (lf 117108257235091)) (lf 4228243495) (lf 44535120453641) (lf 8121032805)) (node (node (lf 10404369013426366930962) (lf 15033475168) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34638307581975) (lf 16040714443) (lf 132507057823949)) (node (node (lf 123705863938201) (lf 16643981329) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 123709622395033) (lf 17249018041)))) (node (node (node (node (lf 1335429) (lf 8389492796) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 100066832859176) (lf 55528088969251) (lf 55528088969251)) (lf 95509714816837451367415836) (lf 15101288653)) (node (node (lf 1433735) (lf 3162383) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 136354475212896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 111063963566275) (lf 17248821465)) (node (node (lf 3691241495) (lf 3162463) (lf 3691241495) (lf 3691241495)) (lf 7583703085) (lf 1486237360290627659) (lf 132506789388489)) (node (node (lf 4093911069) (lf 12214255623) (lf 4093911069) (lf 4093911069)) (lf 3825655833) (lf 123709085556937) (lf 140203907735727))) (node (node (node (lf 1351813) (lf 17249067247) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 123157382692916) (lf 125906229436579) (lf 125906229436579)) (lf 4228341791) (lf 1008926177527169180)) (node (node (lf 1543675923) (lf 3244315) (lf 1543675923) (lf 1543675923)) (lf 3288703019) (lf 125907571876035) (lf 59930430971941)) (node (node (lf 252219172996694036) (lf 3195259) (lf 252219172996694036) (lf 252219172996694036)) (lf 3691405331) (lf 7315529805) (lf 15906463915)) (node (node (lf 2080595991) (lf 16643981319) (lf 2080595991) (lf 2080595991)) (lf 136901614297269) (lf 1744981) (lf 132507192074449))) (node (node (node (lf 110512261243017) (lf 141304358904033) (lf 110512261243017) (lf 110512261243017)) (node (lf 3691307043) (lf 109963645616186) (lf 3691307043) (lf 3691307043)) (lf 105015911309471) (lf 8523604059)) (node (node (lf 29139004465171) (lf 3244331) (lf 29139004465171) (lf 29139004465171)) (lf 15906250925) (lf 598087) (lf 7449944135)) (node (node (lf 7969822190145161560200) (lf 12080685108) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 6376005711) (lf 13429788193594314162220)) (node (node (lf 14966841503) (lf 13422362641) (lf 14966841503) (lf 14966841503)) (lf 67624193466427) (lf 6308905030) (lf 1007667))) (node (node (node (lf 1417349) (lf 3285391) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325256) (lf 139651399532616) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 34088887451696) (lf 1144037465621479582)) (node (node (lf 117108525703317) (lf 3309887) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 468418346611163144) (lf 7584161865)) (node (node (lf 102814874558611) (lf 16107217008) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913847318) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 1008894837687255184) (lf 17046683665) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4094124085) (lf 1008925627771322520) (lf 141303956185273)))) (node (node (node (node (lf 1597575) (lf 140754468831420) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 119858042454056) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 16980336853)) (node (node (lf 1695919) (lf 3293455) (lf 1695919) (lf 1695919)) (node (lf 1342104577880981547) (lf 136354743648356) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 46734412128323) (lf 141302345375905)) (node (node (lf 100615985504407) (lf 3195245) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849709) (lf 13758980291) (lf 128108474212521)) (node (node (lf 1286299) (lf 13422362631) (lf 1286299) (lf 1286299)) (lf 3825639465) (lf 8265082710607389065360) (lf 1974385))) (node (node (node (lf 188423) (lf 141304358887615) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (lf 8523341879) (lf 1135030265628426396)) (node (node (lf 1812127763) (lf 3211553) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 117111747322053) (lf 468429893160960036)) (node (node (lf 84122774184073) (lf 1105925) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 13758980293) (lf 130857723052202)) (node (node (lf 6375596055) (lf 17046683655) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 46734747664404) (lf 132507057856721))) (node (node (node (lf 237585) (lf 141303956250849) (lf 237585) (lf 237585)) (node (lf 100616656707747) (lf 125356808634426) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 8523604047)) (node (node (lf 46731190542357) (lf 3211569) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 647239) (lf 6644359207)) (node (node (lf 50029725442067) (lf 12483338298) (lf 50029725442067) (lf 50029725442067)) (lf 103366442524820) (lf 7449731143) (lf 16175177933)) (node (node (lf 53328528793625) (lf 14630469649) (lf 53328528793625) (lf 53328528793625)) (lf 4501284810151336230938) (lf 51682550005782) (lf 67076786634802))) (node (node (node (lf 1679533) (lf 3178761) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 131955623329876) (lf 97318121808009) (lf 97318121808009)) (lf 32989107322912) (lf 53332689952801)) (node (node (lf 7822122132367603810436) (lf 3227973) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 128107668906181) (lf 7047028777)) (node (node (lf 120407194820755) (lf 16912523388) (lf 120407194820755) (lf 120407194820755)) (lf 12416639127) (lf 62128917192783) (lf 8523751535)) (node (node (lf 3422855203) (lf 100065759117336) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 1794139) (lf 8389615707)))) (node (node (node (node (lf 873787397950718084) (lf 69827243532351) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 136350717116456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 851282596235411612) (lf 15101239501)) (node (node (lf 270353) (lf 3227925) (lf 270353) (lf 270353)) (node (lf 11611234467) (lf 138554572243056) (lf 11611234467) (lf 11611234467)) (lf 55530505183301) (lf 6778806307)) (node (node (lf 819742003801809030) (lf 3162479) (lf 819742003801809030) (lf 819742003801809030)) (lf 1080961229026328720) (lf 14698537163) (lf 136904835670185)) (node (node (lf 12684861589) (lf 14630469639) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 6107603027) (lf 62129722499121))) (node (node (node (lf 1237127) (lf 17114587327) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 69825498701915)) (node (node (lf 3025491222364862709779) (lf 3195173) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7315365933) (lf 7822338331541218279556) (lf 130307766132901)) (node (node (lf 119307280490633) (lf 1187845) (lf 119307280490633) (lf 119307280490633)) (lf 33538661834789) (lf 1712333) (lf 68727060930661)) (node (node (lf 10805829783) (lf 11274616849) (lf 10805829783) (lf 10805829783)) (lf 833265998702641304) (lf 14564368533) (lf 9445818464107210014928))) (node (node (node (lf 368669) (lf 1157564758855909600) (lf 368669) (lf 368669)) (node (lf 819750800901554310) (lf 139650460008506) (lf 819750800901554310) (lf 819750800901554310)) (lf 1144019321196232862) (lf 140202833862875)) (node (node (lf 83418980732527781374738436) (lf 3227955) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228259887) (lf 113263053914246) (lf 57181181886502)) (node (node (lf 50031738707987) (lf 14228168788) (lf 50031738707987) (lf 50031738707987)) (lf 1499191) (lf 14966989007) (lf 15906676909)) (node (node (lf 6509830173) (lf 15301640209) (lf 6509830173) (lf 6509830173)) (lf 103916399583387) (lf 136903762026697) (lf 17047683254))) (node (node (node (lf 647185) (lf 3293449) (lf 647185) (lf 647185)) (node (lf 101716705222793) (lf 123159932829786) (lf 101716705222793) (lf 101716705222793)) (lf 5570601027) (lf 53332622835744)) (node (node (lf 30238247673875) (lf 3244363) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 7969930299079227113608) (lf 66527500738633)) (node (node (lf 981871590655615122) (lf 1187847) (lf 981871590655615122) (lf 981871590655615122)) (lf 12282290327) (lf 62128917192777) (lf 69826572574767)) (node (node (lf 6644097059) (lf 119856968712216) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 549490837693284378) (lf 8255135803))))))
set_option maxRecDepth 524288 in
private def p2466175 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e062a78b809763170c1ad490f925a243a5d1c02900461c145d14baf886e2d4244cc91310eb021443a8898975b11d43ce867e963f24fc014802700422c7c40b81970e7a151c03c86b90ee225a25d5c5a50c7617fa5d4c17b0c152e9e0f08134974b09c44a44ba38afe13c25d0c17b07d52e7e3b38078973b1e044114b9b8c9220aa5ccc4bb0d892e5e3b387c896ff1dac5bf4ab98de62ae44ac4b95820e2e4e3ed895097231ddc5c7c69b0db52e362678b8b8d361b7a5c4cb6912b92e1e34d87770dca1b725c2c45107c92e0e17d8098970315444114b7f8eda01e255cc6e30dce1bd44b48ab912912df625d86c8915724b44554b7b839e11825bcc8270ab220925bbc08502c62244456c93111592dd639f86e516592dce322882696e3173c2ab882296df1df44114b6d882a0f925b5c40506992da6014802516c52c7e49f8021163d2d9e11a87170d8d2d9625e807896c716742db4b6187ea202a5afc77100f12d7631c882291a300a401288d096b7009c012832306952d6631f882696af14843054b5591221e0c0424b53869625325a8c77710492d3634d8b4c969f1cfc4b44b4d8052009c35b486f90de058a5a5c4cd0db52d2634d86b6968f213442989790fea25d258fc3e9102e189c2a38b1e918f24a44634b458fba25e25a1c3251683009c012834a967f12ec2834b3d8eb6205a59dc4d70b9e156436d4b398b4a193459bc4d70b9d23462cf85b690df22c443788d105292cd619283fb068d2cce2e2835703462cc62a18078965f128435b4b2d8d361ad2595c7450e8e0192594c6c90d8e15143b48078964f1b243638545097d2c96154873a9647082c1ad4b218a420aa400f4b1f859201e258dc2490db92c5e2d984c70922123a581c10f021a2b1a579c0c90b692b8e5818a9315c62bcc5394ae984161b2a571cb1b15222ba457182a113ba259c29c862b00f12c0e58d8a9115d22b8c15089dd12ce1fec53f851916052bce58d8a9115c62ba415382a905421f3c4ee89a512ce2c5c1f68af307be106420a801f00f228bc28a80990fb22a3c1cd834901920364063811314012c762198084962f2c6c5488ae315d21cbc15089dd12ce14e403c8197162d2c6e5748ae3054e0aa415089dd134a259c3fa87f7152629fc290851f0a32007c04c807902f6115458cc1a307c92c5e40b883307c92c56083836a96271f34588c4a10b652c1e124836895f72804575c1070ba12ba657182a113ba259c5838ae915261fd43fd8a9114fe05cc5754ae9960e2b8c15089dd134a259c57d8a910fee29fc0bc817315d201e4586c5470e652bee5838afb13ba259c0cb8ad1161a2c3e4178816961b27744b3819715a21cca583cb0d134a27745718b070c1629fc3fd8a930fee2a4415382a90f9e1f344b38b0f15a21d6c408862b03422a2c4218a730852115422887d90132290c547839106d616cc07e84910942031c532801f09b2123a587c733161b26944ee8afb160e182c53f87fb15262ba422a83e4960f2bec57182a705422c1c53f87fb15262c2e41f83e4960f27744d28967160e2a4c3fa8a911613186c581c61d00f12bee57182a713ba26941ef8afb15262c0c54887f714fe182c583c6690cce0262581cafb15262b8c15089dd12ce106420a8af500f228bc5838a8d0fb22c0a583c7870e652c0e547839b07da1f3c376834706922c0c582c7750e652c0e3e589dd134a276c4d189650dba1b6c0f987dd0e66290c57484d709aa09440d280850c522244539886901a6219c0054b0181a616d257fc6cb0d8a1c5411c4ad78016087456b4afb95c60a844ee89670fea1fec5488a7f08322bae30d807895c72b8c1f489a513ba2bac5498afb15d21cec39a8ae312ce2bd454887f714fe147c04c8afd88a60faa57dcaeb15262b8c22a83ea95eb10645684af393ba259c290851714fe1fdc5488419082e01e2575cae313ba259c3fa8a9115e60fa43fa8a9108322baa579c73915a210641f44ae393ba26944b38af3032a2b8c0bc8aef15d22a4c3fa8aeb15222b4439c4aef8e6a1cec16a853b00f12b8e579819513ba259c53f8aef0fee2b8a579c9dd12ce2bd40bd816f14fe0f8c3fb8af315222b4439a4af592ce26944ee83e3038e2bcc39a873b0a762bd400f8af702e6147c03c809905a62be617d820895ef065c0bf4af593ba2694290851d14fe02643fd845315252bce0e389dd134a259c17f80990f22159c54987390fea1fec5488a7f02e62b42577ca7f0fee2a443fd8a930e7227744d2896707da065420b841500f228bc28b851515de05d400f87350eea1e1c5468af30fb22a3a579c7cf0f960e6c37686dd068e2bc611f820b04112bbe53f87fb152627744d2809915db1e4c39a4aeb93ba259c3fa87fb152229fc20b851900f12ba63c9879101312b9e4488ae580ca21a44424ae395a22a42570c86300152b7e290873895bb034c56dc0db15b3002c56bc06510c624b44414ad58df21ad2569c88f125a2412568c7630ec201e2567c44110492b3639f8acb880a2022564c4d90a36123a563c24f04a22b16005808510ce24c44484ac391220212560c48b0e652afe07585c4957b089c1ac4abb81e2171255cc4bb156f08d43644ab58dda28ca559caab155a0e4411a8ab1874a283a557c6ed14ed2ab61c1835515570e441cd8a2495532aa454b86e515392aa637386ed1529) (ReplayFast.packedGroup 6 0x20bc654817b0242181c399881113da1cf4407806900d61dcc05380a510c21014347860d138a275461680c9028e0d5c1ad8cab846a0f12654c08b010e01ac03389d902fe006c29187330e7a20444f68c698fee201a590c81300d2019c213881313da0fb405580a50116260c590868f109a213c4f2882f1016203c3e687f70e7a1cfc4ec89e10e66183429089d509be16cc24886cb0d8a13fc6344ca785520faa652c73f0d652c863ec87dd1392019c03588130c6e18cc4ee89ed07da27a443083911642032407889bd19470784650c107025d2c861c8897f127e02ac054809b1306250c3c3880b101e1f2c3e687cf0e7a1ccc3e187350c0e1b8c5908b3b015a031c07e836b0ba617441b681b909aa2b1a64fc3ed07c932762d28aea99271f342e84c898f961b7a643c73d0d8d31d63fb8c4a961731d40a34683991227b4643808b010e01ac0338c99139a1a0c403880b0e7a0fb4649883b0e66148c00d817f1615324e301883b0e651a0e6438c8913da32644e68c9313ca1a0c31c80a7014a01a44a187f713b2197c301860513ba2c5c62189d1137a178464e880f07da10144e280f1029e17141ad83e9076e12ec102823a993b178405580a500d2250c39e873f13c212ec39c85c50d96141c15480f10e2e08e2649cc871062324a64dc0fd018d32663fc8b60992f1fe45ef4c8b815602a46454c93990e32244f680ab01521e1c3e2873d1926201c1f683f50fee27344ec860516153256124836c992702ac054880f19231cf4647c7870f893236387869b13c1322e3c387c699131a0c04580870c2e18843364c878d06022c04386710c1a19ca642c7f5015602a441188070eea1cf43e24c838e7e201a640c69b182531fe1b687d30db931f63ca873298f71fd45ca4c7981e2053a63bc73d100d31d62e184fe98e70c8c1a34c7187da31be39e8816985f131c6174c6181923182636c0eb06b531ae1e2835898d308d43944c67908e30e2632c4650cf5318e1e080f10789318624885c498bf086c5964c5d815602a43e388110f85316e39e86b298a31ddc4114b1d81b20d2a58bc57f0cf12c1610d834690d302ac05487550f91219e3fd85fb10461424582486596da2732341c6390116021c34189f10ce219cc308860513da1fd4413880b085210c41f683e513991a0e4ea859d0c72022c043898312861a0c4ee866d18a2180c30287d90fba17c44338b170ba230b407e80c910ca031c0f8801e90cb0cdc091859d12fe24fc2e885cf0b6630b4057847b0016218c432889b01ba063433d486793d227242ce863912fe24fc04d8983128627141c58323162e17442e785b3185a03f4057810f08f6135c0648ac7018e0da400f81f10016219c434889116392c5e2ce8b170b9d316626385ce987f16745f1468393aa167431c80a7014a1a0c61f8c2d0192051c62bc9bd15d631563ee89c898a71f243b286e713c131464ea8c3f0c72277405380a5188626f40a38c4f819230b2626c7db15d62722625c3ed1015312621b8368988f0924622c31104dd310e0f0867a98831f644f44c3f93aa18e407e8c3d8b3a174261dc357138930e605580a90f0e30de3aa87c4986b0c443d14c338fb62722618c59d0b6530be3ba86da985b16742da4c2b908e205a614c6451045309e195836a984b15fc3d34c23899e1b7a610c7750db9307e24f86b2983b125460dc4c909d930662d38ae0982f041c60ac42b06d5304e12486de982316842d18ad8981f03241ac4c0d92fe24fc04d80cd01ae2b62605c1db01aa04ba604c93110cd301e0ef8ae795ce0212602c4c70ba5300e08385d298030aec15a847697ff15fc3d04bfd86460daa5fdc1d9086a11d25fcc0d506912d8e06c8b6297ef0fbc2384bf58b7e0d6a5f9c23f0db92fc61cd8bef864a0fbc1a34bed960627225f5c88300c92fa62ce8be097cf1bfc5ed4be586522b864328ae097c7133c2e74be181b216d25efc40510152f7606c834897b712843594829886220a247dc92d11f5108e245853709851086211807308412f6640b862b16fd2e5e2c98b9697af150429e86c497ab14e42914bd38a8612fa5e8c54309852f3e364896a979b011c09a4bcb8bce1a625e4c7fb17292f1e3e48bc585e61efa5e1c73d0d892f0631d867a977f08fc1b44b9388822dca5a9c2d100f12d1e21b882496672e4c59987cf12e22ae44a28027004a2d1c3ec89790ffa1fd44aa897516a624fc01083bb082a205c1ab81a115a12d1e5998971168e25943ed87d912a225e43fa84370c8a25d4428896d176f1ddc4154b3396662e4e4b88b930fb60e144a84b9392e22edc4a64b3392e22e4c5998b5b12992ef63228b95886e209a599cbbd157225141dd8b9516e625942f48b32977b1f644bc4bb7957225141dd8bb716672ccc5c44bb78bc62e22599c93f004203c45998357174b0b441ac4b95886e2e4a55ccb9512e20e9c55c4b45969a25a255cc10712a22ae45a287f50ff625d44b08b690c2e257258fc895124623b255ccb95020e25443ee8979004e00940118ab9129a0d2c1a68b43026a1f4c1f68465080a25540f0882512ea25943bb8b1f10aa25b255cc9510fba25e44b8802500462da409a895d03c2259455c8ba50c4225d25d2c80b004e008c232846d176e2e925ddc2350e221b1a5dcc4cf0db52ede4128b4d0eee25a44b68bb5846a1c445d9c7530d8d)) (q (ReplayFast.packedGroup 6 0x1ddc1d88bed0db90a4e270869b12fe026c49f87970e3a160c4e08905120e24b44988863111e221444e800b010a019406e8243042a0c9c149820098730c941a3486993c2275443489f10d361b9c2ce897f013624fc2d984910936304c59d86df0ba62c0c62a48698b3a19142d984911826173a347c4a109d501ae3ec806b161627c4347861113ba19144f2877719d220aa347c06b10a230e4585806b0c2e2754428861113ba27c443486450e3230fc4e8406b961601ac30689dd0d1e178c4de87d913e233fe3228c428d1f33bc34789e5161601ac30689dd19fe1c344f680ab01521d4c3e18d058eea341a67fc9ed13c233fc34d8d0913a2133c68286da9a131c646784d078fea30a267fc6e30dd233fa682c7750fb227c43fa80ab0152341463b87c29a0b1dd43ec89f10fea02ac0548c770fc61f12681c3110f4d340624886b299ff33c44e84c138156029426384cf1825337e37286b28d1f27b40358b0b0c1a27746808cff0d1e201c39f8cdf13c133fe4f687f519dd1a3e34786e3100e1cfc4f087130e2a27444e084cf0dc209246194cf386221e92347c8070e7a1cfc679406b93da1a0c05580a700ce01ac4ea86370b3a1a3c34c85e90bca26f44e884cf19fe27943778d010db61f2c35086a30b6616d4403849d0e8e3032680c77719dd33fe2ce8b1113c202ac054870d0ea61f22347c0ab014a260c045868f109a215c4f889e50fea33fc4e88d0119062782680c7130a0e141425784de99ff27c44f287770fea167426786ef0ba61b84412836718652cfe2ef8b3e99fb1f2c4034cfb8fea201a67cc7d50b6933de0c7867a99eb0c8c1c5836a99e71b144f04ced880a0d22673c69b0e7e2f6a66ac7750e69317630383e496571f3c4124b2196422732585c6830156029c033806b13b22cac585862f0c6a1a6466a881119cd2c2e59589d90156029c0528c5d0c42277467689e50b4a18ec58b8cb513a226f42e785d1098e03f45854cf1815602944c1808b0a0a141c25684de99db33b462e89d91022211c6734ced98ba18844ee89d919da30e44f84ced8ff618fc6764cef8fb227c2676c823186f02ac0548c3699d72e544e44ce9886e30ca5c8c6e51721317634180ab1656029c033806b0c661a644ec89ed0fee31744f08c8313ca213c4f888070e7a219a670c7770db5334602384ec99971dd44124c5d8d0602ac59580a700ce01ac62e86330d3227b466589f1195232644e64ccb93b231746688cca967f1c4c59f4cd187da27b4667c7f71015332e4ec864f0d0602ac59580a700ce01ac62e86330d3220644ec89ed0fee021c033808b00d6209c4118b95085210c43ba89c9139a0f940bf801b0a461ccc3a987db10b1317659589d90d0602ac0538ccf19c233444f28c5d19961c3c42389dd13a227c431f8ce58b4a2f8a668cce11022276466889d119ca339e4f888678c9e16944334ce59656276434180ab014e0294033806b19aa277431784bb09fe131c66bc5a50c76173a668cb2b13b21a0c6688cd70f2e338440889d913e233944ee862113aa167c327886699cb19d442f4ce19656276434180ab014e019c035869919c218ba59fc0ab014a2cfa671c777196d338605580a70d32277405285a50c762f8c4e884bb18b213fa66bcccf19ad337e24884bb13a233763778cdb899e33662bf84ea99af02240348943011601ac3ad87350e66148c00e848b05561b1457f84150fc6205a667c75b199d334605380ab19aa32f44ee4ccf999e2cac34180ab014e0224033808b00d61e54668862f19ab212434c4cd18116333c04487951656276431089dd19a227444f28cd38c762c5a668c069128612ec36286cb0e2e334411c85c506a22c3a668c08b00d6007410285230e71333e3ba8b2b13b21a0c05580a70f0e27c46658cb713b933363878b989997215434c4cc78eca02ac054885119831c343e44cb78c7e1fec4114c53892216ca626c43110492cae59589e9196e17a44de89d90b4a314c4f8864f1899314e6208b2b93b232dc347868300ce01ac595864f13e233044ea863518a6315263fc3ed102d314e4ec864f13e2194432685a5185a16cc1c88c53198e10a4421877518fe1734664c3670dc131fe4bf809b127e174c26784d513a2179c4de80cd158e31fa663c97f013624fc66385d306de0dac26a832f158d331e4bf809b127e173408389bd0bce27442498b030dbe1f4c1b44c5398a61bb44f24cc586d62c0c1b4489391260212660c9d91656193c4f88cb70b4a17642ee8cc11379330e3c388429983274465fc7dd139232160838c57899e174a595ccb713b21694347897f013624fc62b89f10ff617ec2ff8823104e173c2e882eb0aae06d42418085112224c444288fd197e275431089ed190a201c40589e503162caa65fc5b30a52143262bccb713b216942e78c570bce133c4e84cb793b2019c03589dd0c5e32dc2f089d1197b169431d8be2986f1dd461b4cbb8eca30aa629c0ab01521b8c6294cb98afe32ba65bc9bd13ba32d631d8c4299671c444e04cb189061432657c1e10d0132b607e85d0995320cc5904c1389fe2742590c7d9164202a40528089130601ac033894313d232a4423884f0c661e1c3ee83e307ca2724154860702f6007c12f87330e7a1ed43a989e10dce1a6c35a86b304161244144848f1382131c6094ca98fba260c0438b2107ca) (ReplayFast.packedGroup 6 0x24de4d8801e926b26e400f49339332007a498c98d003d24be4c2801e925b26a400f492b9312007a494c995003d248e4d0801e922f260c00f49119302007a047c08f003d0236046801e8087010c00f40418082007a01ec03d003d00ce019801e91e324dc00f40918122007a01fc03f003d01964788064801723c4005488191e22202451c8f1114522ce47888b2810b24440424871922221c243fc91110fd2226491888890e7248c439486d924621b2485c92312152406491890090fb248c43e489592522252435c92910d5230649488c0914f24a4453489f9252227a43dc92910f5238649888e091fb24c448b48eb926223f2466c931119922fe49888be913b24c444e48df925a237a44bc92d112d238e49688ea919724b4465480192662002470c92f1001237e495880091bb24d4400433591c20cd244bc8dd0669225646f8334911b238c19a4085912e0212444c895010901964468064910f221c032487391120192005c873001521c6438800a90db21b4005486b90d6002a674c6e919d12c0e01b8b02958f00e45634ce78dde339a431c02710c5342634d8d0898170e6460548298ffa20a25c9c7fd172535261de8d489a7f0ef469f4c5f8dd6317a5adc38b16b50c4e050831283c7027c0f140df804a037a070c02501c12b3e3fe8ace8447009c111421f804e087a110c0270441044601b811084a700e412944a78052129a252c029094912a601484a88b03028c2c0404b8046012a024c0230091161605185848b07028c2c1404d8046013206ec02501b9365e3fa8aca9b2b1fd44124d45858a35126c8c0a91b212f4e0188bd297a300c45e844df8086137a26dc04309b5137602184dc80ab00f402a459b8156166a2cbc0ab0b2d1666055859881eb00b407a40f7805a03da07cc02d01f10c76054831c864302a419041e9814e07a20f6c0a703d9014601e805083df029c0f74053807a014a08dc03f0235047e01f811e823b00fc08e425d80820972090c03f024112fe01884be81f700b407d431f81520c7a0f5c0a703d5097e020825e84b7010412d44c38062130a260c0310981131601884c4847b00bc11e423b805e08ea11cc02f0471351e0168d46884700c421148638d361a84351800b0442218c49688bc9b271f4c196821f0d693646161831e9b1f1d743634d8d83c20e642384d8b834618dc03b84269b13147c39c4d878a3e1cca6c2c56d0abe1f1a6c1c7c10ac21f226c0c04f0a0935fe28f856e9afb0e2458a4d7b809e053a6bcc4b90d9935de3ae87330a6e1b126bac1c907c935ce3ab875900f135c656888169adf0a841f14883910602126b6c4cf1a5535ae2a186ca9ad31b641b44d6789de13c423d84a89acb10344054d6385d60ba41b44d618c96209a6afc0d5081a0d226aec2a105ad222e03289111115356e32785a50b9d35663e886b29aaf1cf43654d558f8215043e34d53892213aa6a8c7f51011353e34d8a74963f2c7c0424c099812002a47bc92911ed353616f82dd06d134de1058d369a970fb41f148f5926223d26a4c71f0bd61fca6a3c0c3032603e26a2c2050479350e02781449a83081c1f14d3f809e17ac0a64d3d820e27f269dc2c507c534e612786a30db934de39e86cc95a7160c56980849a6b0aa41f14d3384160d1a698c4af0d8934be2638d2e9a5734ac36d4d2f8ae213fa696c5a514e134ae3e885d29a53324c4114d2789721b12692c3eb07c606545774d238e7a1cd25cfc769173d3486042888311a9117637e8c3488b71174049845a9a3f133c2ea4d1d99ee202a224c4491a3719644134d1994322a345498a55062210c42374d178f9e0d1a68ac62b0c5201e2689c6250c4e01e213dc27d04f6141a688c6430cfe343e2a685ce9a1b01d403b841e9a17073c22f4d098dce1b7a593cb2700621b22674c69b17b530ee1958b8388560da2590c0411705247e18c878f0f8d224601680310b89223e1928323147522164d88098910724b44474869925a247a149cb0b0c2e27542ce806b0c2227744f489e112fe026c49f86e70d3621a42f88123052616cc24d85b50db62cec36f85d30b9e0ba458180af0c8e11ce0428111112a248c4544293898e2c2c30b806b0c2227a44ee88690bda17c44f089d50b3a02ac05285b30922128c28085b5052627c4633806b161618444ee861713aa16744f488690be217b426389e10dce16cc25180a50156124428085b5052627c406484d509ae1a6c4bf80a9013624fc4f287231642174432388850dba08fc4488c3b050a082c35a874300ca220c496888f010a0c243d2867708e530ee4bf809b127e0ec41db89c9138a034c5634473847e1a6c373897f0152029404d893f050a082c35a87430f3e0194441892d111e0214173847508e60e6c1f68c3a912325fc04d893f01a22b1c62a488581921b9c4bf809b127e1dec04288911262221467486810f321e74596820b1a1201940c880db08ee27141c183589a13082c05480a7014a30041c18391028a0a141bf89c899d3026c49f867703be01945f6c743061e1e9a590c0c9161618444ee84d509ae1a0c4bf80a7014a026c49f80fd0b9a02bc0a2867b07060ec41db81d9139227141918ac70dba0da43ba842908562c844214293819227a44f084d509ae048c34d86e712fe029c052809b127e19142e886790cf603f405781d903be051414989e50e46))) (q (q (ReplayFast.packedGroup 6 0x3aba75ec0db01a62fac4438ae110f6090c75dc04b04d93ae659e875b0e261b1c1688b089d6f25ec4f885af160a2a6c59e875b1a1a2c2416382d115be12fc3654eb58ffa288c3e689a917e22a6c105875b18a61b2a1fbce0f07ed3ace1f78d8c87ef288c1fb8aa51d631f6c7564eaf93522a6a756c99114993aae3ad86c69c7b1f6c52644d184ca1b7a1fbc9ef136e25e419285f7073e3a1c1fb83ef17e20d2410680d31d561344747816307ad13461cf832513de26dc4bc83ef069203640698bf1041a0fdc743842b085a10bc74d86430b3a17442e7811109a238f2755c8af116221ac24b88729d53027405082709d4f0a4439a470389421c0c752c5b30fa22cba751c2e105d209aa74cc5f71d313a8624087d69d3f0fb40a883d69d3b220c5f584a30b753a6e441889317d6125c580886a9d333a1c192881707da0f5c1ea82e51603168c58044978b42125c2d94e9789221b2a74acb810cf13a4e365896a9d230a7c39a4e8f87de3a360ec84709d17077c33d4e898fb6283a743c32507f23a1606d83489cdf37d473787fd16ee2a9a741c01700260102740c04704dd39fe3af86ca9cfb011c2784e7b8e8239e62be87a09cef227406f4e75843630e2739c21b0d7539be6fa8e6f1c1e2a9a738c777153d39be7078b778c2e29f2172c2e516ed39b63518ac49cc30e7c2cf89db12ca268c192821b0fae39841a5869d0d3e036c0698ae11be62faa735c70d1cd31ddc5464e67892216da732c4910416398e3ad86ca9cc30e7c1fbc32507ed397e1a58e5d8fa216c435b4cf38afe33ca72dc5a10b462b8272cc5ad10d5395e40b862b15a139563a780651239394e10d8c609ca31c2c5334c618d6e31841a54e4f8b561f5a726c24704862b12725c3ef0691392644188f29c8f15e433c4e458d921b1416982389c872f5c2cb4e41862211ba1fbc3f71c57085c1a34e258622266270bcd150ee2205c16882c70d961cd439c84b50ace2f526face171c561a946ef8df91c4a2a4c4bc89b714fa2a246fa8a389147129c06e88a311f138fe3ad88170d8a150c0d1862e9c7b21b44544e398b3a173a715ce171bbe37e47158e39154e1f6c2208a4a9c73377c7128a890b4a27c44bd8e391c771d6c363881705a2345271cc7131c6f2f8c5374e3586220e5c2374e33913e22ba718c89b01bd38be3ad86c49c5b1c343634e2b9c2e377c6fc8e2b1b7a2a9a715cdf91c42377c7128aa5151216942e78bf104161d6c26786cb097629ba714c7071c4f0c446124e259bbe37e46de4e179bbe37e470b8dbd1535388e3ed8a449c2f37e470b8e219472387e7078a2e9c3b11142218ae69c2f385c6fc8e0f1bf9386e092867a9c33037c43688a09c2f26a450c4e15946e26a45104e138dc61ad2708c7db1449383e2188b7282bf057c56c4e0d913e221a705c57f09dd38262158a4c9c0f028c04f867e9bf737ec2ff4901916224042864e05951618ec54049d993b2005c0098015124537d61928df49c07129c00588f89c030c943eb4dff942a26a45154dfd9352288a6fdc5d10d3606bc3eb8161064e21ac4574187835202dc0c381609bf31ff43ff8a889beb16943eb85b3185a17ec24080d30a5237d425388f31bef1a8c5704df58b9e138c33c4df3894616ca6f8c69b0fad37be31d8a2c9bdb29cc31d8a709bd723ac2864de9874a379e1cd8a0c9bcb37941c9839f14493796506838b141d26a61f789a89bc71ff43fd8a529bc31ff46dd4ddf9bbe19143278a7e9bbf2a4c31d8a889bbb0cac1b44ddb85361cda2afc55f0ad214126ecc42b07ea11ba6ebc2a91a4937562be857715cd374e08385d49ba3374450783a913ed37461ca839313e5373e0e4817e9b9b0ea402382709b972a6c3808a229b930be417e82089b8f0aa46b987349b8b35cc3994dc3812e159439d899d055537062b48565091d36fe0e6811e9b7736ec6dec431104d36ee5ca8a3a888311044134c819536288c6408a4c9b7315b43ca8db7812619c2337c02f005a0d62335c66f012a19aa6dac7ad0f6a1cca6d9c7f90fea297a6d8c4ad09fd36be37e8707152d015605280549b5b36b4507838f13e536b61d1838d13ed36ae52289b9144936a64ff81071481369e3198da5834217124dac6830c2a26d26d1c7f70ff2294a6d0c2c30e6926c600c89b09b3f1fe464b88070e7e28c26cec69b0492366e3eb86df0b97172c1b64d998e6626743b94d938e6a36463658995840a26526a2c9f5076a28924dcc21b166926d63018619133a01e24d8c0eb135b0d641ab82d1047526a6192839716092696215838d08dd2686290848e933b1ccc164873a933307841d18476932b0b1411c4991865610ac1c68b069313086459649858646364a4c1c6e71699007e4b7801e9303257c4c4497792a626124b1c9771305250e4b38980926f25cc49b493592f624d2499c95b126524c64a78930925f251c497492d92d624b2495c94b125524a64ab89289247258c49140999286026248bc943122d24464a08910807b00ac01e4033927200ca478c02111e126360178d4492770bb46c8405580560152028c02b00a1014e0158052809702740254049813a0122026c09d0099012e01a804a809300d4024404d806a013204cc93b0131005e00b8098802b005404c40138026026200fc9ad003d26264ce801e930b264400f4983936a007a4c0c9a5003d) (ReplayFast.packedGroup 6 0x1d244438beb10d6169c26a85d7090e154c7de4fd3954e3f46202832307060d1a7e6ca231f93086c77b4fc58fb6293419187eb07063f145538fc9077a288c7e68405068d3f163ed8a4d0fd61f9c1c18fc514463f347ea873d1fa62cf47e84fd386463f4a7eaca231f9a293419188171fa70fb41a34fc58fb629343f387ed07060ef47e24fd198be2a6a7e7c19707d13f36105821b1f993f161918a0b020e3f3c52f8a0b1f8a0cdc4f8897b06920fb440b8fd117d229f27e8c5c51a2a03d416483e89f9f0c8c60a4fcd8d922a6a7e4c7ed14163f147e48aa69f970f941f582c7084d3f263ed8a4d06460e0c6764fc787ca0b1c1f54fc5819203642e28a7c9f8708d43634fc186221c1c3d24fbf8812076c23b4fbd86d63e8c21a88829f771f4c1a34fb988a20f8a7dbcae30ffe29527dac2350ebe1d741aa8359033e01e27d9c7f91f632b8c52a4faf93ba0054009894295af085456b4fad88161d2c4044fab8d3e0c9c3eb44e38d361b943bb84e30db53ea601d8faa89c71fd43bb88230aaa138c01d88251f5206e4372869b0e7e3df43d08883120a1acc2aa852d0c8a16027d5cae51f4d138e3bb86e50d361cfc3d084e30d653ea61738b869f4f15547d2c1b915853e8e1b582e706d93e862d384c90ba53e7e6b287cf1abd3e76065832906912d962e281a316c93e6e38b804f0a053e6600a8017007d3e5e3298b9c9ceb0e7c73a4f958146027427889ce9f27167c2ff4f918c4218345434f8f85620f527c6c6f914353ce664b8f38990f082c6434f8b8de23e263bb8f7c9f0f034c4354ed587aa3b544124f3f91163cfa79cc3f71e72288478e86110c9e285a7c2c30908dd3e0e1cc8bdc9e730fdc78e8f831e722a7a7c1cf390c22193c5414f8189e612242604f7f892203242db4f7d814602843d24f7b8ffa110c7bcc77f10492d7e3b78b5e9eef3aa410d89de9ee3127427546838d063dc27bac62112bd3dce01780311cc53dc605380ab0d313dbe01d80370ba53db643b804a9ed701944864e7389461d047394f69893a16ca7b3c4cf1ecb1b6c3e885ce9ec73d647b0cf5d17d63d7e3a288069ebb0ffc4054f5b9a3a391c5f54f5987fa3d5e3a388089eab0b84174826e9c3f0e8c0f0847487ef0fdc70f4f539cde28e27a8c7430f453d3e35182430db926962458537098112162188f0c87ef325c1e683f7154e26942424f4b899e13aa757c87b110d269651183ef10a22a841888a23134a38f2242c3cd144612147574f238cf206b43404485879a2a9c552848507ee3c8c3b28bf1041635ae6b58f4a9e9b15f429887a09e971b2c36387ad0e1e3d2656084be9c33167c2d94485879a2a9c24286171bbd12161e68a9314462a9455385af136e25e462186171bf22a241f7839f064a16943eb8bf106923c642e7820d1dd6121470c4e2d89923d0268cc2df04dd0f361fb83cd1cde286468c8a911c5a3d22730ce6103c538b63fe839707f6202439e89a9166a2a2c1058e2c9e9339bc1fb83cd10ba346650c83c910a20fbc1cb8d189e8f1b1c3658713097d3d163ed89c69e8712ec2e24f418b4e173a6eac0a31ba93cfe48d874c9e7b052c0a6819903d53cee3fe88269e7310c471a4f3790221cca71ac3ef1c693cd6263848e879b0fdc1e6880310b53cce25d8f318e1e3cbe3a986c49e5b0b1c39a4f2b8d963ca64ca87389e4f036c6164f258afa19e2791c85f07ed3c862188eb2879b0f347378f1d1bbe185c5484f1982b217fa730c8891175382e284873281eb064c06180f4806b00ec01a8e0b132d0f363fe8e6f15222a3c6de8a7314321ff478c8a7f1cc22a2c2cf8a19073e1ff42d984910eb61b2c105899518721ce439a85090eea18041e688249e3328641cf8a7313b6268c3fe85f71e3210c44128b7907de0b96192834907ae0f5406981b305c92fe61f783d687f30c941fc8bf89e3f01242774f1d8ffa36f278dc0a3013e1a0278cc39f1d0d0ace1fe880905660f5278bc573099613ba76ec74b131138862188f0e87ef3b741fb83c91b66388278ac52f15cd3c4e1248ddc9e2314d42cb4f0f87ea3c360f084709e1712742784f09938a004c00b801512613c1e72686dc9e0b310c5054f03833a053a780c77714ed3bfe0d780b702c53bf607e8c949df706d40d581329df306e43218ac29def1a6c37586b685c70b8c14a4ef5915a058a779c01512553bc600a89369ddf2d6c4a84e0d9c1a037a158c1f505620a52776c5d50b9e02ec0884eeb815e16a42e84ee98ae619fa773c02500462ae40984ee58a32165a771c7db147d3b8625d86cc9dbf16a405b85d09dbb325c1fb4edb835619ea76cc3fb10123b5e1ea88250e7a3b561488cd496e3195c5b84ed38aae173a768c65717393a563248e9487ef0fdc70fce1f14713b3e3fe8b729d9b128c5734ecb8eee28ca764c0d702693b1e40b87711611387e3fe8e1e9d8b220c5618eb70b6a16cc251849b17d603446044ec39d6e16ca760c0d7019a2fac24b8c089d7f23ac5614e998d3e1a746044df58c8a30f21fbcdf507ee2a4474c861714e53a6650c8a930ffa10c41cb83ef1cea2a2c4ed89a3079220944138e990eca346274cc55907de3a640d6847087ef0fdc7378aa69d6f16842d18c089d6b220c449886b092e2faa737c7fd1c1d0fde7378df507ee1ff45118eb5154a0e5c4bd89f107de0c941e48eb71d72)) (q (ReplayFast.packedGroup 6 0x259c6af894706460e144a089390022003c006842b07de41cc4c0906d0bc2256c23881df03b230e41a48ddd06d611bc057826304d309a46a680df11362284441887d00923c5a836c33700de01b41e4841f07de254c2158d5f128e0e14016802b08e2074c8368146a0e7254c1c283ef187210ac6ee81f320de0c8c742820d12ce16744a08939004211bc15a8d4d1d36190c59b506b92a60e14008800f001a11c45fb83ed20d53abe7578048a0e3155436d506783a611c2829c2f50e69373e17f8460841b08348339052813301b4008800f001a198c332865f1b9e026449187ff12522bf61538afca0d3197c6e75067841a254c21b8011001e00346af89470bd2419c1de892b1e170c8c1c28b06979f10cc12283688d13193c5ca420da0d2257c4a986751abe251c19183850022003c00689370d12179c4ad8bcf1d0a41bc78584331a9a11d40f188b7117221ec106506f86460e1421a810f06d53c2e834895f0022003c00689371abe251c34485e7179e256c2ce8337128224e4016802b1e1621e456184cb0b9e174c2a780fd09de012413083c10d220512785c953070a0c8c834895f0022003c00689371abe251c34485e7179e3a144ad859d128224e4010820d10ee21ec44184cb0b9e174c2a7810d09d6127424988871812100410883469d0b100c742420d92820084106840120dd2f3e4ad8031005e1b8c37f8bce841b0d241a380d3128224e401090711812083410880491e1541c62498c3084d30c0c11f802b005e1b8c1348289129541be572849d18613c2e572902f1e153fbe0e981468d130cdc6af894720ce0f04008800f001a24dc130906912be16744a98d5f128e0c8c1c28941127200b40158021001a41bc344814701fa04848368fa306da174c0d283ed06920d1c06981f31c7d1a264a98011001e00340e98bf70d1224a25fbc38508562fda344cd5f128e07940e9906912be16744a9838500da003483883ed08e210a421b897b109218440bf83eb0d12210c17c8fee8d1300c401586390d12173c26384ff099e256a838cd5f128e07940e9906912be254c191838500da003483a847106d60da48168475080204340878d4d20ee41cc036800d08c20bdc83883e8a0ef250449c806d00420034308817f07ca114c04c8549049e3ad283ac06d001a10a4839c3e520e318440bf506f92a60e14834895f0b3a357c4a38323066e250449c806f00da00b40158011001e00840068963084e10141a4834701b6034c836814703a611c423b8c01086610d481c886316762b0c4418ae511aa0c4c3a2880ea0db254c19183850022003c00680fd024207141b581cb085641ae1f28928a0d3357c4a385dd1121419e016802b001a052c0a79065837e0482831c437162941866048fa69abf357c5f4895ea0bf2ebc00f4d5f9abe259c008800f001a417c3068922a0bf0034008800f1abe259c310905d92c6416e3fb8bdea0b30a9c1f55051849224aa6afc00d001e00446af8963188641444c08f158c2e18ec4914d5f92a607841918385080a357c1a38d8d180210cc21a81e1128224e40108c43101e1a042a78f14a0af190c77450558b4a18ec57550538fb225ea828c953020e07841c280d9025d413e807897aa09b1cfc407504b84360d2a824c8f310ee012c06c84a4a08f1d24403504581620582821c40b1ead41063a98031005e1c44366503f8bfe10a40a883e491cf21cc4734edb8c8e3b6a81ec10f0ba140ee0268130a07300c401786e30dce2f3a7b1c7f91ec53a3e2178e8e9ac31ff42228d60a06f0e845ee50358b3e16d25cdc77d173540ce3be8657105540c623a818f08dd40be2968c30a05b40a4238902b831a30b2814c1911859409e3d284690d0140963be86491045408e10a8eb6a0430c246b187a296df195c5b7501f87ea202280ec3fb1011406e2bf86809d2700c40178e92a033087480bc401068d40561538734989b1ff46265011a022201a809c6ab0b6d40463eb86a70b65403e3fa8bdea01b1c0410d86b4a017199404c500981fa074c0a250078ea61b2a802ce5b200722f410f50018d3a1a7c5704fff80de00ac017828b051e0bbc18f4ffd862209aa7fdc24904d53fe63bb87a2991309246444ff78c9e2f227fac79f04e13fce0a7814b037e07aa7f8c7550e653fbe3c880989fdb1f344034feb8dbe04147264fe98e7e007a7f3cb01043a08547f2c0db1fc7128c24d8ad89d271cf439f8e929fc316745754fdf838e11627eec74b080e203a7edc75f0eba01e27e6c2490d420db4086886a9f8b0eec7a4c0f106ad3ae61f6835a9caf1c642834e3f89aa135c5624e3b8836107403c4b31902e106c20e8b308baf1f6c52687eb0fce27c44bd8fc50922175c72b8a0b077a288c1248e3b1f9a2a6c7a48e3f14dd2d4e40b86c703462d4a71fceb90eb62cf471f86c705a2344a7a4c4e1099e1bdc37087751aee1d6c7a44e3b892227c44bd8fcd1c762a6a72bc5d71f8a1f6c52687e70706041c24883231fb627c44bd8c1514be395c20b8d149fb310a41f24fd18b3e2f822ebc5d715361fac7ec873d0d8e082c55387db1fa229327edcb6314f93f665538fd3880a203a2ebcaa71f8a12443ed8a4d06460e0c7e683bd141610147e985d706913f5e2ca85049fab122426f45d7843a0854202832301aa032c08389ef136e25e42eb880e9ba7190c6e945d78d36) (ReplayFast.packedGroup 6 0x8408381d515d60dbc2e9855504823ad283ecbcf12a621f4197907b821a0daa83cc87d179e40b2835c32f0b461f5a828c011001a003c81c893310fa2f3c4a9900708de0c0c106896f20d608fc834905098d741d404c8165129e00b401785e118d541a6015802f0e3a0a2281cc011001e003483a89370dfe41a483c9039093e1a6c35950798022003c0069075126e401c83486ff10fa2f3c23782b5165941ae4a98011001e003443e8bcf02ca253c1b48ddd0f9e24a44049078a0d321f45e789530022003c0069075126e401c23782b90dfe11c40b2894f005a00bc8399039093e14bc3a484f112c6099c835894b06b2255c1db832b125e04ac1b550398022003c0069075126e401c83986ff10fa2f3c238846f207241a44c0507392a60044007800d10fa2f3c0b2894f06d237748395079a0d6258a834c941004241e457288d7005a00bc0b2894f06b2083483a809905ba0c4c13083c50bba41a40ec8966a0f302640ef81db12ce17744a35069805a00bc0b2894f06b2083483a8941127200845f58ae5110622dc46b831304c2099c1e281231e2e078a81cc011001e003483a89370dfe21f45e78953200e11c44a08939004212842dd85b3031a1f542d185a11cba221c1b481f310d5401e0b2894f005a00bc75c4e9383c2310c6afc6810a9e160a106c011001e00341068e9312c5083643e8011001e00344a98165129e41ac4ab832b179e0dac016802f06b20d6c1f6846f0622252c1db820c979f05944a7802d005e3ae4006800f0022254c2158929086e25ec214806d1abe25bc3c39007109e2f3c421906915f9401e008800d001e254c21b8d5f12de05944a7842b125241ac4b1900712d61a6c83a8937207210d42198941127200844b3880b101e3f743e687491676220c042890517d624940ef87850d021b6c2678582979f213c5e78842a00f00c401790069abf0044007800d12a605944a7842b125241ac6af8962a0ef1e7c23b5075813205944a7802d005e1fb41ac409982ca253c016802f06b60fb44a9800d001e004404c832b20e724a483589630f9e202a835c02d005e402e20a835a9fdf24bc761c10706dd09a624d85b2813305944a7895300da00b4008800f00e200340178269085624a404c835b082a224431b409992a609a421b897b001a004400780991092213c4b1801f1d2705944a7802d005e0d6c1f68d5e81330044007800d04d2254c2158929086e25ec2148165129e00b4017835b07da10544b1809910861e1c00f8d5f9d26203a04cc099101509a643e8268979f198c805487d82ca253c1c1866e8997250449c80210dbe1b742ab8ac315ca128c77b820f1d8509a64a9836b01fa05944a7802d00560044007800d005e0d6c1f6847103a6051c106c107125d0596106896702ca25ec3228953086e0c8c1c28bbd10560da43e686d90b9d05963ec8164837b15fc3d24165837a0034008800f02ca22444c0416590fa06f45e784cb02ca0034008800f041a259c49b8953037a2f3c2658d5f128e00b401580fd021a0d9c0a3826903a619ea5e7c953041a357c4a38323070a01b4016802b06d603f483581468997254c6af894706460e14016802b086635347d1847501fa3fba0dec953041a259c008800f001a24dc1c28d5f128e0c8c19b81bd12be132c13083c120e62f3c4a98385064608344b38e2b1d0a41bc4a0893900422b0c74d8ae5000a0904817836906da09a433c50738b3a00b401586431a22402461e4e2b880238aa265c953070a0c8c265905788663c5612883688997252c4a98385064608344b381bd12be3a1483784cb06d60da40868d21049e16744a0893900423a6c3218e3f0b9d34862008347192b0ad423744cb841a06f42f68953070a0c8c4b38011001e003449b895f0b3a41bc43e8941127200c4010802f02ca04341b382690b9e38fc26b86a315861f5c46684cb042a25ac38b86c88997345c1008401052d09a64a089390b9a3be46188939004209a43518481181109a681c86de82cb254c1c28323041a259c742859d20de250449c802106da30f42e9863b1df2190c456816504d230c423d8ac684d3034c05f41bd92a608344b3838520de357c4a383230bc2256c1348433037a132c2d4810d18ad132e4a0893909963be456185730cf1132e2d789411272227464a90571a42132a64ac1df08ca037c1a444cb913a16bc4a08011001e008400684cb01be0d24202840112c62b9430b8579124618ec33f44cb80be100c23b901b062506f64a98269086608344b3906f1abe251c19b8941127200b40158261078206f477c8ac30996415c80485d4837b0cdc13083c1001a0044007887d125209a421485af041a259c6af894700de01b4016802b113a325407e9073028a07ac0de83e51d163c542134c9592a60e141918c94a0e7254c1068385001a0044007887d1252357c4a3832300da00b401580fd021a051406f81eb037a327c1a4426992a608344b383851abe251c191833700da00b4015836b01fa41b4134826107820514835c1d303d607040de906aa0db100c0ef847084d3254c1918385041a259c1b5810d06d216bc8378941127200440078021001a09a4202840112c6185c49185a50c76391c2e78ae5110e132c2648ac3049621aa134c95306460e14106896706d604341b4906f1abe250449c834904d211ba43ec953041a)))) (q (q (q (ReplayFast.packedGroup 6 0x44007800d12561bac34d8b3b128224e4010897b1c990d4e08283528997035c136826b024e3b341a9c651187901c6106896b0022003c006892b0dd61a6c036897300e20262133c20d12d60044007800d12561bac34d806d12e60264306895f04ce01c61da83ad126e24c4806821b0cde3bdc597807084cf08344b585f70022003c006892b0dd61a6c0368973013224bc4a383af126e256c13386dd09963af41a9820f04da049c6164ebda0820262265c20d12d625cc008800f001a24ac375806d0132251c1d789370bee24bc1338fff0d361b744ad859d167630f475e8fef03b6132c820c78302c93ffe185821904d53fbe106896b0022003c006892b0dd625cc4a08939004204bc06b80cd1d9a11d413582eb041e38fa766c20d12d6250449c802106160c147668c309d7b026432c816484cf256c008800f001a24ac4b9824704860d4c61e8ebd03aa06e4099826708e93af61238243128224e40108e3f12f703346164353928224e4010835292b71674106896b0022003c006892b0dd61a6c59d8941127200842e98d09020a04041238e4d1586126c24388eb12971acc295850e826308344b5859d0b6e126c375869b128224e40108131026a041408081db1c9a09b41378219060a132a4a3c011001a003c497892b12e624c406c866e86ff1bac26784a119a101c6298849b128e01c41bf466f841a25ac10d8c5f1dee0d341a582bf06f3100c106896b12820084298849b00e22faa1a9c105020238fa06ac40d01aa0d3209cc4e3003d046e2d28ebc80e324e40108329064e2b82036c011001e00348398937023601b400f8fff125608344b58099006200ac008800f001a1f744bd87771722133c7e084c7126601be2b8850080db01bc03680710cde107c09c407180e204e6007800d002200bc01683531262046c8398937041a25ac09c895f006200ac3738fef12ce256c1bc89330a0e179c5f4892e86f308344b5813912be0044007800d20e624dc08d802b005e0de4267894b1a1208fc145495b841a25ac2b8859512b640262508f4a9fdf04e44af8011001e003404c87dd12f600bc0168353201224c2038c11b0022003c006813912be0264037806d006200ac01783ed0fba19bc4bd8931084e16747f787750eaa1cd439983dd054e01c442a89670c8a37d42e78be301fa131c49983810a02096c3de828e80e3003c00680110cde24c408d813912be01c43df855b2012148c30889669fdf08344b589730022003c0069073126e1a6c373811b006200ac01786dd0db608fc26384cf051624cc49585010436165468b8c2912cd3af632785d097bb0784097496f9702161208dc02d005e046c82049578f9a16ca08dc9730dc608344b5813912be24e4010811b12de255c4a5871d12b6128434d86b3165e0af410a85bb01a6036406d8bdd0a5e125c2788ae1183721dc0244bdd928224e40108ae517d621e457080491835255e371820d12d6250449c802104360de462f8ef70946126c1bf8329064e2b844358947069a10042018886928f08344b5849b0946086c4a08939004203648248ebd057209c21bfc20d12d6086c4a0893900420d2c71580d91d790de6106896b04361c0a08dd073041a1e5c391879712e6004400690730dc604e44af820d013201bc018802b005e1c841bc906901fa0dfc14287dd06060c7c4bd809701261ddc6fa84df02361e944b385710bce13fa1bfc37f01310de63cb820d12d60264037802d005600bc2148fef050a08fc1bc8b8712f611444ab832507de2f74238894703a6350a804c02d005619145f48df50cf640244a34139a0e60044006800f0272258c04c8165001e0034008866f201e24c283ec43b15cd04e63108138a0f31fec327882682730044006800f126e04e4497866f1262259c83c89630c2e32d449150798132413e3ee904ea0eb169431d85d08273003c00680110cde24c42d7806d005a00ac09c814f029606fc0f58f750c1a41464b1905b124504e6106896b0d361b9c007800d002219bc4988973128224e4016802b004217742f0896712b6133c68486db047e0ba409c814501fa3e8468f85d30c76191c32185a91246224c30b886b12c610145e74139813201b409c81eb03820e024b9d05112e641ce3ed8098a0a30e0c016802f20a141a6106896b01320e0411f87dd170e25ea829c59d0ba541461cd904186b2253a81cc56d0e65401e0d581ad104d3fbe178831e9ee7096c17e90529aaf0ca43eb487d87560d62106c011001a003c016802f041a0fb41ad8931080a21f2635c8c504a50836018802f1aae08324a9c2e712a52f3e0fe81f3068d254e16e846e841b0044006800f041a21f67b98962841b026440487f502cb1f744bd4099841a25bc04c896b02ca41044a5416582ca253c016802f06b60fb44a9824920e50266008800f001a08344b78bcf12a621f40b2894f005600bc803846f060640e449980990e3a41a4147823f076e3fba04cc87d179e0044007800d0132401c2389039126641f423790510572250449c8021125631ac182895f20f241fc4a385e712ce076483a8893110e190c2978678a0eb0044007800d20ea24dc4a9887d179e401c238905108de0ae481c893320fa24ac1828c6b12be41e483f859d0e02059449c802110f6227c02580dd0b6e1ac424d826d048221aa83fc59d179e254c43e89411272) (ReplayFast.packedGroup 6 0x32cc4e88cf113aa167461e85cf098e135426b8c130a0a124438b870f0b6e27044f28eeb0eee208c41587cb036a3c1a659c97f015602a404d893f099e2f8c2ea8f650f9a1f442d485a70eea1ddc3c088270dbe27940da87531c9a32cc3e1436193c20d8414989dd215a27b2678ccf10e1e12ec4f28c13216b1ddc7b250b1a16242ce05580a501161b8c37990ab13a142c632289dd010e0224045864f13b218344ea859d0c2227b43fa86570cb225fc04d893f0b66124460985b519f6202c0c88531057e2b9456187830dc20b9c6ca50af85d638fa856c6450fea25fc04d893f1a3a33ec6838ed116e61d2c3a487831db62b9a1b0d0a713da138c373897f0156029404d893f01162c2c67d860d0e7a27542ce85b50b660d8424884a10eea274485484fea15714147ea8506a153137c2468732a14f1a9414950a5810a232412950a38eba12cc399856b091d42861fa8a3aa13f10541f145cb8faa172a75dc7cf06da04340838369036a1f2c36e84cf1ac638fc441820f10ee3aea84ec81f0cb540ee3e685b31602036c81d880ea13706845e99099803603da84bc2a90e71423e1ac8355033e423a84ac355212710442098078a1230d641aa86c70d92067c2a2908f85aa01e2846ce830d8d422e43a892695f31cac1698af91a492bb61538aeca1130a9c1f182ff0e693de616f8f78a10f0f941f581a3058e01e27f5cf650b9e17543c087d10b4e16a47f5508587720eec02850838a8e068c03c4e598b563962840c3310fad06c63fd863f196e16cc25184a11f26209c74a867903620bac569507f8c4e344c5bf9073882e205a834c749183d418672386790cf615cc0c78ae6a0bb272400a8013002e25da828c82516f2401c1708ac2a09f29745c18a4a8d7700a401386baa09341ac196886aa0830e6c5ef84051fa62c043e78d1712ae3a1481dc2bd099614c479f4fef81d603cc0bf4fe7937a005400b8013125d3f6e1918df09f6b0c8c1c283689f4b15f43374f99941a28944c88a269eeb13dc5e94f418ffe1f5a766c30f15cd003e10e800e9d8f11ec7a04b31820e3152006c00d166138ee0068e3a9d8300347cc4b5f801a2d7a75ec00d1fb535c60068d709d0700347da4b53801a2d4a5b2c00d16c9385e0068ec69c1b00347414dd7801a385a6e3c00d1b8d37160068dd6811f00340474d73801a37124dac00d13690236006808c807f003401f4091801a0242020c00d0081010e00680429a2b003468a4b9f801a2e7a689c00d1a2534960068d249a5f00346b94bd9801a2f625bfc00d16fd2c260068b08965300345944aff801a2bfa03cc00d00f12bbe0068aee95a300345684af5801a2bd2605c1a3032e0f9a58fcfe718592b5e3fd864f104525ee73d8bea92e717840a3496b8a6e148a4b3c2cd063d257e1d38f0c92b70b1c39c494f8e7e2cb24a3c2c5055525061c58c728ec3153c7d2441d801a1d6c496891715a210743b087630eaa010c01e80910c56344c58481a11302130c2cc892306ae0d6c2cf823b04fa16cc28084a1126524e60d0889186ae0d6c1dc823a911b196421d882a8cdf191433c44cb8946126c56b440b8f9e1f4c0598823104a1b6c36e847b03fa0b9c83043618fea201c4058823104a064415f85b30a62222c48d874d20220d040dc87d301660f2c36d86dd0aaa07f41738361010a22321e3cb3b09aa099e287848682631a6c0b2813104ca099a1bcc5d30aaa1742098cb2d131204c2133ce4d158609ac15c8ae484cb091c75186dc841b04142e881ad025d059610c8131841e2b6204cc32300e31f744bb406d842a0c9c1a540318eaa1efa016c7ff0057193c6de4021901200463e586b4801f3eb42058d16801b08344b58973001e0034008809900da00ac1d58931076624dc1d8892f005a257c06c802f0dce098434d8941127200842ce8b3b0b6e128c250849b006208540388403205a302c0ed8f9d08ee041460482df158501c64a0893900422fac5728ae110f2040481d4031841a25ac0178b2d069a0de41a5402f880208741a6402d801a0044007802f124601b404c802b076224bc0168cb512cd00be008800f001a0264036802b075624c430b904f12c500b6008800f001a0264036802b075624c4008800f001a1834310905080570044007800d125608344b58031005604c44b3802d0b5e16748398071125e17c40f0837f126600bc2e78d2f0cfd00be0988967013219140b2402da0e60034008800f130204c44b3892b00da25cc106896b0132250401082651246185c4b1802d02460eb4498821b18be10143a4874b069a345c1a38d6506523832016c011001e0034495806d12e602641af8941127200b4017892f078e0784340835b188632642a783ed0c8a191c4cc8471060a2c7c22542658022003c00689670b4a18ec5f1893311221784621892e82630044007800d04ce248c098898104ca24c47ba905c84cb0044007800d005a00bc1ad83ed0c42333c4b14131841a25ac2d28011001e003449586eb0d3601b44b9809900e224bc265821b041e253c1d7893716760d4c0988d090dba30b4106896b0dd6250449c8021019a38fc18282eb04de04b423a4131841a25ac1078219128224e4010824704ca2b0c4418ec10261132e106896b0022003c006892b1dee126c375869b00e224bc2d28973167619bc2658c2c8cdf08344b583530b4a)) (q (ReplayFast.packedGroup 6 0x324442589e9024e27741d387490e96078404d893f043610147cf88d6a24b11c423b82df0625235e238847715ca0b7c46b831298cf253c4f2829318ce27c2645c293191627c2891c4a11861448606b90f5223f1f342da494fa23a27a409389dd214e27b4372873f129e0a4c4f8897f013624fc0f083a71802320c621904d0d021f3c87184090fba27248108dd50afa2fac0db8fbca23b0a4c677511b8856315288cc5f109fd35666ac85b2a22f0c8c1b65115880e300401051138d3e07cc35a51018f06365417390fc9afb082c35a4865864635f2149c8650fb60a4a7ffce571faa1412149c12713ba19144f4886506be0a4c3c087830eee279440c877522020d84889867b0dce049c4ee897f013624fc0ef81e103b2224c44188a717d63bb436c84cf13a21c744e083a51ffd444e09389dd12fe026c33d81e103b226f444988a71dda133c4e885e113aa44462ce8df2a21f0ae415f8476a21b14bc340510b856e0c4a884c3ad06a93ba63248ee8a20f21e40254293824e27743528d07052543f634d86dc90cb272487e89c110ca332a882c74317d5332e34d86eb163530de3bb89e510a230da432c0870112022c09389dd13922f244ec8ccb0eea43f44e0838d086e20642308777049227943aa87330e6a14848818fb51bba21944e24ccb93da332c27189e49997049c4e489ed220a1fd421b8819015602a466587c30f8a1f8c42d510593da43fe39e8cfaa1fb02ac05480a5011243f44f290ff0eea44144f4871b0f8e1f0c428873d13da365c4e283b9051a097c05480a5051e080c1465105a1fe272409389dd072219145de87cd0f9e173c36c8c48a207021c033910300320aa40be5103811201a448b817b05552f2631f8bc8a203049c05580a90f8e1f0c3aa885aa1ff272421b86a51b2a0a4e14989eca1fb272421b812713ba1ddc322882aa1f7097c1424ae98e7a2ba287bc40506460d225e6cbcd062543562d2864f17c5049e09389d50c1a2c2a205c827037706d42e84127a1aa27b420589f10fea049c87b85e713a2167487a8f69037543d6204880a8377167420589f121aa27b487a90fb0fea25fc04d8b710376220a87dc12721ee179c4e8840b13e201ac4f490f521aa27b43fa81230cea026c49f8877116a24145f581e3080e43e41d280490fea1bcc267880909de1d1c4b750f9880e202415c8476a1ef102c4f8806b06c227a287ac40b13e210ec86a89ed0fea43d441340c1814e0294033814f029a030407c50f5881619644f84ecd87220dba670c3091d99304e3a3830f0f45102e618859d08152cc606e81e3035a3baa205c1270922102c341c0a7014a304c61685d3019203f40a3440b881621344f4884f13ca1bb409390d513da25fc05380a5013624fc2f389d1099e127424985cf0ba616d407e81b7015e03240a2868316761b7c7268ac713820ec44e4468392fe026c49f87cb0d46202c7ab8ae120522faa205c127024643544f6897f014e029404d893f0d0617a42f3859d13d2274420589e50e0a16cc24884a1092627842da80c9099e2f8c2e980fd036e02bc3ee814513922cc43ba86e11a7209245638ae10aea303643b8f1e96630e0c4f489e50c721f744e489d10e0a25fc04d893f108610a4598873d100e438c3e78cc496631b14365827d0e51102e09386830bce27443c380a901561f1439e8ce902531d4c4f0412780d643544f68127081627c458587dd139216744de85b31662174c23d85b501ae17dc34185af0cea026c49f89e90be613841ca81291016201c29882bf00ca303447c832d191b4044253440b8b5e049c341806b0be633844f2859d21aa27b43fa897f015602a404d893f0b6a16cc67d873d0f921f143718c8d0eea102c3eb4ce1a1aa27b43fa859d137a026c49f8ff51eae33ec405874508122b9467050f38c723142878c7db08c143be3f38356a0c70e3c1919062a1db1f6c4f4509da0a211c2489c8751226196a7abc4071ead3fd608286590ba13b4e3ee89f0913315647694167845e0d6a094c7cf12fe026c09441278b3a26f486a89ed0cea25fc04d90ed024e1f3c3fa89f1109a27a41d387dd139204a60838aeb1f462c541bc81b911324272093d0ed0b3a26f486a89ed013624fc09389e5109e27c42da80cd01ae16cc4058807193214c415f887315ca22c40b3812919c325fc04d8ed1158606ee21c87831b2904a60828659200e10ec0dd41278b3a26f486a89ed013624fc2da85b317d2202c40380d7092214c44e282bf0e7a1cfc03289e111f21b2c362820b046a1b8c4e0812713e2338426780470ba613bc0948ff499c31b8c253848108f63382093c84d13d20e8c1888dcd04e2129c093847b0ba543b62fb8b0aa1d71d4c8584bc389222f0a866c521219943a63bb90e78fea208a80fc7f9203d4396203846ea1c7153c2ac87a0a1c31ddc6ca50df86aa082c59650dd8d362f9a86dc43121b31ff45a850d781b226f286ac6111615434e3838c34a1a310dc5db50cf899e2e42866c1f1122d432e37f8b2ea1930ae423750c78c2e2c2a862c17b07d1430e44f80dca183103485fcd17101542f60c68f6b9ed6160a85dc9070b05324605580a9192142e6223877f105542de1968241189142ce561840715c942c624886c4a15b053c0a680c102413c1e2488bc3100d33c63ad89ec86c325fc05580a5013624fc85990b106c2) (ReplayFast.packedGroup 6 0x27363ed812713ba02ac05489cd13da026c39e87dd13e2216c68387750eee1f144f249cd8022278449f89d1215e1c3c4bf882993ca049c4ee87dd13e201ac3228777082a20a44e650af8fb627a44ea812713ba24fc4e880ab014e02942ce87dd13e20d843228df50be2173c07e83ad098e14047bf81449d4700444f0809b0e7a33068588c30995318fc33d4c8f880a31ce1c28c72927f24fc4f68c8f13d23a8c0948cc1109627c405480ab0022278438687c30eea049c68389dc991f24fc4f687e1024e27747518129015602a464789f110b634143e24c8f927e27b47518129015602a464c89cd1952323a49fc93f0922431c853cc3113a9418621b8f0a9d4727943778ea280d7049c40b806b10bd40762668ac29d47049c4ee857f127e12447a54c0783b2301a660c01113c202ac0548cc099e325fc3634cefa00e4182675c63f0cf132ce065834a98ab0e6c20290be988326541f1493f927e2c2e00889e112fe1b1249fc01113c21b8c49f89e90e1a279467784cf024e277432290b4927f00444f0893f0d9625fe0088cf113c124fe49f87e109c21ca400889e1046a33ac09389dd0dc6133c49f89e50afe00444f087e109c21ca411a84ef0d7e082c65989f118aa022c04480871e121f844a08323069625fc20289ec92ff049c4ee8b0b0c2e1a04620812d137924fe26786e3002227843cb87110252270480e89c9072632cc365820b049225fc49f86df0dc21f443e986a311323a8c3c28fcd124140763718ed31967049c4ee801113c219146594f31874a2702709c7d3189104a6008812899e31cf404d8cf080d312442d7801113c2049c4ee897f00d224fc3378fa50c8a15fc76384a70eb623cc3658c4115c207c411c4683813627b40458089010e3c245f489bd0d06279461884911c26026c4f6801113c2270438383110f461d6c3ba80111b26278275dc9950e691a0e0938c31092216742d787e1002227843b286c50e1e17b43414e13986212440458089010e3c245f489bd0b5e1f8400889e10eb6310600889e1024e1b14365871704fa17b40604c338fea2ef204dcc332236026c4ea8cfb100e203c4f887cd0f9e31041f6801113c216d4064835b041608d44e087dd1392092437a826b08c60da2619d11b002227841c1880f07da0d5411a89c1074a0e3461989e899d7022c044808707363c22633c7f92039026e0458089010e384c04d801113c208d46338cbf81e232461db835898cf00444f0809b046a26f463386c90e2e2744648880698cf00444f0812713ba026c11a89bd18ce032425d89d1192220241f6835507060eac65189c899231f343fa8cbf13e1319e1ad83ed101d026e4e08c670135322e21b8fb498cf00444f086f50dee27a459f89d08137270446b89e911ce272404d8c89100d245e7e688868137239c4e483930492026a2e5c2bb056e09aa04dc4c70022278409389dd12fe02ac052809b127e172c26789d1097613fc2f089bd15d6041c323836d06de1f4c196832f215e1b72473c12713ba00444f087dd13e219146598d0713a21ddc25d8f3113c9235e09389dd0fb227c43ed87f50c8a33aa008d11d00210a4e102823a8023429c008406791ce103a008cc67024e00443cb8860802327a400883a505262702008c8d7137a019c63389e513da00443d687b50e6a36d46458089010e022c14989c119221fdc3fc89d9139a14841549103122e0394063811513923aec6444c9198ce32443a58749002236d486687ad0f6a1cd43528069101632641f689cd055208ec1ad50cd91ae26f44bf809b0112021c49f808b019203c407289d521ea16d481a8beb1cb643344ec429391ae26f403389ed13ca0044645871d076e274434d829310160fb47a489d519372cbc250820b0b7603241ae4293852627c44f68c670ff232a44e6406798ce27944f680110f5a0a4c4f887b50e6a36d44f48089010e01a4033808b1e12109c1cd840517be1f3c3fb87f9069227644e685210552440c48b8b8513920f94214836b0192326a648c089010e022c7098c6713d2322c80f89cd00221eb43da88d7137a02a40528089192227241c88b2d2262082c4e083b7050a097c4e2c2a90e690046008829313e202ac054873d0f0e1f0a008c29313e2315440789e90722322c20289c5002244c44e040119916235c4de80a9014a0edc147880704160042645c6e713d1319e4f48c670dc61be46454c6793d2429c4f68c67225544c61248d091d76201a896c0f106b53aee12490fd0aae25fc04d893f1d75319e633912d13820e944bf809b127e201c64889c9049243f4684912f8aae3aea896d12d072232444e4512d98ce201c46b89bd076e319c05480a7014a1f2c3e687cf0d6a082c142823f192227241b680fd028a032407885b513a944ae4f68c6722370224043808b1c273f4c7844021880a086c0104c9185263b4a613c42b184d322e64589e498cf0a4c4f8873f192227924a7c73f18bd235e34d829313e2049c4ee894f13ca319c4f688d71c26212c4f483a72256273488d8f0ea2570a4c4f888d70d36253c4f28ca91c270a4c4f88c911c26322a46bc20b129e048c14989f1024e27744bf809b03c21f743ec89c9071e041c0978c010192235c4e2835906b60f141f6826108e211dc89282df086a2354894c883224f135c6e948d798ce27b47e9894f13ca0a4c4f88c6713da))) (q (q (ReplayFast.packedGroup 6 0x378c52f8e3b0a72106c68981a30032060c39c873305f21e448ab915b03de1f7441d811d03a1456e0089155102e105420d8e3b0a721ccc3ba873905f2029c68a8a510f9a456c8b3caf306b145963ec8a5aa2b71f2c1d683bb076e456c51d51638022455440b841522a6378c52f8e3b0a7245828adca5b139228427a8c30f1ea1455e00880150026005c49451558022454c3ff9157083638ec40a8d150a7229c48ad91551509458641e8732a2ab1ccc3ff8df9133e25844eb83c90f9e1f343e587750f0e455437685b30db611ec3ee8a411676457e215915d87223312452c11101ba2274452515ba2a61f646fc515985ee0aaa8abc0110ffe454c6b8862714fe18ac53883c9102e1d548aa81a1030a2cf4540873d1bf2455c52091590fb22a128acc7ff133e25844eb87cf0f9a1f2c37c86b50b66082c24d84a306ba0e0c2da9159142e0edc4ff842b2042310c0f080cd06d20dac8718c01222606dc75a515987061ffc4cf89d70f9e05940578c14a2af1f2c1ad835704160eac1d78a17150a1c1c35a515594b21ffc54151538022186c30e8e3b1ae1454600884151ae2453e0d08356a29b004425d86c50d9236942a382d300f1452e12486f70dbd45262b1848d0a45451e00885190c2601e20aacae5181203440aa80be9b9308a46e4514581fa37d20d8ccb70b3e1ddc0d85143833207a28a0c2ff05ee1cd2347c6ff0d1d44fe0c88ae4a27b05cc1f4513b85421cd289cc3d10bfd27a638e89e8a26f1dec4e051358aee1e82899c249049e087a898c40722570c3c237511d8812203a88dc57b093e13aa881cbeb110e220c4608985204143b627e850121af013c2f850cd93a20da41b587d7015e07fc57050458c0217ec0d99044a18f1c743e450b585220b5a857c1cb018d429e39e85710f7d3ffe7ff827f802209fc02850a38ab63c42824c113011940ee2718a329f4f0b0c18e40bd817a05827cbc1d91ba93d7616883e295f30044290851902e605ec03c8af9011d3d6626786e9171d3ce638c85e509f93cc6513832b14493c6631d86789e1f0e1460a4edd94ae086c5084dab9b56283a769c385072e283a760c1cb08b139ce305819702f9393603986369c7f296439f8a569c57201c3fc8fd3144d383651289f5144e37ee1c7842b1e1d378637d8dcd894233626e1c01100263b026cec69b1b39337e34d8cde9b3b1b6c37586e5143935ae2ad85350b31331e211860b032e150c31b439981b20e645ee41ed83d607b40cc8c37809e052a59fc19f084d2c862ce87d69617004400a80170026258a4f8c2f1051927b61058b7493d3013c14649e585fa01ae008806a93ab0d144ea49e18dd636724e6c261139926f640c89bc879b0cdc1e646318022064c03c462d8c5a01d431849dd8b4a37ea4eac025207527463e99048939b206479c4165804e0592265c0270995272637a8b1a938300ec71f49bd866e3ce2159c7f9056526263a98d6a879b20641e6497f80723932289c5132145251e1e48de0927f0e5c71548e78ff23d72471c6fd1ce5235e3fc8f588ec31ffc78c46838dd626222ebc56d1b8511063858dcc86c31bac76e412981461d82093c7fb1f2d030601d8fa681571ff422040a98fb2175a053c205128d0296281855d0a0d026e07380c681170044590406b802a3832034ca7b1bea2a9a008c09b127e274400889e100d21b8c38987170e1e27a44e08de913ca0c444bf806b13920924135820b0d96124425d84f7018101ae0358ed28113007411c408784721b2a035c01113c224fc4e880690e2627a438787170116022440c879506c101a60458089010e026c784868300d20e6c876406980d227a43ed868280d330dc09389dd01160224043809b1e121f844e6868306be239c4f6893f014e029446b87cf0faa0c9419480a913ca01ac1a680c901b226f4055814507622704383831104e209ac23b846f0096254c0ec88770b66238c034844a8157049c4ee80fd1bea3b4a054c8e713da049c4ee80ab015204a43e487c3108e1dd461489f091af00444f088d713ca04a466048d781160224043809b1e1227341a3806b8f2e239c4f683ed0d061f74035873d11ad27360088b0b13c11a0e4e689d51d46026c59f89e9139a275400889e10d8a1cf434140c181160224043809b1e1227541e085bb0182435a59fc9c900222784585801113c2239c4f6808b0112021c04d8f09127e274459f89d506460e146638b1d1379331e00889e1127e274459f809b0bd603041de89c10022278466389e50622022c044808701363c241c286f11ff533c64ab880a986f27544e6c97f13992c2e1058cf0939b24fc4e880111732278246bc09b0d050d8600889e1127e274404d836109ee25fc6c9409b8136235c4f48f3101360e0c49f89d10022278405480a5046a1c5c14748298852209204dc829139200444f0893f13a22c2c4f6809b0e7a239c37187170e1e27044f28311049227341354b0b986e431c4ea8b0b1d4712446184c379052272400889e1127e274437187170e1e27044f28311049209ac4bf89cd84161b2c24884bb214d239e04d873d127e274400889e10d8a3a8c25d89d491af20a44e4812713ba1f6446b89f113da191421b8c37105520a64e6801113c224fc4e884bb11ce27b44bf801113c224fc4e886c50e1e20a2473c01113c224fc4e884bb0136239c39e86e30d89) (ReplayFast.packedGroup 6 0x2644510528fa51e182a948cc3114e94a3e0cb928d838e05f2945d09306b54a063fa9280a51348945505287854220f439a52859e3a2a9292fca97154a497c5515283926a4a0631c8826a4ff29bc5118a0b099e3342925ca5b154a492c50f527d8a6e122c25f527b8eee29624e6ca5d154e28844e68a36a4f303a40634ee79dce251293bd23315d627e25fcc32517f10dc60a38371029d49d65a18954a4e7025c22c527190b61f14390526f9dba289a936c4cf171d49ae78e8a9aa4d30edc1ab526789ea14f42cb52658026007a931c39b070a2922930c391147d497e2718a9ca4bb13d429e84c4a4b701d403b8424a4b31014518525785f649561518208a4a7114c22a8014a4a336cc3fe8a5ca49f209c4128777244549364f98b0713ed492e4e68a34a493288c5528a39073e288c5838a4ca48f0bfc3995243a48649161fb8a5ca4870fdc920ca5f14ae138c52c50398aca40e291fcc2314dd48f610487dd04b948ee0a5814d033203e291cca5914662a347598a04a46f167453b5235a3022862919c59d14a148c62d98a7ca45f1adc54d522d863a216c3e2437b84120dec3ef51bd877246f2915c3b906a93f2654c8a211f9228da914caa7244f1914548522594462a6c4a78a38a4472a843228a8ca443133c534521f986229f290ec645151d486e3228a8aa42b0d541ad83b701ed484e1918b06a41f106403c492f80ea005c0098197125e32648438928925f068c0d0892f0fba0dcc8ef8357219b403c784492f88b2005c009905d0342068c9078197033a061403a8033122223c401e8dc3210e10a490991df242a186430989811f5e167461890cd0f9e0dac1b48b15160e0434087824f04a224bc77989c1028a173c1db86431e1248666908eb4a19b30b42ce880b100e2f7c2038531110e2fac44f90cd000e11ec90bcc0301b9485649185230fee31dc8b05213832e01d48438429002e33ec6ca873d0eea1ccc291881900ea05cc2309086a4232b1c1b4520f87060e2c1ab8930a41b11841f24139827224b2905c0790a3235ca904c7350eae34bc89ed093227907160e581c507d5481e17d8460818b07140628120a40b08fc901c6e721f948060eb867b036e04ca8efc01523bd47fe39f86b4a3fb106c3b68816a25f092489790fca3f71f143df82ed05861c4418e4bcb8b2a2f2a8fcc711211947de19987d6a3eb1e845e184eaa3e708c41ae4eaf83be078475748ef91de112a7cbcf9708e9057e0ac815ea3e30e9472051ef884614028f6c8470ed547ae032891d0ea147a64558160a3cf236c89251e58a421cca8f1c40508e1478617887c4a3bf004c00b8934a3bb15b40e782ff00293b260ed8ec8a3b71f1c3df82cf063947664608886a3af14848b151d587e637528e9c3ed06b90c7e146828b05960c7a8e8c237211e1b2a8e7c78b06321f0a7b8d02f1ee1205640a835701da2dfa632c6450fea202c6328b72a39b146403c51cb876a0ecc0284d6f882e35ba8e4c3ab211d471e1d3839113ed1dae5ec876b238b205c8e1c6291c75470611486c8a37f0c4470f51bd844e0d523b5c76b1c7546ee3be8653104546e63e983d4854b0a9400a51b787d2071c0bf51b59176078a8d9c419082e01e25bec71716f946c642391af97b246b620b8d1495e32bc41b451ab86aa318e631835aa0ff215483f51a9855208228d3c4cf0c9e298a864c2bf2191325615d8c94a16f0e3485b51a582fe01e40e38417053a0f8a8acc3e122b1468e3c4878b002546862fb919f9b46202a8cec6e70dea286a841ca990e022882008c011210542160089084a10f0044843508f8022423a84ac011212941fe008907ea1230044848400d8022003271dc0111c752d7e0088b5e9d7b004475e4d71802235c2741c0111d052d4e0088b5296cb00445b24e178022385a6ebc0111bad371e0088dc69b8b00446e24d73802235ca00ac0110029004e0088012802f004400b4d15802234525cfc011173d344e0088d129a4b00446924d2f802234ba5ecc01117b12dfe0088b7e96530044594405180220142029c01100a501e6008807895df00445774ad180222b4257ac01115e9466e1f483e3038e2bda8ccc5a10b462b1a8cbc34706961adc0c88531110d4656373821d165a0afc1a351938d361b9c35951918eaa1cda8c7c0110c32185403c518d83363d228bfc3ad01e245fa0a9c88702a6224a11ec2d10479462e0088e3b102e4626169835a9de3004400b8ef0910b004433386691109461e6048ae5064e24fa846c011046a42328c2c4371541460e8a587d306d946061248a42a1270044849517f9e920d648bec2d1034610928bdc2d505a60d728bcc89d116d3dae33c8e8b1ed545de0088ad10e692c260088b08a2eb004420b8b089de7004400b8ef29aeb073c6ba51738022187c3118078a2e3221c4e8c7cf13a145be21b882aa2db1f348b5c64515d5456e8aa8aa70fee2a228aac7f50ff62a1a8a8ca9f0fea2a826bec01122a6456c3ad881515a21d8c0cb81a10c4e35f48a883e906b60aa4105823b11220edc8aa51698f962b528aacae30eaa1d6c39e8aa90f961ad45408cb5140510760088013002e10726bec01122b62b440d088150eaa1d6c39e915522a61f2c6f18a5714be1f641ad8aa91af9456e0088817083638ec20a853922b6458e39c873305f20aaa8adc01122c6455440b841522a6)) (q (ReplayFast.packedGroup 6 0x4ba62718a7686eb49fc1ba52e7883e3dd616391769ceb10dc51d4dab854a1cd21bacdab0922150c5e885c3231e3c4c2608f7509ea4b9c04992e925da181c3988e7506ea023406389ad0232044c1e24375845608241ac837504b94bb6975808d02ee182c0e680c6a5d70a7c39c52e990b64b92973c85b25ca1e2c8d18789002a24d44b1892924a22d82972cda10f894b860b6817725c201e2971cccb20b9493612492029f030fdc52e8a5514be36cc6144e7587ee4b8a6d5c5430f0e2f447ba87dd1c1a26d42a18f81098213d496c80c50f0e2f448c78e911eea170c24886e3108636d439a860705360b14163835b111e39d404680c701fa044c6d58dad249a296c2158a489ceb004c77991571de23c2449683f51ce936ae4478de51b564b8e52b8a1124de3bda6d5cc151b554b86748808c9eb72f8c5364f3195c23d6a447c88f1e6141961c89263144926c60a789b120ca052a96fc43114ad4b762a184c0a5b710c452e52c7843628da93fc61717a13c4e3068bd09c1b29745518a2114960e4c2158f1286f7383451740c586f613dc06252678c72182a062c0c506f6150c92492670d823d1c8c787d92581499e2a180c524920dec24886e31f02130c2608617231e13d4960845308aa4b646c480131616007c652892ca4931c3438c84c0818b0dec06284f789161ce48a08ac107c2182c0e784f686e3114c333801686430a8439c40c5864203142a183711eea0dec960918e9eeb1c4438e84c086e30dc41908f7509761ca27bac3710e4533fe5268a39064649221b8c3210c2e0dec2e192c709761834062918f0c323dd424886e310b6499c3ef8055089e07ac1b8927f05421ce428f8cfea4cf025c93391e0a58f150c26084f509f20314190918f0c2e170c30c860d1eea0dec42d91e10fbe113c0f5837105421ce428f91df19ff3ebc4afccff1fcd0316190918f0c2e170c30c860d1eea0dec2a1842908a611540f580c50d8212ec94592c70e22166c26d8d8925b2004c7d78dc31e122c2c49b803d12bd4b1e19080c509761ca4190837b2586463a1e0ca3714960e264328a08818b0c84306837b0c3211540f5845108a6463c30b85c31eea150c2148f81098213e427a92c705a20b141e080c50e4609f40a792d91fce3ebc7848b0b20ba0e240f091e2818b0b14168823101890f0638e83c1018b0d5c1f483c5018a25ca963d28b258d4b6633387911afd0f0638e83c1029e36b41508d890f0e1cdc28f80131e123bcc82e8099160d4b1e22a845308520a846c487350f22004c7d78dc31e122c2c49b895f880a051c4af52c3854221063c3873486430dec2a18bd117a61b0438b870f10820c8430980792583450415087350e724a5628f87948643150c94a8320a53730c44c04321a2824b5c19087de9abb0f84305437d8396370a190c44f06420df46ae86371b1605cc0d0860b07d2031c28f82a9126e4a664978b0aa52b150c9598637250f217c00651439612105c70b484197a22f4c387871709f21b047ba837b0a8612444208613250e01e2420c453064221046ae845125860f048a14d5d961245d46ae514388aa114422984290c6e05cc0ce860b215a147c92980131302167494a437ba2824a648a1837b0fb6116a8a1c01d251e175c0e7801686f70dec306929a86f73dd494c837b22821b042a1849117a613d438b870f25ae4b04309861100f21f7c8a18c31256d450e8a192c6a5af180c399856d0f293dd62de8f74a5374a641bd86c12582170c30b918f08b6450496392d50e224a6c22f52d587ee4b4e52e92d194be4b3e8078a26a58f0dcc1ac52c18d82150c2488bd30e2e1c3c95592b310be4b0294cd2991083180c4208732a5334a3c94c860d17a63dd427a9141258d4b3652d8c9714694b2e64c929ca58f1f7422c81c110661a6294fc42908b23b0494f81c1028e0a0c0a4495f92be3f9a94cd28f25324b1a964c2c706b54b1e1bd86c10a862f4c38b870f258610a42488c3114a2285453b8e3514554b161c98b06a58720cc95992c1a2a618da947c01b0a424a3a95fc3f714bd4af653e8a3917c2282a95dc61300f14ae62ce8a7aa56f294453e89bd14554ad61ad8355075a03da959c1a103460d6a958c10713f14abe7a58a64a55b202c78952ab87ee4a7652892330b65450e42c86990382450c22f82fb05ee0bc416b842101ca082404752958b6629dc539928d942a46fc4fe5247875a0d6227bc56d002d0dee1bd8603248e073c27b845f108226d227bcbd1003a175c00b437b8a863e0494684f709f213d494e85c30c2e463c25692ab06f64a52953c6b715314a5694a929b812a024c94d87951d214a5694a82ff08bd362614f8d8900294a568a092a686f7463c30b860d0e321c7422d929503824a6c1b8829f06f608ac1fb8a5513f233fc52f529b83964a6a955d28d253a12b494cc5c325314aa69538791254b005495252a79afe3a44952cb0b0026455c49692a3803e4a863fc8c82a5331f748c7883d25314a7e94f8a5d15222a8c51b8a0907de257a94fcc9914aa27e452d8a27080a257a94cce9122c2450430384591d824a62652c69b19494a762118bd100364a3a94dc1c72533031c046524da52e1a6c35b924d24de2c546d54f1394ba292c7898a20a52f326452b528d8a8613144d284c10c32182c00d928ca52b117c42d91e185fe4782949ca5d1496) (q (ReplayFast.packedGroup 6 0x1dd415082c526e63e029deca4f1426264451e53b7a63a2a429dac1d915854ece9d9801d0c06150c2488ac115be40e427c8775275a005c33493b5276e458c03982c70c6e4dbc9ddcdb5102d4ede334863905422c2490f90e726c54ed69d9860309f240e400b86690c2e2b7c8c782c5054212b425a85c315821dd431c8727276e4ed443e8db31b764ee664c8a5ea76f13449dacf0d154d4ece2a180c50c0a421c1ba53b194ba292c53d93af86562c829d6c65d0cc2005a9d5c42b14ad4ea6515821b14294e9e2028b04a74b041c88b53a3886e29229d0cb9514894e7e12c830095630e44558539d89f2005a9cdd39b0dbd4e5e9c3920b272e477a9cdc7d117c54e660cf80c6808300fc020838307160e044bb4c7ba3be417463d8b0aa72f1dd48735395870e041c1b65393853a08229c8ca6f149a4e3e6428a0aa58f4b1c510538da30a291a69dd0931a764a2a9c5c937011e02440469306a71344045735255a4aa00529c3c78724154e1684b809126dd4e0e32e936f8e6613e43ca43759f3249fc1ba936f0a8649226dbc0971b6d4dbe7cc936f25b94dee0478091011a04e29b7c3750e3e4db49bd8f9924860dd49b785c326fa463a9c0ca99153e2884525937f8eee332a9bec7eb26e60b441ab537b9f323c4a9bcc7db1b754dbe5e88f999f32185c9b75377948e38d45074f9986ea1b049b6936f0b864dcc386860d0e2a1f6c7cc92bf24a226f49baca59175e28ea9b9c7eb06b14dc65068b1b14493ab652f8ead14454dbe1ba871317a54db63ec8374a557286c943c9911489336650c8991148510861ad8355077603da1bac3750842185c5e987170e1e3364308861709224aac308928699b30dd4210861717a61c5c360849119b2296c96aca1f253b26448bfc7dd149133665848617253a33646f487dd111e30c450a8a3f262e2c1a66cc41b0fba0d6c06485bb090b28544c88a3e884310841ba86c119b21c3c3888bd30b86183496a835b06b20fb41c1936714ba2a9c5488e0d22fe121450453679b66202a956caa71cde2a4266cc42106ea1b0466c8bd30b86463c95684d12663297455390db153d4ab69aa925106b60b1c39a8c4b0eea4aa266cc49109764b2a268cdb310160fd4968442186ea4d9c99884bb0922108452d8aa309a21c4450f87dd14921fe41fa838d08564ab2268ca6b099e2a3c3718cd9153910861ba9367266212ec8c785c30d82124437184210e22134441dc7dd1c19134641d835b19aa1f2c3fc8a4f1422289c2678c5509a213b266ac80b07ea2f7c5134421818a0dd49b393310976170c36084910dc61084394483b87da0b1c66a936c884321848c7842126664dbc41d89b4a6df210c3ba835b26da305e1fa8405144d10861f682c708421ce43ee860310861dd464891c726da29745258a090656305a9b6c80b0f961fe45dc8a4ea663150c36084910c6e4a749b18c9725664cc29b5caa326d3326452d53678c1a4d9624892cba5964d8e6188a7aa6c3326452c535f8f961fe450889c914754d764178734a6b7436c54e53598862293a9abc0c906b54d5652f8c99154d4d4e52c89bd146538267048a5ea6a34874552534f8b3a29f29a6d1fb0e694d2e6268a5d1a0e29529a3c9bd268d4d266268e7510494d1e5678a24a68b191452a53439e3a2a9a9a0c39b14714cfe8ab8f1d23bd4cf61d58354a6771ddc00f53399e3a296a99bc05307860a121ecc7a505721e82171c3d905c60f5a99ac7cb17714cce54f8a9119b629b2998cc3114554cbe97a807896832d044a6532b947a290c2bf932aa65b2f8c51e532b9e9628f2994cbe314c14c9e0398171011e0aaa992ce0713b54c8e52d9321943e4c7e4c88a48a63b326452a531b993229428ecd1d9043d4c662158a46a62f10ac51f53158622286a989c32b14910dd693f8374a62329f45268fe1141549de93b8a3aa61f0f144d643759e260dd2985ca7525d34ba453d52f987021f7a27cc73305f21ce2279ca57159e29121bac37509f213cc97c809325ad4be61ba84f909e636e46c38670a5e71ddc52380ab14b104e600981389e1b494441141399616005409c91de89eb0a6c985808e89e70dd497987210dc613e427984f525b22f4433484911e1a463c301930d25f22c2a986c7931bb54c2e12a8208a6132914518838b06914c1e00993069e1b170c786918ea60f2c2c00a892d260b007c981c73f23254c0653d8a3716c6282227cc37525e613e466384910dc6170c8c78f0d25f2297454f8a91154e4bfe3fe8c298eee30a2786c23110fa3c3297ec22504114aa652e8c4d154d4a9e0f589729693024c3ca44f986ea4bcc3908cc7096e13d427984f909221b8c2e1918f254e1f7497a92a9034a2d243ba8f0d25f22a644ba89eb149628dc34d86b72406082c10a823f04a21b6c4e080ad011a0a7c1044f0d84620d6c1ac83ed07060edc97d8a5d1522292c504842b1e194bee407880b0ff238fa5a4c1a5254e0ab439a8e9125c20b1c16282c304be0234063835b050a02b407e8113111e0e0c5a4802725f2297454c89b313d62a7c5488a4b146e28248c98fa3042a0fe43a089c117d6374c44152f9a5ee367c6528a56a5ef296464b8a32a5eb1e4c14d8734a54f2a5c5518ca515392d265a492a70d362a625a4cb4914ae367c54a52f386ea1c8a978c23106a94bbe52284e3148d4bb61ab827d06b5) (ReplayFast.packedGroup 6 0x264c4aa8ed12086430639e8d96a087410c365820b132a430439a87390a3e1e5416c8ac315ca1d145654ed9937a3b2c9a34ced976e0ddc3948ced1db249442188e71904a39c41928ecaa7eb065c30553c998ce2ba459a4ed984c249443718a4f14b21ddc4e5899306be209441181b9099e2ee432b86e10d460b9c8524ced86ee2edc76c8cec9e3f21ec78f4ed9911e49442188e71904a3b2c76c8e7099db2edc6768a3a9993133c6648d6c99db2edc1bb8a590eee49445a34377976e1af4387875306ee29bc67686cb046e08bc8b185190a4201e449a918f02e203a49fa8a7c99db2a9c52f87110ea61af451c832507f61b2c5528a2314720e7c69943778d7a33b43a986cb046e2edc11791630a3201e48c785210e1e1b8c3ef93f7046e1d4c11791630a3201e4290843127921dd439a80a7264e023c07481a3018e0ddc1ab53f7949e24a4528817101d24fd626793f7018d4fa619592c499db2edc928875319da4fa455153a390ea24349d153e9946a296c19283fb08623b52676cbb70ea61c3c38886bd0dc633b26c9c1b727d133b69288ced1b264fd29fbc0fd20a54fd621893c899db25544e58a5d149e28445138d93073e3b442678bb91ada208c37087d30d4206dc4bf80af19d94fce44993f18d463f3268cc2471a31364e3ba8d92a7d306b409953a389da13bc296858499ff28441c98a3a8d7b1af40624bb799fe1cf435f93a31d7a1d7c959817303464aec1f2842927d233ec54f9229176d4fbe39783e8a7db4fac8a887f521a2292a9f5c82710461ddc9c653e9954e4f9e7e98a38a7c70b241f153a38ea633fa778d3a315491b0622a845108a6004c214845308aa41747788ef30d823c229f0c59d19094f7e2678a6c99ff031467f86cb27a6450c75d8f8196124b047c04ebb8e221eb475d53db889e113400a53d3846e2c2267fc0c519fe4f8c9ef93db277e24d49f093d2a7bf4f849ef53e5a1260f929f1d09705524e5c28c851f0e6a08b403c879502e6450465353dfa77e4f4c49b53db99fe03149ed86cb046a08dc1178f7327c24efc9e993df270a0244046808f2576463c28c892f0c6d4f6e67f93db27c340e4301936ea7b733fc06286e327b61f2c8a887f50eee1b7411f93dfa77e4f4c9c289630a32147c15493df04114f6e67f80c50d964efc9e993db12c64e1454f82a9045a14643bb8079104a10a460553db818a33fc36593bf27a64e149ed85190a3e0aa49efc22d0e6a01e43ca914118154f4e0bd92f90c164b048a085190a3e01e49e98012a7b703149df8bdf12614efe290848f0e6615ac9b75397a12e0aa4104851f0e6a0bf43ca52f982f63f1c1f2860b231e4aec0d192838a7218da564cac9012133fe06286e30e221c3c9418a6f19fe18e42678f6517c61dd44da934e99ff4f2c9e891df02f233fc3658237045e182c28c852100f2421c9e9893499ff4f2c9e891df02f233fc65392f899ff10a42278cfea5f31b2c262c995098a08e2941d3bf27a21c4406293db0d9608dc117825b2506073c0e68d75069e4be2941c63927a24f2c585801700261fd49418429272e4f760b9841307c94f6e9e893cb1b221cd439c87750c124f6c0e783eaa7b718e49ebd0e716154efe9e893cb0e2203149df93d502f24f5c3658237045e182c8a3918f0a3214848438637126e4f4e0e593d2a7af4f2c9e893d50d9605e44ca87390a3226549eb807927b3068c1f453d785a20fa29eac0131de14efe06293bf0d9608dc11793d502f2182c3ef8519089e421a9ead3d127962c2c00b92bb125e3ebc3229396a7a7068406353cd8b3a315a9dfd3d127961c3c38880c50dc61b2c4ca87350e721dd49e48429277d4f264128d9526e71f2c9b953bf8a3226549e6817927924efc6058636a7a31e2c80a52bb8c1e4aea9e7c32318914f364ca80151ebb3d7411c53cb8a3e1e2439953c982f213148a34cef904e208c175918f101619ec1568ceea78f1e0c44153c58c2a4a2a9e1cfc7231d4efe1f393bb85a2463a726c0771c994ad695992b4a6cb28845518a4b0d8228da909c2d1084d1b061c99212898b0b441f34375802e05e430541bd94de2a4c0de8aa0818b0dd4360854309864d9458493bf06ea1b042118543098613149b2860b0c3a006c062817d012a4dbc1ba86c10846150c261936516122b7c16393baa783101451a4f998c862c0a360c6c126ca2c240628f99277f2b0456f82c7161d1b060628f9900364d9430e848b098a182c0be809526de0dd49b280c51f321b04584898915be0b1c40b53b3886238229cec80b26c54d96062837526c94c368498420818b150c062930d00f24e0e0b99086a61b03147c0529b802a4a6a924ca15049228fa1bac3750fb24c326dcc23106b10dd62a180c5249236e439084ad06e936e6986936d1b714dce5dc8a6ca6db1e1c560437586ea4db48c752fd84aa4bf27c0cf8106414db61908607210d4c3630b860d231e36e42458ac106421dd4954934b277136e60628db8a493031425a8db986ea36e48c787391f03181c7e34db98542463a262c4c50cd2199c30185431b723e049ce84c29f03150c9d984c51b7219a433386030d824e747a34db9898a463c3348667018a18143018fc726da4c3400b44c5898a180c7c08db90e653e062628603270513169d987d927661c342a18719098a183430b918f0b861c6c9248ac115be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44fe4418877074a2c2433d8c43055a11a40258ec5041e09c268ec2b906ee1c9c2708797227e25a44ef89a715321fd4a168a8b1a3a33ec4058823173a19e415f87830a5e5032a16c60f0fea36f452b88270852312ca1f513f857244fc51089bf130e25243fa88230f021e0c9138fa9104d50864738e1c991344bc644540b920a160a89fd4210d360ae41bb872709c21e5c3718b4d283e50bc992913f14f629cc3fa9227273a2e74413843b1586220c482940aa27f50bc34d941f169a0e942708797227e1f343fa8fb11aae3a2c6f98e8d0876207436d86790a9a2b4a746cf1d1056500c3c08e8ca27f216c3cb8823227e1dd403b87570a321644916d22d0f8a0bb439b5421874a508289fc69b283e2d34413943d06c244faa10c37705725084a16543f87ca0f8c0b99422a85b1b8c78e942f0d36507c5a6860f285a29ec52887f5273a0d844118b9d104e1dd4214843b15862b940c28d2f00f23a447e382a102f62b7c4c0542d8dc61a6ca0f8b4d0c1e1e5ca168361227e500aa16c6e31e3a50bc34d941f169a183c3cb943d0fea355c51b942d10561e04a128c3d205a019c572847103522b0aa1ed42f0d36507c5a68b9d104e3ea489fd42d1aae28da7d4d39d28090ae61bb8727227e3ea430882b90c8a2862a1dc64b0c922b0c44e943b27f60184002943701ba3a72a1dc8250f062b0c4418ae511aa0c4c81842b9874a184415c864514e550e6214843128622942a1bc1e1221a1a04a1ac52d232550a6325942f0d36507c3248ac311fa23d45a6874f15ca464c59681df094a11ec36d86df1042098c23a42b98c2250ac371861109c250a4341869b283e2d3486482b9286550a630886451f624444a144fb18ffa3ec2a14c64528662de4a145433885210c452a94319ade2c22a14c6e3285e1a6ca0f8b4d28513ea689f8fa9144228543719101273a1fd44df89871292489ca005419a2024e743fa90f5244e50644458ae516f2236c5618313035a11d2913c74b080e35427d4cfa9244e44faa13c5830d01489e91394272857028c04f868113b5509e1b0939d0fea1b8ca17869b283e2d34a0b940114e5505e3fa86490c964ffa7d4c3770e4e44fc37194170c1e509c7d4942f285a0e94a15542f848e1e0c87e542d88524b6c84983e31a6a0f94150823b0c620d6aa15c69b283e2d34a01865714f65094a14c659205a2b9aa12ca7b09464d8a7d4c6e3284a3ea2a13c3a52843028404f942108e950969ce86e322020d843fa869b283e2d34a00d41916f25002a11c2a100f15086050809f085210c423b89cb07da50761f182a125753ea69ce910106c22d3434d84e11f521fd45bc89d3283e50027d4c9d30fea1a6c41086db018223d426a8fa8a73b1d2467d4fa993a60d845a68fa9094a10249ce54178dc61a6ca0f8b4d0f2e506ca0b8a371aae29eaa0bc6e30d36507ca0e9416a83f00ec01c86dea83b1fd41b0941916f21a6c8cb9101169a5002a0cc69b232e44045a6882121fa1b6c01c85552831506e4e1839f1eed50663fa9400a82f403c515513f86ee1c9c50d913f2823184490d540f8eaa2c24150841715be43144968d3527964f441f481c7002944fe54c87f514ea269c4ef8969281e1f44a0a9411151619243258cfb101616cc2da8ac3057e14c489f54118fea505435186a10fa219647689410a82b1e0ca09c4391049504633a87f514ea269c4ef896909c2224c444929111ee21ac45d805f00c6129c2db80cd03c60e9487c540f874a1fd4371896913be269c53a940f104a1e0c5bc929121cb0c2c87252918fea269c4ef896928024a442988806a81f1fd441081b91e9e1b7436d824701823adc4e087d7016630b2a06c06515ca24345618583200e19fa62dc6e30922316c062540b95ca160ca04c1df0cf93a3657280671d1a2b0aa03c2c50525501687a907ca807432434142b9874a192c324882108723d3c9fd88930d06086415c82bf10f609c44cc804aa80319649ffcac327fb43d457253fb8c963b128cbc4a30e921aca7c3c1df0d01355e10d839f0d6e126c806853104ca355c3c09197087643247c3874f0f9e246c742888aa32f0e7c44189150e9e017c8ca832902613e1e864874f122a246c441888b200e100c2384d5784360e7c35b849b04ca40347a78d570f9e24fc8cb8f870695355e7a786db0dba208c4128555037203044bf8eb71aad4fe641186db1b2a030423d88f50949474603b91d0a393472492d933ca68f0e941d389f2a56f1ddc6268a5aa39b08cc58443778d7a0ddc3ad86cb256e47349a353f7989a29429adcc4d144d4d1e70b861110bd4ade1bb86bd0eca4adc9e986caa56f0ddc35e87650d963aec70b91cd85a22c225dbca5f192e28e21bbc377176e4d52821c73d0e8e1d143658ae5045208cc0c291cd22c5111629093bf0c16065c75e4377888a0ddc5db935b14b52aee2f08aba9ec308d474186ca888b410c2228bb706ee3d8208ac115007d3d869288f61153e1ddc96d88249ec31af46268ced1e3a20847b0924ea0872edc52e844524a20ddc52c87770d7a341c52a8c771ec31b2c11b92ba9e1b1afc3ae908e9ce31a8436d4ced8e7a407a222cbb706ee33b438b89cd1e1a0fdc30692b7137a262c4a689c3139a4d4c9288e710b3a110c2228b7111ae220c7b04f0da4a21c5c9a986bd0eee3c3441281b926a62844513839f1396) (ReplayFast.packedGroup 6 0x1ec667d874928ba192432587b1192e0ffc4e1894d13164e223d8c9550f61517652a8c97145d1ec6513899313961ec2a2cc231189631b418d8073018a1b8ca2c8521091e35cc263945b8eea2e3aa2ccc4b21fe512e112829f05ad24664ba89b314da29ec51b869b0942432c2d982150b4616844358e5b1ab2246443b85bb0e9e0364a2544f1809213c2a2bc521133951460728c90a8031b8c15c871d00825004a27ca6d224629eaa00c2ad24a24c6ca23869b283e44045a68cfb0e9212847ca9400a88f326452750ff993224a2020c37705721c74020873d0eb2463c87f91a39532437653690dd14f501061bb804115321fd415c91a327b32f7c51852058a32425a8d1d20f2435456628c81a100f1010615c871d0dc60104306918f0542481431c918f12920c6c1508077055a49c48ac817b25f2431430582d10a3e216c2cb87c523c2468c857844f01ce097c99b5159928624c401988f11222258c324864b0fea4e743d8cd652711010637182b90e3a511c72687b10d36507c5a6863924e24f6415482a7289e18dc28c860b02f645644988981128624cc48889630082192432590cb2202003c10a8ec4a89f06840b9860b0a3e42bc498900f12c542be97c90af00254f669ec94510c6d4f660b993d88f6318e43d892718a424f2c9e883748f630ae4a238e4d24e21ec413c8281289e515603a920aa89f01e484981a106b9453e8a78078a4e3511c7269453054e0aa4a23885b0dc60ae438e869b283e2d3431c8e4d24e2146429f860b0f8a1e24a27527180f249c40b9860aa4e30ddc28f87310b2e49c2a29d13d28a3146439c544f82f605e47d78b0b1222491289ed13d00f1511e15c871d0dc6483c95d869b0636511a902c2251d2208243ba9204a89b4f4400a544785422b7ca2382ad04c225d44d989eb14da29ec51b90cb094250cc1cd82150b660fb43ea8e5b1ab23a1481b887717d6512e024852f09e1511e3fa944728932f7c5155447989650ce16b90c5041608948658932a41f183c9078279050242524a4c41106362522907d09325762526150823105ad0ae64a4875505713c2e80f8a5a85730ae44a490ff1545252615c894928924ce415c89490c3650cc51a94471e16483c0e7844d27964f52a23c2b91292186ca198a351e16511c9074f0b943e29247788f0aa86738ec40b8b090f5a0a847488adf286551263089350a3cb37148f28936a88f113c22693d50a3e1e246ae87369293252415c944495b70ca456d5445946a403c551540388725012916c78109ae1b6a4a4c2b906ee1c9ca01933915461fd44a49445259e01dc28c8591245a1dd4411522d90b648b2a22c7f5288710a44135441889e11349ea49498c1e2522a19d0c5126d500ea01860f26a1506e84b817b126d500e551940326a120a655187f5259e20a44f389af12e21e0c5618ae5030a18daa01c94914b60fd49b34949a1264aec1508adf218a0fa449b8607212d0ae615c8e8d0572185c4a44999a01e28c24a4c37712922664710ca311aaf403c54c499986ee252415c860d018a1c9c55d8a1b14060ea45458a990fea18547108a57259e10a46ab49498572185c15c8e8d05721834062894906ee1c9c30a87970dc626629fec04b04e126664cc8a211432310c4f98abb201e28326ded39d0876489c6b28ae69333500c34d85af1b7a0fdc6f488230f021e0c5a6941b283e209c214869b08762b0c44e88fd27fa2a4452e8a37258e403477b94430a620ca4a1f874f07da017c185802f1332037a9fed39d06c24ff26ded4031576209c21492cf1b7a295462189f8a8071f3c3fa8fb112ea27ac5109403146e4b1ca21540395764fe66218a089a97463c40582a11a954b3e849943e92930ae430a82b912923a363ac918e92930ae430689490fea48a24a4c2b90c1a1b8c7468a21129228624c3c2ad00f125264df8987129249169ce92272202505a746c0c506ee1c9c15c860d0f2e1b8c746924510424d2a922c3a5280650a49fc83f7259e49129fcc5af09c22aec9fc5429813e028423a53f9874a50bc34d941f169a4fe45488a09286e50a29fcd39d1932505c52a4e8d874a0ddc3718e8d013e0284a0d93a988ea44fe8498429287d3a36371942f0d36507c5a683770e4e0ae430685af09c2355c2148821287e424c9148361273a4fe4a0b8ef7043628ba6abc2b9104a1dd468ed13b231d0ae615c83770e4e13843cb86e31a3a186c6ab896913be29d43088a8b27521f2c3e685b30cf214b489f8e8ca753209c214920f25bd355e30d84e10f2e1b8c3088d57142a28649d487cd0f9e1ff46f98a11288250cc5064ef380263bcaa19c9bf130e252440187971d160e6c8ca888b12361d3c8c98b2d285b2c0426553a9943226fc4c3869b10462e743c194329aaf184430d880309c21e5c371942d0f9e1ff46ab89d312ba2944a208a2b2752510e34d900d074a0d1c49f8ef7080614c472a54419c7635f458487ad054251048c84d579f621e5c9928d56a27f1e0485ec54d0db53a3658485b50cf619e415690bc9aaf50bc34d941f0f9a37cc5a68803074a355c7458e8d103a10ec36d913f287b153433c542d8c3650b4a1e54418c0e0fa2a1ecdbd14a2209c214920ea85b1a6c4118783169a507c992942ca86719ec33c9007110624142c184a30a5e1acaa16c827173a138421d913f2865483ea1f8d6f241d)) (q (ReplayFast.packedGroup 6 0x48bc2dd8a0b041603249234ad39ab23a2c0ef83f30d0211c42a7842d085e2b4a6acc88b12361d3c6ac86b50936082c0b280ad2569483e5d480410eaa2c2490787ad102d2ea6020837715362a9c94183ed26ce0fb45528ba9231e0b44166841114724d045528aa7231e1d6493880770c1a202c42d87cf06920d1c064821b14461c74a07860b0a3e165c3e287750f16480c8ef90af047e4e4c046540f8c0e05ec975893497532a9453e8aa707da068c4058d2f24e24ce48498539212e2ea449a53398f9e28e49a08b13068e29bc10d871d14454a0e020837715361a6c5538a9b154a1b8c64c8a5f154e26dc4bc89ef0f2e4a0c39e87591a5e463c0d08a7d20821ad45918a38a5074ce4938928323ae503c49a851f17514a0e0bc9283231e50e615083e8a50705e41f283e903960aa449a80c70c160684941540fa3ae477c49a82a721894ce630992bb1a5e483c15087890f16477c0bc83e8a41f0a849388e91218a24d283ec2c715dd3ebe14c83e29cbf167451f4e1d802e3eba6a5cd2f0f16376a677ce5f0fad0ae62bc887909e101060208d4b19de0ae490e933885730ae46778d4b00824ce49078b0899df352c02082b906ee33bc83e8e1d243b1d545848603064141f638e87551612185c3018321243a208c3ba899c99df352c02082b906ee33bca078e1c99df1b8c38e86170c2241f43e687fd19de293c5888a5099df1c7430b8ceea0fb209c6779439104e208c3c18b9d0d36507c5a68f1d149e2f9c86582bd20f933be34d8ceea43b1ff45278b1314a141f69928a551c8e3a2c83e4d4b8082352c308921ca823078406e50238fae408c35b520f86361d549388417241d352e1bb80410572352ca08543ba5be2092a19c3ef073611ba6a5c6170dc61c743088dbd1a96206c936542194aa0c945174dbd8c8a29926a5c6110e3a1b8c6a58645224629ca6a5c6390d3633bc5328a61149e186c5848d4b26b220926a5c2ad0c9619244e7869b283e2d3440187970f0621d4561891d1a9628a419287d70b8e3adc5c581f322261adc298874e9a971e0c41082ad139e09843cb83371c7608c499e8a3d072250ea677c75524e22c2420b831b0542512ca1990c5130126663a586b505763542414c42907010106020837710522a643fa882725be0ddc4148a9928922662414cd4b1b7a20a402086e32842494434d8b4d283e209c96d932519de4edaa06cf1d144d352e414804105721c743718d4b0d36316ca27940d1046209c3ba84291b8a258c0bd93c2a89f1864a2f4d4b905201043fa88270852352aa24c829278e0ae2a10c60d105150363e68f5aa80b028c04e84cf09dd36f602082b90e3a29b46de871d0fea4d644134dbd85721c7453687f5105201043cb93c7145218349ce8fad1aca25644e78a6514da1fd44cb8b9d10461e0ca06482980820ddc15c8829152e29e455186e30e3a29ac3fa869b173a128459791970d660af43fa89e7135e25c441188270f065012414c04106ee0ae4414871d1b7a4e265338c3f14e936f638e82610f2e1b8c34d8dbd14da29ec51b90cb043a24626dec7f50d361c743719101173a209c6de941f28922d343fa869b0942432c5f38f95057a3ea286ec3430b6d36f651489cf132e25643fa8dbc9053010486e925110524b6c4134829a1ba01041bb88291c3b3c7452b4829a1ba494402086e30d364e245ce8e1d273a2d34880941f104e4c944148a5107fe5082414c8270d3620a45f34e1da7124374928804105721c74371860f28aa01e40c28b9d1046209c3c18e1d1e3a294270ec69b0942432c013939d17ce3e54a0f874b1c3a513aa2ac2ad24a22e7441188270f063c74a27c9551326272c7d45389a1ba010415c871d227f3c7452750dd86ee0ae438e9389153229b453d8b1306ee0ae438e938914da29ec54c90dd0d36432c15e89eb136601043cb8b9d104644fc3c18a911c8e1d3c48a8883288b401c33d53898572252402087f51046209c3ba842928aa4b3a89fc8270c1e44fa414c74b1f51010602094451052463c02082b910524f1c52d8aa306ee2a5c156860d151e4e744f389af12e24e229e3c949231d20a6020936b00822a8c41493c6a8371d6495d5401a1fa0b9c41253c7a01e28d2608c5bb0b66036c6084829808229e415c871d14d60ddc54b88290e7a33a2414c2b90e3a01045358377152e29e4551869b0dc6465c674874b105125263ac8948a7131fd4324864b11ce50845f593c71049483e15090c5289624da414c63924e2483c54786490c9620a428c941b0c151ec620892f087ff1d2c1fe8d5080830ddc1ff873d008233ec54c404187fe1d6439e804124a20ae438e918f100e513a1ffc3ff00820ddca2c43ffa8020ae438e918f289e0104a0092510dc60ffc95d880b19f60afc3d851d7a796518400a43ff85720104928940123ae18e41ff880b07da4e2428c807904fb068413e92b2a713182c06192ec84fb09f41ab51d7803a475a1ffc04124a2202c37182b90e3a500495d8cfb28c60ffc3a482bf07da5194324864b2712089c959822724294e26019891111e24e22a32ca6512ca29cc4ed89a3128612845f581f11cb616caa31ca5512aa264c4e59244a8c31e2c6d5540180820ddca009459a52e2a62a00d4010c1a5164914545f8a42123c6178d728f631ec440554598082500430682ad24a20ae4371945926ce) (ReplayFast.packedGroup 6 0x984371869b0c22507c30b885f05ea42745d48777170e2e447be8f210b8e5032790cbe914e63c8452846099ad616642b087328b8f15545178a270c961ff456785c70c114d9e51383a113f1431615090c485eb186c8d98816840f0bd4103825ea56f05ec0484e018ffa3802948c20d00824a4454e936722eb45d495b54198c3a2b42a07c81704194fee15383e8a78b0b441668284a55319148b7509d946642741f78a58a5234a0c106837700821c8439186e30c2e2c2430882ad25524d9c1f68417059a42749fd83830762223c5a093c525214fee0278285213a4f1e11f8b86a78b1ddc84ec9e312da26ac5198a7714b21a6c1cd87fd08620c9467787d7042a3adc84e9432a6cf0104106861110be18746b852919efa31344c98a5514a228ec87e84371a7245bc1289290862b1d8c49d831522ee1ce42b38794a6731ff421883ef064a3b52954c041041a184442f8b090c3a0b446b8529197364fea941c20d00824804922c611041948be2f383b701da079c6bd520190be454a89bc59909fd44562e984d5158e0db256dc99d231d0ae639f8c8323fe1f342da8345101d083615c804115420ddc54d8aa70e7e4f9c15c8adb15260104550837715362a9c39f869b24be1c8427087230dc644dc50581e1074e47fc105901f14be445453e8c830f9a2cec10680c9278908364db89ef04c204d4650820d009a293443b933d11060fb41848476a22b078439f83a7222a1a6c8ff820b136e25e44f782610b3a44848cb85b51676413462180c907da191c1ae9103075629328e9c04d240144de15c837715361a6c553804115421c8439186e3076e47fc1058c5b157629f49a785b5209a03248e950a595e60d7256dc04105722a841bb8a9b154e1cfc56d93e69b272bac5264adb85722a9c1bb8a9b00822a845ba820b0d3619d439f89b712f227bc92f872109c21c8c13086e3203e183452f8a7d269e465c59d8adb14160e9c8908d93187a173c0828101214a304c1099136a14b2fac5728883120e1dec2c087a09b2719d427085f71b260ab495d4d9397d62b9448788790cb601346c94adb876e183c84a499981e22aec917918e86870d0c35b482989c62a32304c8250fae0b9c0fe90a4857301041bb925f0e421c8c37182b90c122664371869b10522a7c4ba89b313d62a443bb9245146e0e6c73d8adb0f9e4654914882b087610e491688831d162faa922c829243a463c3d883ab24524fb2414c4e3151a20a491fd00f146520a627189ab12da278c34d86e3248a310c62d8abb1409182615c804106ee1c8c4148e2106ee0104391925f057220a437192e90c1248c43048a9f15221ddc73d8a37073627ac4d989750d361f3c742919517d648a4415922d111a10e44415231953e3ea63bb8adba452208a414c6e3105226664b489df134e2a5454c8a8b0eee1fd467d8c131b2a208c3a28439282d20a63718609153e2a443bb8b87047e01a491480fd27da20ac1d588288c13138c3fa89e312da26ac5469245173a182215cc60d057118265a6869b1046209c3bb878313c62a7c4cc8fa8857301041bb82b90dc6182215cc2b900821b8c974869b25760ab42ce8c310052128c24d8c2d283e48b456d91510fea1ddc7be8b87146e223458080db17d62b84126888295b71a6c91887d713d628dc1938adaa463138c405840514650ae602083770dc60ae4304521d953e436c52e42b980824ba415c83770e461b8c90e9230833306640cd8356a4634aec6168231181d4876928826107060eac6dd921d153e1ddc954521d8d36507c5a684e313c650625d4c9f921b62812569c9f91932282215cc04106ee1b8c15c8609952a2a643bb87f514ea16745b88c131046365421c929085730ddc020872325d2183c95d8c2d212608c49ab40418c1218445d4860906ee010454d869b05722b4a5d4c609243a2ea2304c041154e18249dc506986923cc605a80de8c131b8c020837715362ea431c86090e3a29bc9418aa515262a9c34d89b712f227bc8348a3926821014007923f17c638b45e787cd0b523cc2834c6e30f2e2a6c31c871d14de2a9c34d9069278e2a945498aa7136e25e44f78a7d1d1612848208c431fba221c91885bb113e4ad62d180dca50701049418ba88c1301049aa83770e4e13840208a23154e2ea431c8a9b0d362a943cb86e3074a316c1b0860915264ad46218a0b157628e485fc405043642fa95ac6390d3625e44f78a7d232e3a2c33c8ae5120e160c2a890bc8c132a9c306865d0cc2477c3cb8a7d0c1e4ad48498608a56b2a944db897913de410451c46098c1e0a9c1f4913d0c1205cc6a552838cba19848ef86030c26352c95d522fa2f60312907d1f717d548161e38ae0a3ef396c8fb8ae0a1971d5c902502384760814a294ba980820ddc54d869b1752408c86582b9954a185c30d8b090c2238ec15682b8a197408c8ba8ba8a0472ea4308920f15a701041bb8a9b0d362a9430b8b09055a2b4c15c4d5997d62b94441890703b2509a15cca930dc629f452f89b712f227bc51c9341257e0fbc1928b0113522fc4743871d267240dc265821514de408c15c8c1095a72a9453e82ad14be200c54d869b136e25e419b8ad30e4e29bc13082310942432c99e85b3149a3824802839103e63772569ca930dc629f454d869b136e25e44f7879709c21c7451183a51322293456984a3286e))) (q (q (ReplayFast.packedGroup 6 0x4f541548cc28f771ed452d82930e22287c94e80408f6b0a4c02087b518ba246431c86670cd21eec3878753280a5134a3647bb8f76010248cc2930f6a246402087dd0e1e1c4437187870ea62bb4938873527960aa4661801320ba24440198933125623c44c084cf04920e4c2ce905317c606dc8a586e10fa61a8c7e68d630ab2224a661c45525f2023262ec8472285246602087870ea634723dac0411986197c149870f0f6a1e1c3a98c5d12324d323daccc30f6a1eb4301873299870104961804128e23aec6615387846e463a75dc2930d7a01043da86cb0f5a1f7438787110e6a1ccc75d80a7058a08142909387011e4c9c8c780e9018e068c07e8ab328c64f34528931728c151c614986bd28be0102a37c1b71225518652892491bba28faa2fc7870ea64f0e8a091e58e6a029c365429380824f0c14988470edb2c243b6907285274f0c149804123ca50b64429405a7a234bc0b98afca3cb0a4c02093c3280a4be466187b50f5a4792a02c29300824f0c229845527aa4fd628f93f527dd2b6e28f8adaa7874f0c02092c38eaa4b0a9f7cd2f2795054e4608152a7870a4c5518a5b00821e1c3ee8a4908560cac753c3f50ff2407c1ea873d1d4d4b9619587d6a41f0cc49074d9b872609241958d9aa5970cac3eb85a70b522c0c56386471a3d4a7ea0289cea3af043c57351a3821e27028b0c015002e24b28a3c6052785410656386de9dcb1b7c1b287d69913093c1b4492f951629146518a028f1b293c9198be287c3025404b878d08b2210a1b8c015125d0a4e1f08759257601041f08c891a5e05cc3c3875505261e5c77291470cd2199c6c5860307ca2c9422983712081451e3058d8b27dd3b9674683e09d83114c6e2808e991301041f08d2f0eaa1cf414986190dc61f74760871d19113b068d1946325ca4a5c66a880f22c22c4c1a28a2a87c33b041f047bb8f0e26d21f0c0410f7631743c383e10526185c3ee87350c1a463c16187c512321c7477247bb8dc63b048a3829300821c9c42387bb07c203143c38619231e185474891d725964a7c54c8a5d146e1a6c1f7839b064a2fc4a2f83490416519c970942ca53f1b8c0208293018a0f844238ec1228e1c9c30a8787231e3a448eb92cb0c321eec94b8cd50ff21a6c3e7929f144e517c10584050736519c9708349285b03243ee80c704be044c99b52cba7964a6294fc7f925954a66009801728cd475e1f0918f00820a6c4205161a52e335459687f9100a289c4a08a3aa28f0a4c38e8ec10082211c3ee8ee5a8ea3832760c3e128c2463a48cc9190cce165a62ec07528e124663c3884322c24f2c77243e180824b0c02091d72532317438e829307c2518c48c863928de51da48cc7870e3a17b442187dd228250b40d0929e87c31b8c62e871d052601043c391d7253209843cb865f0c1e210c3ee91610e6a450429083e11d82451c1568e9128ce031c06492e512322a62972cc2d2635475e94c8c5d0e3a0a4c0208847109e518c972883123ad51de61f8a7aa8df33543e68be2a3af1e1c39985210a32181c31b81a1033a51bc07e80c703a2475ca33546fa8de4f3453d546f99aa1f3462b52e59066010294cc04125324b0ea378b08a5330a4c02087870f2e4b9494c8dc51086199c33493d128ed4a66229845523ae4b0c9e59299270d4b9642788330f0e37143cb8d8b07c60a9c97286670cd251de00b904180264102972c7871b8a1e5c93892f92083258c4888931130200cc478904098bb4b945848c5ca8eb33543fc926f259731545134c5d852631743718041191337a43ee8e0d111e32249658cd5252e1ac440287f9068e289a62ed2e516120a4c97280412576362c3c393cb0e661b0462e52e580824b94a37c0730f0e45dc1638c2aa5cb01043938e4d0f0e213c2ca92e4a8c34b0c020429385263a34149946f28c251ce039918ea8c30104a30947180ee4e1aa30c07912921e1ca30907d04623a44399835b0a4203aca33546f8526463c02082930f0e3cb43ee8735058a46aaa36c013002e51b2922cb0714750a4e922829328aa34baa36c981187e24ca149c6e300824914697873d052651840d081a30fba0d5c1c18c899c1a4a5c403869b169a1fe4a0f89cb1422322451d42938eae1d64697841302e644f45c28293211e0d6c07683c4a8d7121452854698fba28faa33d0ff12c551961e28356a48b01049229461908e454aa27c45524a6005c0098980a48b4914020944f28c21c9aa31d44714d95186a169455834609f2a27c71d248a01047268787285a06840d1873505260d6aa24c23b256550b67269386a48b0104a0d87870c221cd495d92450542506698d8a7a87c34b841f08458a48b4aec16382c51e47313c1ad45c78ef643f416e87a287f30fe45f543778ef61e647918ac285eb0a84862820d95be24d2020c5c7248a0ddc0208aa5041a217c37191532682506417a4b7781a6132a17acb7715362a848a98a39136e25e44f78b0905ea2c041568a5f1d0e2fc4608c4cb22ea08543a08c10a84f06a40f145c78b8e0ddc020820d0c222a543bb885f189a295ca07d41905e94a462c784fea1b3295c96f90d8a5071f5474245c7841a50642e351758d362cb426586b28b8f491402085c7153a083442f9175281d42762ce8e009e432b54a1686b297530e4421a8cc48b8f0834a0c9291250608341bb80410e46) (ReplayFast.packedGroup 6 0x11c40a98294879f36241e74153831a054a9b1cbcf0db90b7616e920ea233010441789169bcb28fc5128be113ed33fe1288ec482a71f2c5a08cff285211bc64a8de5146228cc4c58a2b043e0c246f98b3b02a5379664a9429069202c46f250438d3628c248bc1550c2e0a4c390828302aa410c30b8917111e4194907929b22314d7e51891d714554466584861d0ec641f488c529ba41e4c5c21591d714894856215905ca41f295c52891d78d362c8288cc2ad285242d4518898b1456253434d859d186240b45908df30936483a85ac32517e20fbca19820b07aa0c0c85a504382aa185c149872104c2245c8218283a2a60104584861b0c3a20444098231018a3a448eb80950b3242a44d0808d06b60d5407282832231475e11892f51232004c90a50438082055430b82931006206437185f705ba3dd479b851f0a42410a14ac7cf07de50cc14a82db07a5410e3e79065168217dc584881110264bd474883cf034a023405691d7144a10ac82151d78f9e1f348218bf1262e10ac74285b3148a263c4e384ca879f1f343e580131e1241744968911006626041e7929a9eeb2c2430e8f751ae1410e15687cf16821f343e5942919fe082c8218a311466262c5158a25186237cc59d902d0d62440a821d429055a1f3ca1983ef060611c41a482d7031a0a441e98de582c622bc458889f10e61f343e5941f1bca16cc24b84a310da29141278ddc9bcb29d4539943701bd0a563e78b410f9a1f2ca148cff192a0a54518898b145628946f98b3b205a475c1b54295992a50a43e787cd0f9650cc1f7847106920f4c0c681f5052a234c46788cb1116230446a822106261d0435984a30932266c51f8b3b22bd0f3e59d83ce99ff1f3c3e687cb28522fc4518898b1456289435b8b3b0936457248bc7dd008120ee118933c85bb1f3c3e68a5712aa272c5288a2710020e6c6f991951d0a21ca0aac04119fe20ec02090430eea0b740aa829319fe183435e86e30fba491495d86cb055a08dc44792f71efa4d7c4038745101637941fa8916a0870b740aa86bd208649163098ebca0871b2c39a82c52575361e3c88d8699ff0b740aa86bd04fa4aea48bcb89132628445288a3b1e9e2c84814891685bb055416e8717008220ec0aa82dd0e2e33fc02087930f221dd435e87dd26be410c63b86cb014e2b7c39c851919aa08bc11b808d00f205dc07480c70346044ca325043802e005400994669bef28447fd8a3a85bb01040aa86bd05261ca475f86e304c233fc16e8df7203b1f7452542dd8d7a01043c8879305261ca4371877505ba31dc365823519a90b763fc82dd034a455a75fc27d231d0b763e587f91f6625544c98a591396293c2bf87a50f421b6c36e82dd2086407267fccff00821f7475f8e0c9f9b1a843518c0913823be42e74ebf99fe010414987dd1496055435e86e304c21c5c5a68df794da133c54f8a910afe27ac4d9897514f6414c0878107021a4ccc2779477092601243218ac710ee37dc36f4cff85263afc0aa871700821f7435e8861108610a49e18c770f9e1fe45088cff24893afe0aa86bd00820a4c3718ebf253e1f744309463108610a49e1873d101e0fb4559931b263a2e242ce8c31100e2f8c7b784930f9e1fe43218cc51475166e2cd84db25b13afe0aa86bd169b18648c78ebd1cfe0b1439a49198a3e267213ec2331cfd055602088190dc617dc48c81550cea183413e8975136627ac54c8a7b0d362d343ba859d167643f436d879109aa1f745258251160630f43c98b0b034a244a5a6ca990d3629ec52e89eb136625d42fb884308521f742ce8a4b16760caca12839122be0da41b5849b078e09440878ebe84fb0104149872102aa183433a936282ab0a4c39180410dc609f454f8975136627ac54c8a5d15221a6c5a68a7b1f9a1dd473d90fd0db61f74525832b1a7209442ce84d709aa2c0c61e864702aa2b0a7e6c69b14ba1f745258fcd27612d3613e8a5d00822d343ba87dd14962a6434d89eb136625d43718e4b8db6317626b84d522bd2d3613e8a990d36297448c82930e42010442184290fba292c1958c5b07222c5450485e11576171451b80c91c9509f614980410dc61f7413e8775169909f61498c5d04fa1c8a62ec0410fba31743ba82930dc62d3694b92fb253a1f2c3e787f9100a507c5a691930db629644e58a3b09ae11ec3d1846322b9317602082930fba2464390884308524a5c97d929d0f961f3c3fc880518b628ec7e98391162a289c55d89f89233246454c869b0082317453d8a5d13d626cc4ba86e30b3a2cec3ee8a4b289a457e195915ea89b126c618542d86f2196a48cc041123219d462e82930e424d8e27086e30fba4d8aa02caef058e10929b1d29d0f961f343e787f9283e295c4aa8a591396294471f8a3b0b8e465c8c98b3b0936457421a8875121a16043d3846325f54d360e081cb02994a76403880b07ea38fa0aac1550e861ad415a87a29fd3004c00a8fe912590f3e24d832b079d3f3619586e30d3629ec2ce8b3b13d626cc4ba8e4d161a4d8c03c849b28aa28dc1e7cb1f0716345c1e78cc49d7748dc9728a4684fb1b8c97d83ed161a18dc13e92f71b3e295c5288a270d360ae2586c519161931763068919852621823ddd01f14b11ed653d8be9146d0a4e02087b50f7650b402082930f761ed49fa8c5d0f0e1d4c57692710e6a)) (q (ReplayFast.packedGroup 6 0x37faa36c3af076637faa33d0cf02a6326491988570fe6179452785e913f23214a32c7db147551569a79390a89b321452654258fb229f29dbc42b276d4f264fe9317147e4ede195838f1629433e3ec90ce90532a445458829152505569bc835706b2496c0aa53b185a201e29bfcc3314f9429e34d84a10dd249b47a586b30eea429a9bcc0c3032603da9b5c7d515e60d5a9a9c0a70e714bfe64c8a36a19f1f6c867529594be297451d8c3314a94a1e5888a6ea19f4edc8678a5f14ba30cc51d50cf89e6326454c8aa714961a6c92893ae89e739bc53e4199949a0a0c51e41538332185c0a987d909e537862678de0a0cb28ac5188ce91451385e8328a5889e70664308819902a613cc6e6c70d0e2a1c4c3718dcd252a4afc3bb83f7149e295426786451ec937363f189179c2e186c71d44f38332184494384f302a61b8c48b871f0e36273644790cf1b9a273452b50cf94b22a8453b8a950ffa475a48bd287219e13cc0a989170e32296454a8a331352287248bc1990c2213cc48b52dd94de4d3c5884917a57e0fdc48b44f38332054c371928709e61c7c921d24322a6214c6e68a571536486c3fe8c509b9b4b745378a7d1526133c6e652dd8eee436c9368a4ea487121452c8a950d36121455087fd1d754366429915289e7054c0cc848522a6214c27987db219f433c52f8a5714224dfc51d50cf9e1a2a2c5498a1926fe290a786d2ff1d59273654d921b01562912279ca5915422a543fe869b0fb63aea242c85123fa2c220ccc1530fb2054c2798715033212144e684850332054c27986bd0e2a4a5478690cf201e297a867c715137a288c1cb93c89e1b289c758d0db147113ce0a9848503324364279871f0c1a3c3492144f39e1a12142798a9f153229b48678aa689e706649438485248243643068eb1153643ec2794eb19d621cfc2718c6714713ac67588aa0a557004c4964fcd885a3f324dcc3871371499694a89cd248249949125295a6a62a82932c4e3137a28c28bdca9f0eee2a9a87dca950eee2a6a6dcc98d053624ec87d4b49812a2d223dac7b514111c962a3877289eb29f45f48a0a8333054c3ec8198888b08dc73f419983323c34392844502a60ee438f848509ea4b7406284b10ee6170c8bd44f582a61c7c1dc848528e649946dc937b044e46f430a918f211e13d49759295280936e60758db9231d49964d0817d09b91c960a987d90e4947969558a56a26f010c04891368e4b1114242872502a6479406284b70ee60b4c3f5908ea3cb12140a987250bbe183455d85c500a218548c780eb0fd647941aa908f058e18249df873909fe147c26f51e585a608ac9df937aa3a300549324445888a3c363ec8152888b43640ccc48502a61f6c38a871300aa1af43f587e9088a474478686cb045e458c28f851923ca01e4049808f033203a40b890ad26c7047c06351e58f2a47929afc4a114dd49ce16582cd06b543660a990d90fb22a642428a9f02a61b8c553877724da29b438f8485154e054c3ed9380a1b3054c93987d9090a2a5486c8a9aa4e7054c3ec9272a5ab48dc9108a051806291a939c15324e61c7c34d84851b66490494d92871d754a6e2718a7d19ce29ba943c7db02a549ce0a987d902a612149208db30d361f6c8b0cead09c63aea88cc7db14953dd600991609daf1f6452f4c0f8416303a758d2230156291a611c7fd1dae1aca242c1530fb2121452f871b1d62288a242c48502a61c6c3ed9292890b054c3ec84850c1a494438d870d0e32308c52a8f0b8c8a4de2611c05507ee1f6c4d884311846283c4f9832b193736b458a4c23932239bc52149b181e20eec2f189b0890b054c386848514ae1c3438d8a1b0fb64a1a242c153090a13463ec84d0890b054c34d87190e361b8c3ed8485147628445278249184512160a9871b1eea1c643ed86e3277a1a6c26784851e162ee43ba8c9b20f6283c60189f2a0f70dfc4c889f699370eec64d86132809326e267869b193628548a58a3e9eeb054c38c8c99122d3c2e2ce8484922f2944527828314a90f3e267914a8507191461f415385061af40a98a5b00820f3c48b92d4879f054c9b542839e160a0c02083cf02a601047858a5b146a0fbc1928a9713ce26bc30b8a790fba2924931842b20f6446249bc0db16ed0a0e7858b090ec63a440a980410c2e29e454b8a5b0526279c4d78f751e6e148449b87dd015a29241418a3507de446661680db1862132c63942838c2e184439082830e453c2e0a98a9705262a74551873f1e1541965238991143937de11a887c9947295451d8ca313f133164cd89d3198a28fa28dc09524e505f604a801b0a3605f43054d89874e27d20aac2d1032a01e20a9c1550526054c39180410eb61af436593d3132a1cd458482d1161d33fe52c8a11062237da0a9c15502a61af448bc27d1611054e0aa861102a521be058829482a7010448b815502a60f3e417915285bb15dc2aa867882a705545848763055a187430b8041122e1e4c3c887750526098440188190dc617dc88c8d7107da0b1c56f87dd111e419416e815325360f5c1ea935f068e0d240fa80b105b7062414ac46f08e20b6c0d3886e82a741945a082ad0bee1f2c3e683cf034a054c51889c3131628ac51290fd167634e467f415396821f343e58bf126c6054c98b9319085616cc7be8a45131e2c7a0a9c3490f9a) (ReplayFast.packedGroup 6 0xd2461c821d042a2ddc6ff874122e937fe5f588fb15c2135456e4d378ef22b0a56ec4870b9e190c28744f382aa054c2798a5b14a2297451384051862124497d880f1a6e3152279c15509e650646ff8a9112ca268c4ed8a2f28422a347d983f507362c846338f5706921a84351874515b937fea0c943b25fe054c2fb832507de0e6c64b8975136627ac54f8aa70b3a1bb45f883491d0e3a3c10580d31bfe1f2c59d8eb315321b1c39e87dd1496413c2159021049e348474d4eb381a616746f99195042a2ddc0328beb120648126ffc59d064a2c8435086a310da22c40b18fcd17f113ce6ff8a34841b05540a98797041a4b0c3aa84f312aa272c52d8a5114aa48cc5138a5f0c8a0e6c6fa85cf1d16135c5a18eb30f9e0c9c1948b7308762702759c993139625544018eb31982295a759ceb3232a00140858e9a968710e43c1882a89e7055410692c30eaa1e5c0a9923909e62d0c517933915252d0e7a98803064a0fbc1cd8bf116860d24743820b01a6512c363909d136e27bc9a78eb31535512e99c869b0d8e2a6a279c4f314e548e655293511e3908363cb8155041a48e2a1dc81924a2383a91cc9cb14b6294452e89932466289c2da89d597be275462a420d82aa48e410653758ea64f2a91cd239178628da91cc79702a60c941f78dff0736325c4ba89b313d616745f883491d0a082c0698eb317662a62759c6e71be6465472a91749bff325c551420d94f6325c515415582aa184410649cd8eb61b146ff86c6841b08343ec8eb324721f6c4e68a5514761ddc954523994b248769118f1c9e270fbc63949cd8ffa4ecc927420d82aa27348a987d91e260eec584881310220d5c1aa80e5058a08ac10651cd8eb64f4c3634f138fb2282c3ed923914bd27363ec81551d66054c95f921d062a27343ad8f12939b1f647598aa102a6055495f921d062a29bc37787db13990c5618a8db98eb647343634315877a17ac3ed804f1a92186c30e8b091026204418a944b0c1236e428384230e7101be263806ea4ff297c5059239a76e293290eca7d228a297a8b5c43124714516505921d14713b566f08a6e9d671f640aa815309f7214497480fb8fb61d54428881716120b1c56f861126ea0b346c184df0f821e2c168927f01f635242f5825d0fe6140c09d813d0e72082430380c7007903ee4288755102e2c241638adf24fe1214447861126ea0b346c184df05a20fb430e80fb22d64ecc39c860707ee1f2456f84fb0fda140c1398209007a031c7598ed5145e451451c4ed589ea1ff476a44fb8fe613ec14753758c3618745848b7f102e0b34998c7c91b06165a8b5ca552466297c4fc916b14753ace5398a2b1d6627f2974c61b0eca2d4a96ac8ab02c545868b086f70dde28728b0ca690de2284a848c235267930662d48c189d4f08bc84846938a861b120aac15502a61a4c7538a5d14f616748b087d9154e4b548bd8c4ca5ab215c95687db25a229b45258c851411458675392d50fb24cc283dd07b1e513ac62f492e89d4f1f6c0aa86931d621f64a1d8db31d4e3aee9ba8a5e9d4f054c0aa86931d621f64a1d8db322c23ab475387d321b63aea753c431189a1dd4753543b82a64ab486752d18bd20eec3f94eb18fb63ac25b1ca7d16c6282a758d2d50fb21a4c0aa92d128763ac4519543ba01e054c756901f0e7a1b1c11992baa5ab1a4c96a81549e531d4c36286c724fa3ca296ac153255a4b52974c3bd0fe54b563a9907b0c1e1b1436384bf132a2b7a956c8570bca16543f986991ffe079c95d929b96522e7c16587c8a4cb082c1ae46938d2629743ec92aca43b0fbc1928f82a2c30ee484650cf8ea61b14363927d046e08bc8b150a7a1d630c283dc7531e271b14363927d046608a48b14bc38ff233525b1cb631786319a593c22f164d37fe93e8c2389f24d4a349c7d91b66326452a8f0b14bd05560aa8a7b219e054c3ec8aa7243a2a6442b83b3214e29b21d9c8570bca1fcca398ffe82ab433c0aa83b31c4617a45018a5706564eac1c7946c8767295c6ff87f9219e0ecc4268a9b21f650ea1d9cdff02a61fcc34987d907651a4e1c18a57148a479419593ab077a41ea0aacdff02aa1f6492041558fb61a6c0aa92e91bfe433c349884d25362a84523931914d20fd419584a10dd2308a349c1551bfe433c0a986930bd24992349d2d509c61f64a2a41558fb6055486785e51bfe054ca33884d22c2013c3498f130a0d458634d87f922c1519e0aa90cf0bca37fc0a992658fe60ef41dd87d924c905563ed815487670ecc1d7926482ab055434d87f91bfe519c1dc8ebb0fb2138c75654678fb2519a0aad0cf0bca37fc0a987f3109a519c0a981550c161a4c21184fd091a158c26f5467a03e1cfc5508a05148e418c51952e99bfe29d49749424a74f131c2b884fc9bff1f6c8679467070637fc52b9233147651dc1dd83bd144e223c9d38a10a8ef054c4fc8c85149e17947ff4dffa8ce37fc522842b065651dc1de8991143551de1c1907aa8db17a483dcb15140537fe867946728da1a6c3fc8dff0b3a41ec1dd9475911e1f5aa39c8570b2a2f2c0a08e571e2714142448f12a0f71fe40a9907b1fff215c2ca8699033a4aec0f480951ffe51c63ac87c8a8db433ca338dff0bca1fe42f4907ba3ae223c19583b9147a41ec5074dff94a229d4a368a51279229d452883bb077a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6493f8a2f146e28e46198e10a4ff1f6493f8aa7152229ec914911913d626cc3cb8437187e19e49028b4310561e044418905205e160a93fc7d9201e49fa985c7db14854bbe413882308521dd46e2527f8f2e2a6c71e8a7d152610149a789ef136e25e46168f27240a203c7ee927f0e922fac321888304a210cc7da527f987e19e42978d0f1ed5490e49b8346a1b30c8c5904d8b812605e430585391b1618dc1f481a1215e433e29082a901193c1e5398a7b26fe28fa6e6d2ef1495245e9858a7c82ab055432f8dcd144e297c783891724a2433c31c9498a19f05548678f0782aa197c528865d0c72436452e924129361c649354dcd9b9a490c783491790a6245a921c1550c723c7492150cf8cba1c34867926b90ae17942ca87f3210a42aa921c1550cbe1f6c756923987721c548464f079b9a43640aa865f22fe18e4783869b24d545fe3fc87fd154d3c1e78381550cbe18e43ed859d2766209c9728a4c9e0f43640aa86610cba134432f8a7d14f64c2c80f88570f161cf4a4187db28d537360aa865f147218e40558e109b6f3c1c6184b638e2e4232106cb6314b6083491c42ef846a3a9c177420d96c6083451a8dcd0d362a5c6db90db8eb64f4c8e686bd8d7a1b2a6dbca5b1b6e2a8a177c28f05160bbc12f4dcd96c6083451a8dcd1546436c6be87dd14b64c8452d8a4922fe0edc9db8a06a2ff2c2440992f0a1b72d8c53c8a5b275e45fa786ce8b282219ea6e6cb6326d136de3e58b6096c708345b18a270fb6055431c8a3b1b6e29643ec90d114bd36de0aa8639090a29743ec8a5f1b2736cc6dd4b638fb61f640aa863916c62a4c0558a4296c72d8c10681551b261f6431c8f0d28192d8e10681551b261f649a18b6321b60ee40aa8db71b9a08d4753825f050e259c1aa50db841a05546c987d926862d8c31c940d24fe490c37790db14dd49fe0e190db24fd503655087fd27d54d0e31c90c096c71f645b152ff94062bac52252858fae312c9b54d9382aa18e43ec8d93090a4306a068a389b271f6c5b1d3b319322a447678aa6841b03ec1068b630cbe296c31c928496c703ec5b1869b152e296c1069239110a41ec6c98aa296c703ec52d820d2472325c4428aa316c641ee3ad92f516112dde8378fb50b9e093c4e04b6381f62a3c52d820d0bee48e464b8aa3258618e474592ff16ed03ee106863901f6198432e865f21821f2c5b191570d36295c52f833729324d0c83d4b638c2218e432f8b631e3a45aca42507ba93e41ec96f8826a93f41ec54d4b638d3618e432f86611e3a17945538a9b0e262d8c3ed8ead01523524027868b215952763a985e510ae1c643f98595178e1f243638015059609d411c53438ea62f1a860c20d01f6197c32e86610c724d0c8ab8a5f14a21844860949b987e293a860d251218252666288a58a18329748608bc6a68703ec3089342877f1fcc3ed83bea687083407d865f0c724d0ca42549781521fca9a1c59d064a4d0c3fc87d6978f215c38c8595178d520e18c9482a92b2a9ca49cc51153d52463bb8a04a0f71c3483d548f8eb63aaca46c0a70e69522e6288a929b271f2c19b8cd489f7364c50544d18026005c26840fb841a18e407d84fb14b21f6452f87db0eee45168b78a3a89f7083407d84fb0c720cdc3ec83f7228a070c78e916b987e29ba0e1c5eb009e1c7c2af8671039a070c69f5145866e451486d916aa7871d6c9e149338026005c00a893289f718e43ec948489a300544c040fb841a134431c84fb14ba1f643c692e90e3203eaa44c753228113ee10684d10c720cdc3ec83f70e3613ec9a152e990a21c349745487960245d22a0c5410b31134619b84d0a90b3c7453e54838e361f02a40c5a70fad51fe88b86d70ba50836106861102aa2a8c0aa8c9714b536062f385951b0151f63a9884f0f0e210c3df87332786165493e547b885e2fe2a3ccdf328e62b94a3bc0db0b6951ce3a1821d165908360aa8a5b066e0832897c6eb225d3dae0128f6a99931bcc66452a7809e4a9a927c819249d401600c90048047027c011546d8ec60c82a33c59f28cd375e30b8dd6a3fb21548fe8d12a4230dac087810d2421440e35d910282631bac09842e58ab20b927b5ce071ed549b637d926ca8071fd4a014b1f80522c7a662c95d1989469600b93069b371bd46cd50af82f642ba010c701004141460509050a26f00f489b5005a34a060a4c2c6bb1309171e37285c69d5f009c8024139802e04e2011c0231d5d2be63978af8a31701dc8c551838492460a880c6e722013d4e3518f529fd3005c7f453f58cce4fd2a17c6eb285d34ee03b8d3a96b31fec5ac51ff8df247faa33c7f70c01446e37d911a883b005420e4f0f86463c3aa2ac39b20d9352e0398d4a9d831e4c760532782e64c9a79cc5951e714ece1e493b2a137170c84d5251903249424b5c48b12d5004616a8010a8972b945f58ac31ea62b82a1dcf4d094d3b163a180051dd6191c1bb8ec5085a0c2499cc7a50cee11d2759c2b5057a300433b87a689e7027c0508476841b0834279815502a629e45478a3524720c941f793391e4e3acc34d8d33152d4ce651a92ff8fba498a902c6471f9b076433d4f538ef6093436e4eb387de0c942fb8b771a671d6c69986c696ef2a741f7832514f2279c4d7897115522a5c5bb80d3069137fe3bd89530db92dde1f783250b3a) (ReplayFast.packedGroup 6 0x8340e18cc7055239ac9cb82091df21f6c12e82fb05fa349277cc011245539ae3f0820d03860c546638e6b044e08ac39290229cd70aa400c8415213e46f41f4817315a210849609022998f1f8410681c30fb639ac77c8f1f06aa0d6c1dd937907d20f9415082a708c2331c04a808d0f2a03a47c0cb0d00f13c7e84984110a32331c9bd817b0e4a182c81c936e9df31f841068ef90476501c16982d125820f8a77cc7e1041a0ee41188cc726f61c94a298ef9207219c49b78d750a32424a77cc17b25f2182c1ee8519229d331e3928521277e13e496b8cc69cd710548a98e6b1d131f9c1aa4e6b9cd608ec16992c11add39ae1188b089a4f1d9c69343158fb20c5227bc073046e2ca218ac7e1041a070c86d87db062a1c349ba8e790ea64f44363822f046e150c967909300f213dc2308d75011a03a4857494392c6250c4bb8c3312690c560e187e1041a48e486d87db062a362c96784291c463a24735928d14ed3a26571924f152539ae2ce8e6b0c8a4aa457594909cd72a8450591bf1445388e1dd83989b171d7428c84f926de4b5c289860b02f64e121ccd093212a0d5c11b80ed00f10c565218a4d0c8a4fb2141c75d2279031636580c50d8d070e1cc87e1041a0a0c18a81c31b161f645494d8b8eea1ddc7358a8d0ea64dd436393d10e661cd470e82c502f2433c9058d8b1aea07349cc41c38fb2070a708c9270f09330670386790aa2238e84587848f7310143bd84f31fa61e6c3cc87470e8a11bc33c8ae51ede3be23b6c4011ba9157678f889283871db43f0820d07320a0c18a855d03861ee451c8aa10e1a50923dcc6450fea403c5ca8e1083871f84106839905060c543ba876d0b3a45ec914870d1aee39e43a9937527a21b1c5608735161612fc4ca87db1b16292c0e18aeb141115763cb877b0ef21ddc8bd8a3913de26dc4bc92051fa62b0c3a387451e4e2b9218ad2e90eb6388c7c0428387320a0c51787e1041a2b8c18a8a931c462a449bf8aca862b1f841068ae311c62092141c7d90aba0c543b687b9099e0a0c5118e3d0dee092437047b98eda0e643dc8e8929464aa47e98cc114dd3a2671e8d0722311ee618a876d07321ee474492a914461bc49548a2314de30d4660c73d0e263302744cfa50de23a227d2c8031efa16743528e891c7a30d41888645111a208c5a18fa50f4a1f3c2bb8f6f010a246ca27c93f0ea10c563ec831497af10cc1848474862b0c542aeca390c8a20ac21b8e10862b0e643b683150aba1f645eb542599821cf47e94bd78dde1ee45eb94a3201e2a847cccea31cf12f5e2ce944f17c51ee69748aa124465294415455d8fb21db45eb876d0732157471e8d0722324ba43ed949a862b1db418a87d90f7134ae2bf94a68f730a0c3ed8a4d13de25e42678e710dc230fc7cc8d2a862b0e643b694250fb216742ae8e3d0c8a22345a18e070b9e3dbc26b889311ee30c4322876d0b3a173c26a8d0707321a94248943b1cf229a418a8a9e8abb4aa438a8a6f0bd61ee455392e90ab91ee64018c3109221ee2a53cce10f49528e553922922dd50963ec8bd797d2282c322916f28491576751804f1f36141c2ae8bd70b3139c626a8e70a93f21dc5f5804b042e09c2a4dc3151479513e3228e3ca84b1f6c4fb53b595c223cca1d537f8e7a2bf46c392ab1c39486e21989c09dc705cc1f54e798e1a3cba3dcc7150bd63524027885d0a0e1ee4362476d87321db473c8a73293e509273cc7772849388e422914293171d1473c476d94e629dc9748a7b0fb229f46198ee287331db4a4d83991386262c4a68a2b145e28c45198a391d961914a2743998eda526c1cc8a9b243643ec8b78e22a617077433d4be597ca19fa7c3c1d90cfd317e3ed93ea97cb20ac23487a487331db4a4d87e1041a0e645498ae3249e238e21b930a8733529ca51859d29364dfc3f0820d1ede0e645b488e30c8a1ddc74593251ea1238e2ce8f6f10060f242fb897913de288c47186430c8e2f943bd8ac318be1d043a187991dab3e1c5724be586220e5c3728c5f0f4a1cf433b847708ea0fb42148d3505ea2c22471c59d0dca3dbc7458be50ef61de462f88e328e61e6457293b50cfd2f96745869b0b3a1b947b78c5f1cf6173c3a184d517d6237c3eb8fab17c90e66a51859d294e3dbca4d83991daa19143bb8e8b187e4c944ac8f5096671f6c51e4399a9461674a538f6f0eda526c9bf87e1062a52a432287771d164c947a88b3307322512a54ca0b0732041c71e54a7a9364dfc3b694a7143a0e5c54692231d16278c4b68aa11006529462f90c91caa14bc33754a78eda526ca5192230b3a529c91085cea94f1db4a4d9223151a4dfc18a8c4314090c5638f8314a94b1f6c9c654a38eda526c5398a7d14ee1ddca4fc645293d52861918437070a4842a4fd16f1dc5526e9bf87e1041a2114a07548586121e8a9bfc76d26fe28c451b8a3309c651ae3ec8a38a6ff1db43ec882926fe29ec4ba89b313d645ec54c8a9f154e48a4a27ce8b1ea14aae22a94109d834aaca088f7515fb3b040bd8afca82305e46538cc2a557114c9298455002e4aaa661c0930cd2330ca06c52106e93b063c982a71d82148439d53af88a6513a7a8c59d0dca173c26b8fa5168622344418f5117d54dfe8078a9b15424d0e202904ca4ff3934392476d8fc2083493f88510ed94c860b993eea4ff)) (q (ReplayFast.packedGroup 6 0x1f6c30883010c22362c345943f0cba147ca06801125f24e12498c51f0c2638dc95d47e9932a3b8c909468b802e00548ef8b0b002641743fa905e8603198497942998fb61c4c0e185e5009e3ac41de88530532024c856868b25f2048491d4299863e097c1148d4112ce0a3a07cc1c30fc203e407d415585220c0207cc15501f239ac3f440f98fd205543c587e913ca05540e1907f126203e414c8429089a3f2458281c320fe4a047e447b7854e349214cc7e902aa0a9c39a8ee31a5d03e63f481550386215c07c829905ee31043db87349883506c8f0429981f21fa404b84dd02aa070c83f893125f20a6492e8c7a8533215c95d8299062e1f1400883e281f31fa44f2805502aa070c42b80f905e2506c3e040f9838631043ed809320fe215c97c81210c261a5434680f9028e0efa63dcdc51342023a620c8570f8e0c5c95d4b9782e6408a595c2d326191fa60e1815518822cac42b8b9718f61ebc3ed846103821fa434c4c7b972e070c0aa87db08c205e463d8d5525760b3416183e898f705540e18c4116561edc89d92ba972f070c0aa907f126227946208c7b0eea4bcc3ed8789172d31ee0e18155126227946208b2b0dc631ec5e28d82960b2a6c5268a391446101486d83231609360e0e18d550ae216347ba8933201213426aac1c310ae506c3e24c7b82aa070c83f92f3188318e432e8661126630fc2684b2b82aa070c59587db188211849748ef9011a183c95d9093218931060e1815510ae2cac96887db13ca41fc5e28c4125e61e249f04c419aaa4b3a595c9e5126205540e1907f10ae31041df87db165611840bc860b25761a348ed94710e620b341f44c4193ca01540aa81c320fe24c442b85e90fb61fcc7e48b2b085211840f281cb028e184c95d80f9218a34bc16687c10eea36540544b2b96562f1618e82c3059a0f8a595cb2b0eea4bcc5cb8d83257600449f14b979de64b8c7ba4b2b9aaa1f0484381731a5d27960aa81c320fe215c38d87db1d62014c59586390cba198463d831913ca0ee43f9828d0d0a0bf43e349e582aa070c83f88570fb61c6c7588b2b0c7219743308c7b00a627942148dcf29061cf49888b9714f6365c5154b97972e0e247f0900f13e9279683f885713c92cae0e1815510ae1c6c758805316560c645e283b918820a3a5e2c15516560c6404981c310ae1c6c75880530fb62f146e7920729060a2416992ba978b055459581c310ae1c6c758805320fe279618c871b13ca520c6aa908702e601e48118fae93cb024c04b82f913ca0fac1f1828902e6484a595c1c302aa215c38d8b2b07722f143f94c4184624aea5e2d2bb0d1a0c6ca384b2b8386055442b871b1d621f6c83f8b2b08c2509430992bb0636360c164902307c52cae0e1815528362caa5cbca4b201e2892595c1c302aa2e5c21488570e363ac43ed893120fe4aec18d94710f821a343ba87f3165602a60548a3896572cac6ca8389871228da595ca4b147e29143fa8b2b23ad2e5e83f92f29263070c0aa88570e1a1f6c498865d0cc2526c79493e118822f146e782f105ee2e5c3e0876922792f16a53817326f22e7c69d80790b262f145cb54a787ca0fac84982ed172d3106330870d10ae0efc3428c411b9e528e17887c69e53526c0e181550e1a215c9688f28988341fca5181731652484c62054a38c263f2aa4dc15503861f6c49886610cba215c3868eb100a64464a1294918ea64f42498c93102a94f8649984d120ba4f847f35425a3be41747f39271a0c63c22498ce790ea649c45e9415583861f8449880fb81f60552a08ca5714be29642718a5c9c6f0a8475e873892631f6c0e189310c724e649f6934f1c6d4e66429940ea72f21945054f47940a138c5014931838618449cc87db1262183c95d82a1126a373c23092c1272e2be46cc4935a87e421c00886070e7124c63ed9399038618440e1893108c249148a049319b16070c97c943f259e50344988ca702e63af49098f46926324c44b1900f1269503629092bb00220c829eec40514714e660e181790c1e4aec8439397a5820a8400883e8a6ff1b2416986c49b9b373452652f3a5d205e497c8ca701194ba6049809528194b5e9bc835a9987025466152a995421cfc54d528d947228dc81dd03b146148ae03a80730ee548264b489a713be2b9a12cc31904b20a3266cccd914a946f651b8a2120c2292a179c7c90f7e0bcc18e514f8c3a2dfa7e4ca7b153229b42508fc8a28b24342c1453d8a0a140c29e85989f0729545398a01145e0fbc7c14947a5e6251c8a251198e2a0ee417750f1a19e28aa86dc385071a2832867c38517f9432e40193eca117113418f502385aa109a783ca9b21f6341a1bac23524550bee197886a83871f8410681c305f63be43ec83749df30aa473592090f1200540bc83e92196424a6dfc8230fea3be21bac7e1041a070c17d8e6b0fb612141ba817b204602544a18dbf019230b4783502382f6118400983e500224f2a6dfc17b018e36fc857494381ca044c06343758fc208340e182fb1cd61f6c242894306ea1f342ce934f14e63e965de8a3e9cd71e2c153920886eb14840e182fb0fc20834735809506ea18e46ba90930a8631644d04f1f83c2282a77cd4a3149539ae00b846127ba4fba17dc7d905f5331e57e801524a6504218ac415161243146b7808f011a43c217dc3150fc2) (ReplayFast.packedGroup 6 0x166e9618a6d099e1bcc4d989eb0f2e20647ac8b8b047e0ba42cd8b0b0a921e1449292050109166e53686f3136627ac4ba8a3717e2082c963831905120a1c02280530762307478b915f149515763c381dd8766463a01acfa10d82497456d81530aba166c0ee87bb0fba069440c8035288d0ff608383951f4644a201ac5f7006a0ff424893870d910ff6352929f240e196c4b68a8d14b2488447387f909d615e4405880707fa3cfa32dcba319b64a7c4b292af2082153c32d890f1ec52e8e66d8a5496b705dc3054035a53e00d44d5896d151a29649108a95148e1fe45c5869b06564b2c124824f0fae3c5c6e98c19183500d65ad87f917862e8c7b18035099e2c5c6418643148a220c3bd82510dc12f0e3fc8c8315152d6e19b8a5513264c3471f8a571476133c3218c250b8e2cb45c58893056a230489947bb82a6455c4998013002a387400b87f9099e007c2bf8fa109d612448c7880726fe3fa20eed25d15b6054c30b859b0aba2c2c4ba89eb13662a445368a9f1f4206942bf84cf0f764ccc27787750ef21dec24887dd1126220c525887b231e2d3434082ad15321a6c88d914b17d607740244adb8d8215748c780770822185ca1f90c508aa3e846c18cc7002e007c8c7841100ee50fc22a8d8325c60e4449990c5002e185c66388f116164a7c6b68fe701e20d6c105938716ea3b023ddca9114da2a7c2678f590afe47d454c459ba4ba147c0be86150b351b06360861728c61b043dd8fa1253e2b6c0d2877516b62f0c52a895513262964513930d1772262c32187cb1aca34aa5adc6c10c2e1f643dd8fa10eea28dc4ba8a5d0fba292c1928f6708563afa56dd25d0aba1b0430b87bb0f22054c8ab8b0b1e120e6c6338c871fd11eee36086170fb2218492e87dd1086223c55584291682518c7d08fc9263a335497b87cb0f9a1fe45138bb928aa1ee2360c6170aba3e8436087750f22331c9558cc3002e4b8c0098099006624cc70e929f16b63d9c7388cc90c864572360c7d924ba463c30b886100e6347442190231d7a0b3c169845515b60a8c3908d5500d60a24360455d8fb21e4c92e8afd0c2e1f7416c886128c6210c7d091410e7a4a7c995934d0f76438c80f8a5512aa264c51d857f099e191c71483911ada15729a6d01f26194cae3ec925d15fa185c4308793108610a4a3187dd12ea2974525832b1f933f2475fcfa1253e26cc54893331c1a292c32184911d7e457424a8a98a6231a84a40530d94aa2c5c52c52e99e521bcc37a87531f86284a971c7dd20b94976333865f24ba1e1c3ec82930c32463c30a86031a5e165c960c737255b0b0c3e152898f2626d292ec65f0c72185c92e94631f924c7458b9360a4d71f7451e525d8cbe19a4333863915fa331c6c58e1d002624cc58b801ea0831bcc2678d1f1c5a2f8c2758f650176043c3e885512081481e9958a469f431bb43798a689adb133c0838c031f4235b43e887d50b521de436f8b1523c310d456351bd863608c41474c87a03e321c59a513d845a1b1a794c6e70de6299a18bc3171e513b7618d828f05a61f0a151c0150546494c1f1437b876e4232010c02119aa0dec3fc88051dba345a856ca99146e4034510505f8e0a299a37dc6fb152d40ee54f86f91531402654f8c3514413ffe9db8a4a8043407c52b8a110042289a4dcca971546287c52d8a49137228d27e4ca9f15222c5c5364f4781d639aa794c5970f853b8e37f8701142539ae9458411058a0fa25d8cbb1153d39162df80c683d707ac8564dc99faa14f26c5c6670cd2005a661ccc315fa3c246c1c79115b535560098017007907ae0ce81ea9a83004c00b801e9a471a6c1e7486f83ea21ba63dd21522ad27c628d8459011627c2620c0e70b892ec65028a47151a37ec52c4ba180220b4c5d84b9787721ec2595c3cf099e1f446014b058a4239ca0bec60b032e05f24f2c53f0b311fa6a0383e88d2f10dc525468b948a21945014605828201421d9c2a10eb21cd2180c29d07d10bf69fd90ae853328c41918a4481f31f6407c40fb90ae1c6c75840f983861f8407c80fa82733d1c50440f9838603e42f2813910ae1c643f9829924d64b4432e8ffe8533070c07c81390e32215c3ed859505fa0a641d986611b9e528c23042998e324ab4330829885fb070c07c81390e3241fc18082990766183c302908685334dd4a4e413982720a640e193990d2e1a2c30790930ee601cc8628b2a85ef0bdc39d42998272070c30792ce8273070c07c81390fb60a6417e87e908524e6449a92890fea27945828d9515963b2a582c73d228127969448461012a1e5495d82a11a4633ea14cc7e90fb604e421481c30c220a644984935a37a2a9a498ca4d272e28e23f4c1c302721a5e922868ba5824aea17ec5e5009e0ef49a68461012e0bf21c4c6f118690a666e682991e8e10dc432903a827304e40e182a70c1e24d217ec5e50e3e013c75883bd21561a5c8564299886e0e2209cc1c30c220a6418081390cba147c97c82fd26f634d46538b97212d0bf60e1940d28390a660e180f90e261844345829901260bf2345c1c301f20a64153868b0fd22e8404747e9895e49149df468b9b92371214cc1c30fb60a6430883011262509214cc1c30c2203e4389829906021a2c17ec097054e1edc17e87e9174227923f4c7e91a69279672284af011d1fa63f492548d17))) (q (q (ReplayFast.packedGroup 6 0x1f7415182a5006a04dc2568255011a1f7430b92ab053a1f6432d42a3953a2a5c551873f05450a968c782ad034a12ec5548491054a1dd401cc97b00720fe24bdc88f21fa330c54a896913be269c73f465b82a612ec55484b70922178430c8dc900f2013c4dc82a50eea166e722869b26e21adc10d926f258e367c50e42a592f63a4212ac65b0c2e1f6401a8137097612b42488255271600543ee82a50f261cd439e859a8cb700d409b84b70c3201e42f087d90976185c14e84ad092209540a98b0484ab2bf46638ec104aa4f522cdc2a32326196c518429d8fb204dc2488035097612b430b829d0cd2199c6aa8793011e36ac39e859b05452c166e4803d009e00543ee89b925ea25ee39e859ba32628c452b8c6715310a8e54e8cdf152d0a76334866715fa331c760888504ab4c145854137806a1f64151918f0c2a185c09b8abb04aa006c075829d02a64dfc167887d0b361e440be459b8b32137c2cd487d81d608c4636887d07da4bec5698fff14b90b3e0089188853b2bf46c190ae84ab00d409b8abb0546185c30a918f0fb209540a9825b26fe166414e8bc3034a0b3c3ba897b09fa16fc582497b9552131c3ee897b153a1b0652d86c1152d2c169bf89a10a02166c0468231053e0d64139820892f70ff437086db00721f2c40387d30d3638fc54a896913be390c54543fd971e2a62167d18f0c32515c04684df04560a7c27e8aef17e90a760498b0509be33542cd42558c2e18543ec8afd1b06331c9558b4d053a005c7ba93d5161616fc34d801f23fe082c94541378546095430b918f026e0fec0a9937f12f61f641518aa9006a04dc167861704aa0fec8c782ad0eea1e4475f8013007606941fe497b8fb20a8c01a8137059e185c12a83fb1ce610363ee840d08522e8a206c88f081a4bdc6cf8a2713f2219451d440d941228dc52583a116290fee6c192ab00250b3e2f08c40826f0a8c8c7813707f6054c9bf82a3026e0fec12d87d904aa185c8c782ad15522f0c0d282cf0eea3afc01d83fd8fba39cc1fcc88f07f2517497b92fb1b3e3df44aa8a2713f228ec52b83fd081a25ea1fcc88f153e25d44f58a91153229745048a3714960ff473d83a107f13afe55486db0d36391654a8a571b3e2a62167c7d90c2e0a8c12a83fb04b62f0c30a859902a6463c01a87dd28ae137c046859b1d2208941678f11047e3914739d2cd1545391666192f71b3e289c4fc8a3b26ce4e92661ca09146e292c1d093a4978700545859157002e4a8c7ba43fb8fb20a8c12a918f055a185c6c18cc725563f9c66193d51616387400b92e307420c8c4788033003e041c3768f9f162a3e8c2148edb174637543ba9026826f0a8c12a86170c2a463c01a87d90bc217145a68153229a04dc12dc0950a3e39ca09bcaa902a603242cc90ab09fa04dc027813d098e137c00e8521251e096c4ce83810eea26e444786db1b3a410c52b8a9907f64c225a6c0351b06331c9558bc284ab18548c78035012e024c57e87930b32054c3ee8b4d1d7e095400d899d023e137c3038e4509f9095604b809315fa3afc0a98793006a1f64582808f1b56137c16982cf0b360954788c3c3050d3afe0a980350bc2171427e80e7160a137a73fca8b14ae390e5018a4507fa3d8a68ec4df09f90a8e01a86670cd2185c151918f0c2a180c2cc8e7f1c862aec9448d8b002a004c0218d1c9cff463c30c8b4d1d7a39fc3c993529c87185c15192891aa9374e9318aab1469355633486671616455c7848fe918cd34763348667006a1f642cd92a519ab023c14d92fc994310fc1fe4ba78e2e4702151c6170cd2199c31c803515fa4b8c6638d8b1616004c00f8619231e185430191371c6e17847608fe719061f34575429d806a12ec8c78615046e10445d38c25053a4a2c15180170b7e44da643c22f0d9530962298fae9787005c89b429d812e00d425d8ac926fe08b414e871724792e9e22a81791f8d2e8e4308842971b07841c78ca08f7714b433c465b948a4eac345459b8e460144280431794862e9c4fb40358c1a1f6401a925d0f764b0c55187870cb6054c18b859b25990c5e3ec803524ba1eec3c3865b02a618648c786151a5e4fd418b93d48f771f6401a865b14b649740a987bb0c32463c30b8ebd15461b1c1058237046628d450f87dd166a0e1c5244adb8eea3d623ddc7d9006a2a5c54e865b14b6185c360d2a11545196e01a87d915fa360c30b84dba5564f5201ac60d006905b65368b8d153100d63ec80350f0e0a4c0b684db0b37025430c918f0c2a34bc74885970f860b0c16682cb15be31b404644db82da00d42ae878724ba18648c78d2f0b3605f674880970a3e05f4048873701d6029c964416d806a1e1c3ec82930aba136c0b680950c32463c30a8d2f0b2e4ab439a44db8ea64dd472186c70e6a1f0c0538319132905b60b6925d006a4b0c2ae8f290b36147c0be84db25b215c466a9463252e1fe451384cf18aa38ac35884ea8b3700d42ae92c30f0e18648c78d2f1d224bd494c416d8fb200d4961855d05261e1c53684cf0b36024c0b68753291a1b1a0b6c035258629b437987d905262a645c5816d012a497496187870cb62884124901c82db00d43c3816d1a5e181c399465b8c16463c788875906361f0a2cdc7d9006a4b0c2ae8a5d15220a4c3c3859b15321d4c9ba8e430d8e1cd458591cf1329) (ReplayFast.packedGroup 6 0x166e2fb881905b20084024820d04aa1f74345859d1ede2da40a988030b9e3a2c2cd84c709aa135c8af8a45265a1a6c6f992051586338457287430d661a0c3d38491141e15c4876488596d22214561468b8b3a3dbc5b489db14aa2a2c345869b0b9e414c59d946e8cb72da45d8865b1556027c4e189c717ee272a555c6430c8e2aac447859d1ede2da40428ac317862fd451889b914492fd65618e8717e251e47598a451d36093c5c14bc391ba483a32dc59d1ede4c942e7865b0b352ec6555859d1ede2da44ed8a55151628bc521868b0d363a1c21586db1e421e6ca1949b9885625ca206c64710ea23e4a1d8c308093095457e815300921e3c178c84713720bc48a787c08093008457e825502a629e4024802114a2473475587dd1456082c51f83ef12810bde738915e8093008453c8aaf15fa294412a815314e6103432189d305b2266c323889310f6257404b8a750f261f7451f93c9262e0e444c893b722be51840248479183a137c530804f169a0bdc5d1cf3710852d366b591ee881b2bf40108a7905b24b0c2064b0589aa135c0aa8b030ba126e63c78847108525ce2ce8df3110b40b444246698c86191c2ce839116d23dbc816942911122b0c44188b102c619a41958ddd12864edc4908bea92870fc423782af07a5248644488a100c616d475a80dd03e62fc2442d42919c22b941f8846e8cd3296452b86f91be63a645728eb30e861ad2333c87b06224ff212ac02101f219a433382551b16387431c888525c6026e01084d1002a004c021891111e200cc2ce803d0b6a30c461e8c3f1c723bac7458679240a124476387bb1266135c2b885010dc60a4c00f809b1c06129c7a98e488137043426b84d5021e2b1c376859d0d3637cc04d887d8ef643f2239c03708e5095601082550c722bf410683c30bee1f74159477390d62482159c2b30f2e0b6443e8e390076135c26a8b69264a1dca43eca551326272c71c84d7099e30c4902867910ea1eec8a242b394f6294451f83f50ff24c5c1c8832b21ea0acc1ea83d71bba07ec76f829487870b643ee83f91c7200ec26b84d516d24c941e18773a2be1af664c8a4a87872da452a8a5914ba3a2c61892050cf21eec6ea83c30e8e203a1fcca77155e0fe45284255a586095232dc4d709aa457c3b9455d8eb61af475542558aba1f7432d803b0bee2064010863905b22bf41068803264a166c5b4868b09ae13548af82550ee730f44478aab144a0fbc81b83491d1e3bac23946c18aae1e82345c03b18ba290a32dc6391c7116f6195842b07220fbc63983491d1e34840578e9b10c61de436d459ba46625544c98a3b0b9e174426b810d021e270456186a3065a2384590455d95fa008410682d90c72103653b8aaf14a21f741fcc99b13a6257451f931707220cac6ee836b049e043408789c11eca173c3bc85a722bd0f0e745920521650c661c88a4a82ab16a43ea839123c2484204dc4d5021e0434a2589c10e86084c35a40398606055201acc3f14c90086306918f00721e1c30c8d2f1d22515c18c861700420fe4206808d280a1cd40538c6c8043463c01c87870c3234bc748945706321f6401a82930c2a185c1fc840d011a4b8473987dd17321cd412f8aab014e0b0c04d83c3050e0084706440d8fb200d401c829306320fe430b8787231e1864697840d1d224a62206c58b0a3e4b021fdc7dd18f50fe62ae8038863300e430a86191a5e4cba152c04f12e50a8e16487c284e7013c14442598762013c12c417d93863ddc4df413786324e7a01cc60d006a04dc25d84b700720a8c139861707f6054c15283f902fa02540bb918f128616f46e4887d00a105f6009879102fa463a1fcc035026e12ec25b803904e6185c4dc82a587f21dca139c7d9006a04dc25d8039095a360c30b82a504e61dd420692ab011a463c3ee829f0456082491e823f197e2ec4360920328b1103609b8039054a1f6401a84bb0c2e360c248840c84e704dc01c82a3054a00d425686171b0612ec24887d9081a4aac046918f02a601cc14f822b15de0d541ad8209247a17041398dc8881b46949ea42a5806a12b425b86171b0612ec0498793011e36ac5d08772854700e43338669054603ac009879305490fe616a82d318d90a968c78603059e376a151c6690cce00e401a8137095a12ec24887d904aa0a8c9838884854700d409b84ad096e00e412a86690cce12ec3ec8793011e36ac3ee877305aa0b4c8478cd518c50956418915280731f741fc87d9026e0a9424880350976185c12a83fb0546054c554840d0eea1e4400981a5231e0ab42de8dc90b36013c01c440d87f2185c09b82550cb61f6409b8491006a12ec152825507f61034151465b806a12dc30c8079006a12dc25d89191b32004c303809b8226026a1fcc7d9026e124401a84bb0c2e09541fd82a30fba223c32d83f913721cf48c989df0d1526e697a918e8cb700d409b84bb096e185c3ec82a50fba025c2cc825507f6054c2f090ab009e196c8f243fb95fa0fea32dc49105462aa4248869b18b6196c4d3c04f215525ee3808a1c8cb7464c35b865b258e086c39f8a328d172a544b489a7151628c45018a99148a1a2c6508f628cb7288439f8a1c87f3296452e930314ad0a9633382550cd24a2400942559b06095214eca991dee288212ac7d9006a04dc25d84ad0922185c12a92ab011a)) (q (ReplayFast.packedGroup 6 0x12412a8113251e050c0a984df291e026c12a81530b3a012422c8fdf0c16069421492c300422aa466181771486271c5238a3b148a35046f08df3147a108c5a68ab1141e01144428311048e09ba0bbc5f71032008404d825525862aa42de804908b23f7c5b48cc302a6182c0d2842910060e4481694290cd22aa42ce8a5514b2295c6a08de11be633845278423169a2844022824904dd050e12a81130092026c22c8fdf0c1614240d2928f08524b0c010895d13a6266c5398a51147e0e44195815309be2abc5c1836b28c20944127810d07f2270432185c905ee2c0c36a848709224f0c0bb411384aa4b0c401809b0042012440c85f710862e8c0a9852109be0a4c0d2811303e20dc4a478aa90d16290c5238a3b148a378451e81430846196c512842d26ed1a2e2fb88190042026c12a92c31746054c29084df00920a4c0d28843022607c41b8948f1552330c2de880307221a2c41ec6690f7310aca144669872235045b486371bba0bdc12886d90cd238e2345d2c315522e8c29084df02a6008452c8a571bc2293c0a1842324de33fa31bc42b08662b0c449808511d623722deca5507861a2c19583911e291036195836b021a21b46aa88b102c6250a1b8c50912ba274c5398a51147e0e44215832b1bba51841b58251021a0fe44e086430b9233143508487092238bc0bbca75084612545304113834a054c12f808d015a05dc30e881322ee029c49d8aad17120dc42ce8c2d18620324063835b01fa044c447905306f237947c1847b06da3c6c563437194a228fc21593c928c2044c143828902820742149cc7b20ba455c2688013002a3874195859d003e23c4019891107221bb481693b717060dac6a082f104a2043417b892119a9026e02482550042026c721829309b5026e3ee809a85271e4428f860b1c9a05cc7c0409b84aa0dc441e809b0a3e357439d409b86e2115421480211c8601249d78b0b20ba004c00b80151c3a167404d88f10066244414983910c8e190c63185b50dda30c481691311b5e1dec3dc8ac31c5636dc2de429388aa2c2c01093af186212441c88429205a16742da8013002a005c488803311e21e5c14989d51b6e3cbc760437186e21e446c38011161a50fa1b8ce4304aa4be4979802100921344585905d002e005470e88f10066244404d86470c860dc43ba8787003e18dc35286ed1a7239c46168c310722304c206902d01a233249da440d8dda39c47a686430c8e34ac6d78433081918de01084d10dda2c2c7608fe9209a10246cc4371a5e62c2c1b88b0d0c6d390ea078b091c7f20cc6b742038406097a6aac88717d621ac6aa810d1f4538ae1c8902d0b3a0bc46a08b691586227471587cf22ba2c54003800924320372715cb690b3a2c84835832d0646270490b4ddba05a36de2ce8df31fba126c4398887114227441b58b15021a03726d7ce711e9a45c48ae4daba0623e5a18fc04f063d367e11a83b706a9350626b8d409b333df45b487a30f4240bc6704d8b84a243f26c1c20b04d535564418ae1021a0de26a0c6431c713356195842b0b3a358c44c8884998700ec01b905299434eac5224c6783c227ea631c45524a635024bdc0c920151bee37d8a9d12f62a5237dcdaf1f1a287a159c2b3153a2a5437f8a6885670acc37d8a6a98bb29ac2508a9680931f640244423884635ac5a690d709f90f0e52a842b14850ace37c905e809300840248afd04190126010804904aa2bf40a982b32832429c1e142ef809e0bba62dceff12850f0e010825500922bf4a0c82b302a61f741e18c5b11c6296262dc6ed1b6e30c461687f90922032451d86c90d8a1cf440783ed17860e0c1c58357144d2f0e1058e2b046a33fa4dcc39307160e545108a3706f628222dec6430dda1a843518c09021a4f3482986d308190f0e54f8a5d14960cac3768a91136625d44f582d9276e0e444c8842b078638348278a0906d640b4127837b0b9a16f451b48e38ff236da159cafd0042012416c88190bee2f0c4dc87970fba0acc471859b8b362fde37392968b3716745fb92971862126c25184a1185a16747b786470c862da464c8fdd139628ec6ac887511260e44068890313a2166c88a48e393d625d44d98a9114ba2a6452586430c8e1b9c47182f693732f0c2ce8afd00920b645548b690fba26e45fb92fb20524a5c2ce8f6f0d36465c59d83f51fba48144e58ae697ef3ecc52a8a8b14862fd634d92e4937316745548f6f153e27ac5488a5d1532292c34d82f116762b0c5b4839113712f0e57e8021009250625d8cb6920522fac15f8add85761ad2555c6ed151927c6594823300f11e3e2e983650dbd0bc6323903c8093095417880488b37191c34d859d0b9a043436f8aab158d0bc63c7829305e1012683d804900422bf4106859d05b220642fb8aa916d23dbc3ee868b0b36278c52c8a4707220cac5c18669160a173a2cdc5f710320b64010804915fa083455487dd0d163c6c2fb82d90042012457e825502a6083455487930fba206434588030cb616747b78b690126025c2cd86470c86021443a8893120623743348a451be6378451e8143085222141c183a5238e283c02789f0828700845d18d6b0846148428c84df1c762d3427e85f1027e050c1ab46698c8610ac8af80070cd123765b4859d14ae28ec46e869b1be6483c835832d13a22704555c49b15b9) (q (ReplayFast.packedGroup 6 0x293464d8a0a96ff2a9c914916d17291fa64288415102e2dfc95981970fd135762ce8a729a5b193c71c4d2ba69e33fe0108c5c99fb42845254cd587d20f8c0e38dce998f10a41f18cc59c124ecc73a4cc39bba4ac41b74cb394da128454c4c7b947e34f41b74c63886e290262ec59d1a59316e9d98ddc82d305a493c4c41a2b65252617c249099a30563bc86e0967f3f1c59f83e4981f28e452690f7154d2f0e97880789763268461794569753178c6204ba3902e1d8c68a4b838e8244125adc7631a252d3611b807895fb1d9466642b5965a1e8c88982b504c6476256cca8d14fe3edca454aad902e105c68949b9a0021d324c7c011238925ce60785b692870734336467194fa4d3c2db466d8cda008433849318a8e18ba490c021008101be31d806e9233089c12b828a921f0e841948cb280df30c466b8679092201ba2b0c5610ada1a62471c0b303222b6246eccfd0d69235e25d8da4910b1c4c41ec5df2299053e07983bb0bc646340a7483794de29345119391100b1f441e746c98b3e2a2235ec853102e1a2e3128e3a8cd30ee4054465f8faa0cbc19685d305e2270232dc6750cb6217ca07465b8cea070e30b81c28c6f1bbc6b645bd949a297c21589308b3719d428dcddf15d5143e2028e4089b720d441b81d086e33af43658237045e458c171c53900f10ae69a782f082ef06ac0d4836a82a729f49af8a9a8093317453c40218fb2012432f817700420ae4551815326d1056e1c78a0682a7008457e84da8043012432f817705c6056c01080490cbe0dc40a993610f0e4aec268c7591b421f02010c0490cbe0b8c01082b906e2054c0ad8675103217dc54f8a7b13d626cc3ee8a5d149638343c3859d06560e44421928f28fa137c54c93b7182a413c34d86e71412043c1288b3b1b02244c7ad4371857201243ee83710f0e0ecc95d4423846e1b1a0adc2b90846012432f8153004217dc3ee815a88471e5c15c87dd06e10b8e024865f05c605de04b879102ee147c3c880490cbe2c9495d860b28ae4ada171c7dd05c5103600b91d085c70124424884f06e20b8c9b08a9e85c70084024884f10920dc42fb865f02a6056e33a8819081a108c51d898f12a2271c72f87f907ea1bb480f88d71ec63d7c87a873d0e7e23ec522815b0fa60ccc1988b3b15c2143c26a86c50922121a0adc90f119622ac3eb86a10d462b841718eff1dbe056ca164423a636108c3e7832b12aa264c4e582aa88470e4421187f907ea10ac46b8b83182a43d41ea83d703f602dc14a4423a6360e4433a881912aa264c4e5923305561bb43e58b3b08460da41b5921104a2043c26a89131c71108e98d83910dda48cc4e5895513260aac3e58b3b0cea206421a84331106244c43b8c3d187e173c3c6927715d6012c1b384c70bce108c94b8c4514223e6c248895688471bb48cb8bb1209910365258a7b13d625d44d98a5d0dda16742158391065640b4827836b04a2093c087810d138238e4489889921c639c420684218a6230c21b8c02115fa331c9558b0b09a2005c009905d122223c4019801f0dda0e442ce82ab0f961f3c59d84230e7e1d144ab88051bfe1164214843508422b0c3ba88f517720dc222cd21108de1e6c73844238dda167415587cb16761f3c1c880490cea40842118429086a10844418775120a1e845dc902f0b01108e88e836922620dac127810f021a3ad2210c04925760a8469242ab9eae0aaa1fcc23316510aae37683911ebe0aaa1b8ce71094d0aae87a859d110e0aac4e887d309aa1e3a18fc1e308e90bde7428f20848b0c441228e6108e90ae630880488557167459086a10d4635540418ba8852716741c591951e4e37cc6a082f115cd096e387859680931f640244255a5661082106ce3301b9026e8788a3e8093008404d80490419044e92185b28093026c024825502261e440bbc51f12321cec12d80190555044e3ee81770226026c010825502a617dca0c829311c628ec1c88c3109221b1479786c90e7a29643768bc285272a4452e8a4b13720a4a0bbc7dd0042044c04d8049103217dc0bb41f18ef6362a0bbd41903e250640bb829307221af2149c59d16d21af46618d4105e20cac2158b83285240b41b58251049e2b0c08688ad18b63ad20f8ca4315161b9c2de41778b3a29544aa89931396297451d915714ae0694373869b0b6a30c42518fdd1a8207c40bb84331586220c5728bb11d1641342cd41f1857227520bbc59d12aa264c4e58a5d1476295c1c885b51bb630c2089c2550136044c3c8851f17461f7428d414384163c4a089c7dd04aa4b0c04d80210092044c3ba815302861d6c75589cd0d8a029c2488fd5095e1ce414981a5186228fc5578d3906e1050e12a92c302262aa402480210136050c66181530eea20642fb81771486271c5238a3b20ba29146a08f5921fa069434d8a3d047e1b6c26381f1085a171c1238a0f05ee0e0c18f91c685ef1d0c2ce8df30d3639c46a08b6912e640b4a258ec5185907c612a859d05ee290c5228df3034a291c4e38b6919862b0c4498883118e2ec40f883a507f107c60108a0f04a6108c0f88b5b01190fe6188845d08ee1d0c0ef8ae485ef314c4d0417790062da42de81770b3a0bc41c8883c82ef167417889cb14ae350473890fd0c6e2b1c197915c828700843ba895d13a6266c5288a3f14ea1a6c72541138136) (ReplayFast.packedGroup 6 0x353423e89d09843117c8ef80210c9a2762092c92b27aa0e441fd846f060611c40d6845f23be00844ec859f0b6a06340e980c9002a005c0098911007a23c40198dc300d61f2c3e7836906d6353405781251fce051412783b71e1234841a38eb5041615542ac82890dc61b6a24bc3c912564f541c8845f23be00844ec859f0b6a032400a801700262bdc4b183fb122223c40198191092e30843e7836906d606dc0578251049e193475a4c2188be477c01089d90b3e24ac9ea83910b6a064457b83fb002e0054009891111e200cc610864d0495125e1f683fb055a100415b8f0908ea49a47f381e11a263872125c59f0b66125c2948601208a02c40d988af115a21ac56189d104960da2610c5b5032216cc48888f10066019c5f580991f6a2c043eb81ff09022b8257bc45f23be00844ec859f002e0054009891111e21fdc81a85b321ea3264403880b057e14c45f588ab11f6411423e855287f710a422f91df0042005c00a80131962258c61083fb1e12004c57b8b6c9843117c8ef8015002e004c6588963004227642d2842912564f5448888f100663a4449492e3086610d475f87cb16723b0400f8e6d1842212470e8cd720ea18ec58284d519821b72610c45f23be005400980171d82007c73692e316b6117c8ef802113b224ac9ea8017002a004c48888f11c3a19b466b863b10862c146104b5b96b62ab2760c8470f0e210c83f866c9d7f117c8ef92e3002e0054009809912564f541cd802113b2169448888f100661f5c35086a316722b0c604810d28fd3a4622f91df0fba4852658c45f23be0fec22f91df08524b8c219843508be477c01089d90fee169400a80170026244447880331672220c65883ed080e10241f28beb02a23a3e300852b100d32c622f91df12ef008466789d888bf005c00a80131b8601ac75f8b0b0fea117c214843712ee0e041d58e9092bf169432785fb1962173a22fcebf1616005400b80131b2a4cec75f8b0b201e2064760845f1d1e257c70e8f0912924aea760cec1125620643ef4ec19d7e2c2c6e1806b07020eac8664ebf9032005c00a80131d82007c75f843112521e543bb8e7f0c9e38bc4914ec192be387400b801500263afc719c4311c653afe4af8e1d0c223a3e83c89d892bf3b040098015002e1fec4918e8f10323afc99f895f1d8b1dd47218b089d833afc00b80150026370c0358b95104e25dc21483810762310c7f34ebf9d1e206c75f495f96161fd44af8ebf90422dca4afc7f5002e00540098b9512ee257c748cbdf1e113a3e32293d70c8a39fe40c8017002a004c99f882310561fec2149431124539d62ca871d0a0939b649586ed27a9384e59c86ed0b4a2f8c2678c570ca238aa495c0150026005c70987d923be10dc7368e1d002a004c00b892b003e1ddc4128ff70fea1ff44918963273224a2739c36d06de0cbc196921a9cdb1f6400a8013002e24ac00f91df0eee477c3228823002e005400987f50ff6258c4918e618c2e03e2709c7db12ed24ae00a80170026010c01e892b1266392c70e87db20ba384c3ec91df1cc2248c30b8c331615398600b8015002624ac499803d0086392c70e87d923be1f6c5e4905c9c27005400b8013008600f449589331c9638743ed905d01f21f644ec8bc923bd37d60838df492571f6c00b8015002600f47308e731fce178c709892b01f639b2709c4cf0fb641743ec91df229609241c68e129ce71f6c82e8e7316563bca739c7d923be39843ed905d002e005400981071ce6258c30b811b13b139ce38d87d923be39843ed905d1866387442b85db0fe60ee49384e6d877a07aa730ce610fb2477a730c0f921aa2762726c20b18e52ece3868bb29c97179438c8fd681df03bc0f3814695fb165427f41d78c42075a487c7fb0c9e31420ebcafd0122023404784bb003e387448888f10066185c68a862913b20ab49bf8771226e18ec37187130d9617849ea820b046e3f9c784867b261619e40eb857d121e335c6ea8beb09aa3d4c570434f802e004c00a897713b21fec6e1806b20f2208c2148775070239043bb840d0ea61ccc4b585231e5e1b2c03a871102fe08e41a783e49c9319d41e491df1c3a276465b8b5905d618fc3fd8013002a005c48880331d2a19ec0d58ac3115a1fec08d85a5030e17fa660c6790cf63304561857d115a23ac0c38e458a1a17f2721c073054245da720c75f227538ce83f89289c5f10a469282a11f0210a403a938293d318e4873495f8fea370c0358b7308520e041d6895e8f7b1dd41d942038bc6013c6a483bd03d6025404990ab0f7a27a4101828e96ff19d45bf4e2b821a2c0c37086df0ef639b2706c1a30c6938266598e19150d379606b85b4928f150c1ad92b30b8618ba242cdbb128e378c24292509bc342ac04a855f03d31a640ce81e892b700440d1895a9bb700440d186cb12b7150c245895b00f1373e00886ca991b275c01089ee93731fdc2cf8ccf100e16cc15f81910a622fac4398065114223e448e8dcf191a03741a089b90fad323600380b31919373e2cf85b30a6212843a64db78fee001c05894671f26154e2a9850c9b431fdc6d04daf8c8a18ec6d0ca4d00422902671cce3149930a63fa8c289937293452f832b1935362e03986329b0f2a9c31f8a8696ff2dfc504459b951216942cd4d6d948628049db8a5496ff2dfc5254c9b998a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e402088a9022201c44998497808e4e8a22fc7d312564f5400f91df002e004c00a806b1de61bd45b98e1d16a21034021803d0dbe117c4c09079099e248c499804100e1117e49593d50fa601ac77986f5003e477c36f8017002600545b98e1d16a21034021803d20f2133c4918933008210762ca8ea30a01075e49593d500d63bcc1d286f5003e477c124843706de31243e787d3172a173436f4125973a1e042aa86e081331f4c193832910d625fc44987830db901c62ec8fd6803f00844ec85a5002e0054009892b27aa01c4496869b0042276400f8b0b0fee1f5c40c806b1de623c401980991dee2dd4971869b0dea0e4c1248b1b065e0cb41328b8b0aae11ec3b987848133005c00a801312564f54038892d0d3600844ec801f16161fdc3eb80991e1201ac77983610dea244447880330416083c092898125c60d7c62591aa824b1fdc81a91970b66126c35888e31019007e00b8015002601c4496892b27aa01ac77986f5003e3c241cf809904360d1c97182491f6a118c135401f883a007c3ee892b00d63bcc0098017002a41744c88929082a402c8d580c90b6a260200fc017002a004c038892d00d63bcc49593d500421bd4021803d0416501c11d8ef700ee106c24885231856205c00f8723109238742cc85010e6e24cc3ba8cf280e300844ec806b1de624ac9ea86f5002e005400981251302167c0eb896300e24b8c1c982490b6a032422f84152016082c13583111976103222fc015002e004c0928981004227642cf806b0b6612440eb89630eb610f4365852300ee08e221ec75b1e5507fe4248b5a80e3005400b801300e2005c0098015125201ac4c88ef283af005400b801321fe005400b8013024a260401089d912564f540358ef30dea333c81a81910fee201c15f88f11222167c2d985311116246c5f588fb1156221c47b86a507924b8c822847d094e1d34617850c824b049458581ff087a075a21fc77b198110f6971835f00d624ac4bb83ed087a101410591ab1e1110f6204806b1de6092449593d507261bd42e5802113b2005c00a8013122223c4019826b04da0c44182846308da1034962884f0fa6387458d86df18d21a042ab910d09ce35620ffc017002a004c038801700260054494892b27aa00844ec87f700d63bcc48888f100660e4c1248ddd087a10fc1958b3927e6366a0ebc92b27aa0494585802113b21fdc0358ef30dea005c00a8013122223c401992e3072609240eb801f0b4a0fec3ba877b03fe10a4962836f0fa60cb419791a31dc90fee12483930dea1b743e9836d06d206d435086e11e9e3324083810d13822b847b68d1883ff210c72091730cd9075e01080170ea61e1c39a87330a4614d48fd41259bae005c009801503ae24cc01089d9109232f470e406b88be477c97181ff12564f541fd8fb5049e094467a845f23be005c00a801300d63dd409289810042276448888f120de04344e08cd720b638744b188491bad07fe00a8017002604944c0806b1eea117c8ef802113b23c2411a81ff20ba32fc7f385a5020e315c5be893283ff117c3ee91de80d7117c8ef892b27aa005c00a801300d60e44038406b88be477c01089d900d62c2c0ff8c6884971f5c373898483ff0fec49593d500d62c2c22f91df004227643fb90f50026005400b905b04c2244447880330e92432439f888717d61b9c97181ff065a32220ffc69b10d2230410f8e590d6e1f5c1978ae108f611f436f86db0bf609442ac878480d70054009801708be477c09289810042276468a86211c3a01ac7848231083632fc99e8fe720aa4172035c015002e004c09289811a2a24ac9ea845f23be0fec01089d900d607fc408824b12521ffc85a424b88be477c00b80150026008409289810c52148ca368d1483ff01ac00b8015002604945d1898080d7117c8ef8017002a004c04c892b27aa0e6c19b8125130218843158e1d03fe1a941fd803d1b8601ac1f6823d12ce0d246c6828901923f9c953872083ff005400b8013024a260422f91df0d4a00844ec803d00d6211c3b58bd9047a345431082cd1c3a0a2438e8cbd1265049622f91df002e00540098071002e004c00a824b12520cac22f91df004227643ff892b27aa0e44092859f07f6244447880330fae16cc94c85ff0bf612046ee85090a5207fc34d815f1eea0ab43ad9162849724ac9ea8391024a117c8ef802113b2167c1308017002a004c47880330792092c3e78099065e0cb42da80c90b66125c2ff85fb125a062423e84a113a221b457088af114221dc0b080dd009a07540d781328497005c1258f09024a117c8ef802113b2167c00a80130b6a032424b892d15ee258c20a926915d63f9a57bc59f0fee404224bcf0908be477c01089d9046a402c1ad8c751615092e092845f23be00844ec859f07f6005400b8013122223c45808fb504a22dda092c45f23be005c00a801300e2005400b801308be477c01089d90b3e24ac9ea83fb122223c41c885b50b66049449487ff184e0cac6ee81b7015e1f5c240864d158d049649593d50722117c8ef802113b2167c2da80c9002a005c0098af712c60fec1e4849708e211bc0c681ad024a092c64a830f18e61034784841523fa49a470e81e11fcd092e22f91df004227642cf892b27aa16cc1c883fb002e0054009891111e200cc610824b17d6221c4558883208a) (ReplayFast.packedGroup 6 0x66607c862d006a211442881990572291c6718a40857303e401a862d10a221146ef82b9151210dc20e42b9879203e401a862d10a2211462e819918621244a3b8b0116d2377c409881101ee17bc3fd89ef154224042008b330bfa054461082b902c222c443985251be618bc54d807315fd2cce294847d17d623ec2868afb8aee3c62480c9ef136e0e142da8323022631cc54d820b0e2a3aaa2f7d477160230c419187d71f2617ec24084f58a52481433c81610a9624020cccddf14fe3edc5218b95152500d607c8c890fb631746a3819914862bec6a480348333351c07c862d01ee3224599871b0fb6066465880f90c5a03dc27a89f51bea51aa27ac0f90c5a3f844ff8bc909ea525c2f787550f0e205c3df8591236506666a380f919121f6c6a487d9033245ac5e48c3f14c5351e07c8c8918ba1f6c51f8d471a924ca26a3caeb13f932c65208a251fa227da599cd47196203e431680f7166635243ed89f717d22892599cd471962322461f8b329a8f32c464480f91a8e352401a8c3f14c62f243ec8a6e98ff521c63f8c2c9a8f322407c862d01ee317457d8aeb13ea27fc5e487d909e931fe39e8c7f02253326544859f2579330622a8453002532c607c8c89196229dc5308a7119a629ca658cd490fb627f451f8c5d15d532263ec8c7498fb2a4c65c8aa098eb03e46ef4c6d8c3203e2617cd47167d308615483e888871e0c2218824974f1a847274abf89762e9a260c4c1157e02325eccebd16fb1b1c3628237097a01e25bbc2d30475023e0478a80815718fc0554b53900e2a9a585ca650c7e29ba57bc6bb12d12b666d188088123378c411408f8df22a0a046c08d0122023c00949d18c9e32724c2c391149926060a9921e92ef1d5c2c987be92c7193c543493995864e7457249339546439c552492d9506281465a8a8c925729d437c8a76925309cc7884923948e493450e49118bce013c73a48f187561ec468a48a98e2e0dea3f8c82305d6209a3f7c71717311f9655683af8c4e2d7a1bad2d101e24df48b9434f8eb61b142a18b52862b29a45028d49143906063138d708223044468a80771f8a16640c0835525e20b4c02888170fc642aa0c0cd1500ee166484287eb215504460c08d1501d60c54088822b06aa1d8c3f38816862b06040798fc5095a136468a831506aa4bc41698051102e1f8c2814315895a421428187ef1ae106067e280f706ae0d6c30b85c5210a345431584ad231608ac3f781111b9202540c0936281ef10541a78853108a214407b801900360dd4454831501d60d5c44883af210a1fbc3f880770b8a3d1c26081751b921dce04b8460862b0dd44548429069e0c54428884510a6075c3b9441d9056107441347738fb61dca1bac0f700360d3c428884510a6075c20a837511e2014448893fb07ca1d6c3ed87e30fca118436280951b922f4a488c34f082a03dc06190ee91e303dc20a8c6d046e345218ac0f7003600641a78845062922a607b8019082a2db40618d3b11211dce6ef8c5d15b213ec3b98a71147e34f408d47738ee641e452047739bea117e83c89fe883b1fec3bb8a8281ef0d3c0eb8415102239848cd80f704ab0a8468a40f784aa081416280f7034243ba07bc0f700f20d5c44885430fde1b121a7c41d1cc20d3a20ec415008200646b8840d80e624e21a7c415102e151c020919b0592345403c82550342081444841d7882a0eec7a4835506ae03e407680e500d60b1403c81d70a8e205a0ebc41507760d5c0768f4901f203940358355040a0b1442287db03ae024c568811100f20254428851718f9075e0bf93fb24190446048808f011a24aa035c41500d501c66168a7080d746dc84f4041882a2cf201ec73f18d100ce31f8f1c802b3d7c5724013802e0054009801f23be00f4218892900662b5c49180410c8a387403589631c661e54717406b802e004c00a803d0852007c8ef8431125200cc02086451c3a2b5c491860f259e4332020c033003e477c4118e7f0fea2c2a019c017002600540eb803d003e477c2188929087210ec48880330f0220743bb882115861034475804113b20d3c4968e491c3a38cc4af939d1615010600b8013002a00f4214801f23be10c449487750eee10341d98d25241601d49939086807b005400b8013003e477c01e87fd12521fec49187f512c6010470e86451d8a20aa021c7bb0b65010600f8013002a005c8ef803d0ff6248c3fa861112c500f600b8013002a24ac00f91df008600f45a8882516e6103470e811120f2248c020806b0da6133c590893300e22602035c01f1256004c00a801723be2d44413882516f22dcc0889079124601043c18911006619645618e1d081a010c01e88f100d624cc2ca8071215626042f38b2120a63f9c35186a102023022035c01f23be24ac9ea806b1de61bd4412878316f2005c00a8013006624444138b5116e6196444488bb20f2248c4418e1d11e2125c20e860d130110761d2902d1ee2078c5f5830b08e9044600a801700261dcc4c0892b27aa01ac77986f5003e477c412845f0db2075c5b98e1d0f062d442068b79104e010c488803d006641e432c90531246222405c80411152044424b841d12651dce49593d500d63bcc37a801f23be209422f86d90faa005c009801503ae2dcc70e8783104e2d442068b790086244401e803320f219642e989231112)) (q (ReplayFast.packedGroup 6 0x2dc2035c1a11a2a185c07582c500d506fe33a863b037e488a260c39307f6460c8a5810f0fa21f4c9f888991ac6224a0a7c7d91542053c07c8a83294a41e20a7c14f14661304541899780422a848078617153d130675887db1fee291a0f6c7fb1fb5075e54f87f722a206fe0108a82829f178c07885c503ae1f6c090814f01e20eec65f8f49132e08c404684b1034601e20a7c5e30032006c5d49451046a150c260412181e20eec02a814f024226c425e8f4927620d62090c1ed0776178c63c81bf17520482762c0f1248d2666191869b070e1bac729431595424e3483c41d78fb21f6c9c681d71542403c51983bb13320c5462fd079150526660eb87db15424e3440185eb0fe6217483c8a83108b183407c4315933203e20ebca9f09c2048c0eb8a33108a352418a87db1da6291c1248c5f1d631f645504c5fa79e28ca422ceb101f22a0c42288531542488c3fd8c5e83af075c7628a59108a214c90e8aa09d8b075c6a487db1c2d3ac63ed8eb11a92385c75fd1ad17453ac64228aa1271a41e430b8a829d2303c47f94e27877203c493493bb06b12dfe5bf8a909b5f10dc51c4b479b5e290a55eca931446389c537499787722af24accd150ee241ca440ca391d962d1a428c509184504e609c8a0a8fd31d1c7fc476b8f221e4c009439d82d60faa0c9c20b1d5500d63ed87e9006a1c6c0c9871900aa0e744d889971d2239843ec8dfd0c9e3bca1cec39d10a21dac3f4c7e9006a1c6438d819314ea298450a8d23147d0e763f480350e3622047488a15147e27f45159249073a0c8c69e836c9103220401a871b12b23afa585ca3b135228924acc0350e323b1438d8959142632144f94959806a1c64447824912b228a49ca89fa92b3348c440c0350e321c6c0c98a1b14ce29145958a028fd31f6473080350e323bfc53187e913f622045328b0b1885220601a871b0e323bfc0c988808fd300d438c8eff0e36064c3f48881a0fe47f475847e9824600d438c8e611dfe298c53787fb0326299c4e7871b1426256476286e30f2e2994585913f0fd228a410d85b31da23a2c25188810b063c62440c397120e2434572888106164ff2781cb7314fd3bfe77f8e6123fa377c61f4eff8fb6398401a871b0326265c7798ddf20fe193c6fe4ef3942e2904544906114593b6e3aa87349d8b1f6c01a87190e3639841e7c7d10b4a298c50b83cf14813b062d28a4098ff16945444997806a1c6438d89971d224ef44cb8e91006a1c6c0c991e5132e3a4401a871b18fe3afe5128a0f135228ea63fc0350e3639844cb8e91099e1a6c8a58a17142228342d287ff1fb5265e01a8e610e3231749948851006a1c647308c5d0e361b8c0c98ebf132e299c5148a13139e28f419183871d0a31fa75fc0350e32064c89193889bfb28e454d8dfd14bd3ac65338a29149e26a45094e9190a246ba01ac755006939d62188a528d9341e4516468d818e023208cca5f064a28e201fc119007d0b363648a7c838725ac39c40358fb2214440b8193038601dc312861b0c5214fc62e87bf006a0bcc166811115364a1c53e42cd8fb61f6407b8cc50eea186c3128ddf1ce900d642881a305e600d420f41c38fb61f6442888170346064c03c8e3b23660b34662888f0f921f043ba81c30c4218443468c5d0fe602a46f1882d1be239fe3278a80838721443e087750fb61f646629331038618bc6ef85df0fe602a473acde31059064e3868851069d030e20a900b07d2030c0c9806a9a4f1c3c6934e6d8d461f5c0fe86de9c9f10b421783f123a91576731855d128d39261908e430ace25aa498c931102d38ce42986bd1c5f344c16a81809bdf37bc3228e1d804228e26fac8531d61377631d8c3e9b9303b47814b27803a2c9a6e1c31d0f8535663878eaa8d171a2c42483ae86e303b41d68356801b01043ad8b3d001a068c1b84d478eea45da1d7c3af102d03a6074808c9a7f1dc421146658cc61992671c70919e533262b6866c969b2d341aa46658cca004a658c5db10ae525a644c96b0ace1cd2070c133026a02bc070478b8f121e2c0094c7598461b2a599c6e50ef242f43d04015a26243d400a4773812a1dca57fccfb14712796604849915c9196e38e89288b7b1e1c3aa878b0f12004c00885bd0e5a071c1f4845a8b7b10a43ba844f0b7a196c2278db30eea10a44128a5e8cb7113c214873d0eea407c2decaa724a22094553453d8e6a159c39c451b8e6a1cec29d85228573113482c41ed8bc60eec078814a83d72f7c51c41118e3e044451c89e503da29f43ed85df292e214429e851b009e07ac04a82b88a3707b453e85df0e3e044451c949710a21f6c52689e51526282c28d865b0b7914f608880a88a37166c54941ed8cd216bc07c85af1a561c7c0888a3913ca377c0f641118e3e0ee40888d490fb61fcc5058a4d0bbe179469580f90a35044642988510a7a29f43ed85df1026044229ec8530b5e31d44298a9301ee297c78285af01f237e42ce804f0fb644645268bf5153507b62d780f90e3e28e44f28aff1a92214465685eb009e1c7c91d8d3f003607b404a84df0a792bfe2d78cc893cb214c2f29496856b1b94a398743056906663458180806b03e43168035108a214407b8199145a240651c8ecb15ad17be1f483e3038e118215cc9e5215506663ed80f90c5a00d4422819914e629c451f8bc914f9) (ReplayFast.packedGroup 6 0x295c59e8fd7058e0b443c887391bb6148a1c2c62114a23e7c52f88491fbe29646be8a270fba28ec1c287cf0f9625544e589930dce3a140c08fd707da1dd43c9879112820d248ab821501a61b6c8ba8dff034a2e0c44184d315c10bde17b87dd1f3e297a17bc6751f5e212417b4faf9f5e297a17bc73d0eb6295c3e58fe714b61b9c51d83910eaa29643598ad515a206144e589931afa289c806821d05ee297c599906f220614b43d087751fad0bde52c87cf0f96272c4c98fb305ee29427f3c7d914be21146f14fd78042368c7eb8a5c9fbf1e1c7ebc6271a2641f40c04fc98f9a37ca7e2c7cf1d093ece6f1861724a13ebe52a8fa9a4a23e7e3088de29f37156417088828107167c3fb85ff0bf636dc0b080830a193e5e1198d129f1b03243464f83986214c467d4f7f8c1a294a573d39d22022b9a7bec743080208747dd8ad49a3710ec68d4f778efe504a7bac29704013db632594449ed333ec35f802114bd26e64dc90349ecf0ca4069834a99df1f343e887d519dd3a6674c86b50d6608544f246fd8dfa0c445fd90311b56220c5c18d029e8f3b1c2534f37952215fc54f445989e61162122c38d04893caea0f944a9c57043c71542e59d0e0b9215ac063056905562d381549ce720648654dbf903236fa62dc81927d531063e993f096671a6c59948e3804a238a17ac02105e9166e619859a8a1f0e5c28746e586be316a221c7fd088507c69748fa083071b94a3940eb8dca07c2046c0eb011905be0b7808c82eb05d404640e381c60232073c0e701190396072808c82f705ec04640ad815a023200dc01b030505fe00d817e823b006c08e4019803205fa1d1c3a31ff926ce50891f114b124b68ad8aa722f61a5c41248d78b3e3da221fc59f0a5a16ca1cac8d70eb62bfc551843f14123ac454385a50ea62a7c3768ebd0e7a2ce44968a4b072a2bac08386510ba6282408389eb136625d40c286231ce629ec36c8d98925b1d6c3a98a9f1d622a1c48787dd154d235e3ad843f14123ac454385a50ea62a446c3892d15d6407221fcc410eb62bfc5518f2b1d62361c5488753150e169454f86ed13d626cc4ba8ebd030a1cf45e48cd7167241d47ad82f109aa457c21f85e111ad10fe5488a8719ae135459c85a513d626cc53d843f1b3131063ad8a4b1e561d4c3ad8eb11b0e1f746204f2b8eb63ac45438aff15461d4c3af8ebd03ce061439e9173153e243c553901d0dda2ce453d8675024616944f589b312ea0e447938d990ef6224c441887b116a078c7958f3720a61b647394f37967204342e68e2b00121a8436f836708e211d415b8eb49e570e443768a7b024627ac4ba8c3d187e3d6c2e780fd0096179c2638b05188a28840278f9b1efe051a793c6511dff043c61e4aff9d621d6c3a9873d02d21f6477f915b15962bfa790ca7b0fee29c26c3ca870c762a42496cd8718811d7678887150ebe1d6c3a9875d0bc60ef43ec917310ba1fca3aecebd0c461f6c788883d02d23ac43ad87530e7a24b4790875d14c632e44ff475d8b4a18ec3ae4f2194fe3edc5178acb152120f638a883c9e2f208c78e927a9e2b053c5024f13819240d2788c7db1de53c168ad88249de71d4c3ec875b02d23ac439e8ef31e0a3c4434bc697154d3c468ad8f1103d536be6d78a249e231ddc21b8389141d3c163a9875b02d21f647798eb122b61cf449a8b5115fe288c52690db0a1d3bce54f923f1541388e54881e1141127ee5f18a628fdb2644520475da65a17445f1810713f505a63ec81688d871e4c33246bf9b46201a0b4c7db1de648e43ae8e2300a2424c758875f1d7a1d6c3a981690c4631743f68429198e0f94153863102d6004c94586c30d7e3c149c88c630c9e456c9f54f058bca162428347eda2b618b45a88a4d1446282c08382491b5a0dba316cc5f154115063788d0282d31d7477990931d7a05a40cb83e482d33bcc3ae8e230eb6424c782875324720144758915b1d7a10a43b985411e220a9c3978461039605a4046862d2516425407987ed0fd6317492790ab272118b63ad8eb10d861afc24784dd107a18b2788c75d1de6424c7e78ebc9e0b0aa41178d3524ae17ba77fca9f154e243c5434ef3a4721f6c3ad8eb122b61d4c6628ead18be3b4e3bb93489d6349143ad802101161db43a98eb1153e3ea45534eb180421d6c045876d18ed3936553917b10492e6e1c88a4682e305c40464ac99d4e03a41ab476da2fe36cc52e42fd9c7229ea045c75f01160a0e8c780f881171d7c95d808b05061cf4407873d004233ec9ee40c7994e4774592408b85061d6c3a982fd1d7a1d7c54f8a911546022c8c78a7a811726cc0108aa7146e25d431c81850116031c525838b21720c8c33d867902ee1db2063c17301160fb46108639018d022e31c817301162e6c52580c79c9a068461e8c31162e03f42488a6d018e2b225cdc9eb136600845538975030a2e6a726c1730572004c0d18d7497370e6c21b832318e642e47da8b9b08e234840f981d91d35022e65382a923ba073c39d856527b6022c92a8e4d14950bf675e817305fa068c61042fd9d7a05cc5ab875f0eb63ac4046801103420bf2141cebd02e61d7c141872f0c163af40b9875d21264fec6ba8ed300250a0e14194529da7008481c875d1d7a424c96781a106ae0dcc3b94eb18a3e182c0cb817b00f2144c0464ba98b3a))) (q (q (ReplayFast.packedGroup 6 0x175e2eb81411542215c05486051472201454d870d292d201696e8a7c8d7b43b4526460582822a8442b87db015229bc51186f70b12133c50592d10e1a32022ebc0a914de288c2f48a0b0fb6162652688052899143e3ed8836828302a43ed8a6f099e2934511870913de25e44db914b0fa60e341248c41160e10d42198c15112502a60548853028221148ad41418a0602a442b88530a1e28e454d8aa715421cfc5ba820b10120fb474440a981521c6455085031536050451c8199154e1f6c7568b7504161fac84a861f15422a6c2b4c0f9154e1cfc8ad8b528ac7071c00c455f95de30820a0c0a90e32140c19b850f1cc241f424287db0281143e5118aa11536253c55345038e263c44362884b092203e453e82cd0b65137e39a87390ace148a0b4c7d91bf2456c17b88531d7d05066fc88811bf902a609e85e50fb21fcc0b487db02822ab435e84851c2e02a43fe89bd175d050642285e50fb605a40a085890b1e1fcc09e87d909be3ab40549093210a42243ca90a90e6625ac28144df827a1f643ed84df271a317a26fc7770fb2456c3ed840d95ae318c41243b58c9e439a0b4c13d02d217943f983b525a21cf43ec80a91e22103449a8d972519103683e8ed909090b261f1844f089a004a0b4c051028216242c785e5027a0efc3ed81690a06137c2468f11003a004439e87d9081a2ddc03c835b05924264310899d19aa121480f929282d300442c7850f02d206042618ba10e49143e008801d095e12b42068b7721320d6a0a0c5e51bc204f40a785e50fe60ed496881410fb2157c49a8aff1b9a4a3491287f5159a10dc2878a1a8abf38bc0a0c5e50fe605042af8699033a01e430285050ad2158c2b5899c8abf17943f9855f210a472c09e85e50fe61f642eb8aad0c2202a46f18485110326f444045d7827a1f642f286390fe64fb4054455f8bca157a0a0c5e50fe604f43ec85430a0e014484291cb02821a643128639126a39cc054455f8abe15a62f290aa827b1c6442b85950ad204f403b854505e504f62b4813d0bca1c6442b87f321e20ed49688595006a1f6407c8e0d0c6a01cc0f382f30d321d4c8ad84c3178e00742eb80971b0a1dcc5e24bc78c7219cc0498d7523b637f43ba87aa905b01dc2a382f28ad33ce442b85950bca1c643f990f11cae050434c85690c7204f41da92d1006a1f6407c80a922b619cc04981cf0392476c3ba87ab178e1d5c84347ab998a20b209ed0f10bca1c6442b87f30b2a1eac2e2813d1cad1eae42b871921e217943f985950fb212b425b8fd51c96050430691730d321eac87fc097012619ca3d5d1db0ac2148ca3887ab05861ce27eacfd5012e15ac8ed50f18b2a215c38c85e51bc301446f04bc78b2a215c5e38bc50f91428640c835f214228b2877c0f922b543b619187d6a1b704140808ac4a1af23d425350cd81ca1a32865c0fd02a21a324b9c9730d6d31f663e8a6ea18f126c35b40e981d21a324cbc99701f1431607a8b3e96cb0d6411b8b6506ad42f63268651112542e63fd91baa16b185496750af9a2a106c68a8237215e0d6a859c4b50d9542be68a82370c562d7c2e186caa14f256468a8617102208dc4a3c9470d95386e31d8e1b20e91dbe3a18ad4810f01dc3b78086a14336bc83c508f8ff6220640c8880994b2a9c54d8153194941f64298b5a910322045124baf975e289269bc77b1a6d0df617f837ca0f7298c51e90738ffe4b9282fd3b713fd41764ff80d914e141661248c3aa09f215c2ed87f2a0831bac507503d8e3216542f287c90fe609fe13f8de09d23169432881050ba124661db8e908913013c48c85950bce3604283848901ca04540a550298dbe0ba436d4fff875a3d227fec0e702953fe631d880b057e16942e88cf70cf63c6c3eb85ff035202e45f583d123d13fa62ca90c69fcf16943eb4dc189223702205c65908153f963328842980f19e433d852f180d3b563bc87991daa0dda7ebc1a702c13e7e5ce878120e13e1e3c08b4a9eff195421d88269e171a6c3eb8b75067e202276bcc2d0b662c047f24ed383aa11d275dc64b1f0d264e429834e909b2c1c3e98b1a890b1f6c24280f914a61f6452f8cc520f1212e3898b98890b1f6c3ec884d144e12144258a11147622145278121165627e2426c84b142228ec1248a3b198a3ed2425c7db10960ee451383bd147627e48318ed690971f6c4c9884d006a212c42b9294909b264c3ed8a591d76295417b884d1da6297a75dc7db14761f6452f8f9f1d75264e24287db14761c543f987d90bb6178c52f8ebb14a912163ec8484931f263c5d144859326295424287db14be331483c8f7e8cbf197c1b6499394be264c01a83851e15264e9208a5d1326294c30b84849d7727e45aad16d1779264e9208a5d1326295431084849327297c3fd863f29311216a3280f914a61f6452f8de314ae29441af89551396264c7eb8ebb006a297440390f5244e1d245728127090a4d2432a8b549d770d7c75d4fd786be167c34d94749f67193c61f4f9f9f3e3b5a7d7ccbd149d3e7e7d98a551f5e3e7c5294fb381f6296417b87d914be1ddc3ed93489f5f008407c8faf0c2e4b4a7d7ce2701f11b5e3e986d706d93e7e6f1863f1e2d33be10a8cef1f55247e2ca84d38e3a247a17bc2f7070b29743b680211b450bde7cf8a5f22ca3e7c52f884900420bdc6898625070a) (ReplayFast.packedGroup 6 0x3e44ab8aa48fc302a4511839f15491a4e1c180210fc22e6411b8235161202a44908999157600443494b9997320d723f0c0210fc22a9491c80a88fc306843f08ba1046e01e42a3854312421b125d0c38306aa2e6600880c496cb0e9c5054abb9332424c008917d018926661c1835692af008419b93408ee32c243b8913d004218440628db91a7e0b4417a92be86f735d497942cd88fa14320dec1bd06f629bc166899915362d9455d84bb14fa255c5a94abb95362aec5534b6595362a9c2488abb98d22a244908eb10d89266655081bd06f629bc1668aa7154a2a4c37c901f18d2297c5448cdf190623747e9880f0f9a082c51c83ed0812266453e93570b69266624889ef12f226dc55d835514160d6c1c181e11886032434090e3025e14b48c781b700ee33849d442cd86f606f45508aa70e7e2a6c3a387450e7a29bc4cc82cd12421b14248921e859b29f455389ef12f22a248ad82cd101616cc1fa840917d6221c81a88ab11ee411423e84a693332a9c39f8a9b0e8e1d1439e8aa5152627bc4bc89b709761fbc5cc86cb14461b8c490820b074a0c44544915b101610241358ed5048e3f042bb8dd50c82301a1bdc1bd154a2a845498b6515360dec39e899914722ebc0628ba0975f2a4c3828235144633cc55387470e8a2a4c4f78979136e3b524cccaa5154e26641058c5493332a9c20280c513310dee5b28a9b154a06f45538c6915120dec51c9341080a2b2c68b820b157b3ac4062437b96ca2a6c55281bd15421c142708abd154e31a4544892106f613846084b65954a06f4550870509c22a9c352873f157a2d940a98baf0f9647fc9a1820b09c228e465f8c1198fa282a5d7c1bd1542320c5534b658e7e337a0decb6510be06f40068a9a837b2d9442f81bd131e29f20dec1bd14be2ebc6fc8a8916ca0cdc5498979136e167c2d9849b0b6a2f1c60887d3066647dc44d863b1e1930563208fcc982306f452f8baf1bf22a242cf8df0978f1a7c8404bafa4022d960de8a5f10be2a9451c92bf268204645b28a7d1bae2a6c30b8df915122e962d28df09743377c58b4b6594be0fbc55285af17e20d2410580d316ca2a6c5bbcb3d069e398c6ed871717a52d9652f8aa51d0e2fc455089ef12f226dc37c8f7d182106f65528aa1037a2a6c42f89ef136e503c75f8a7d059a16cc5bb85b516ca1f3c6be8a39022624dc1f68c6f22d12d9642f940f1d7e0b3453e8aa5037a2a8454d85b517422ddc5b280b31be12e8675f8a7d030a036c6b8841514712dde1c19341074e10541ab8a0b01da24c25b2d40f1d7e0b3454d86f914fa2a4c2d98a89079227bc4bc89b71be616d40648b6507da205c498819718422ddc7be8cef13552dde1f683c9100627bc4bc8a3900ce402c5b682b716ee10a423a92691e3d2d961668a7d0b6a03242d989ef12f226dc5b28a39082a402c40b893104161cf40cb8ad516da1a7c214912b1fc52d967be8113137b1f541938fe30b6506f642f83c9154a2a844f78979136e450c3ad8dd7167a0d3c0068a8914fa0b341f691b30dc628e49a085250a72150c2d98b010b6a1ccc21e8e6301b61dd438b820b037a345c1a3830f064e26ae4398887116221ac23e90448ccf086c383839f0cce1dbc15b9001293d199e33388869333456c4058aa6831f063c0c88134929f288c0548a5f1472492c1cf8b348c5b007426f40f7a1de02a407b8c5101f21f6c31640f781ee245c05480f921de253c4d5896d13c6287454a8a83153e1bac1b0869b0caa194c8cb942f27fd253e07b80a901f21c2673f864f09c62a1a07bc0f70e1124d650293b7148d18b69c6862c81ef1f6c07b484b9d7a1b1a389c58f0972141a07bcf110e261b1c3628237045e24d425c8079095e1dcc07b909302de0f9207bc0f7109524d607c896b26dd212e24287db19324a4a053c0a7012e25aa384c7131e2203e436386c5132a12e425784de81ef1c4c07b80f91d561d6c4ca86c50cbf322439c45039862124433c93a71c7103de38991cd01ee1c4c090ceab0eb6308c362896b097212bc04b80a709bd02a609085030151143e15c844f002502a6090850f0bbe2a6c51180a91472266471e450f944602a451c850f154e00d455083970fb6288c1888a9b0dd628e410d8ffb1499178e3ed869b0d79143e40190ef17bd0e1e01e8a888153288c3ed8a4d071a092409080a905460e1c07b8c3b09090e1e63f83bb0bd60e3454d869b154e456c82c8485070e4a1453e438781e23d242e284b721250a8e1dd80f9231e03c45d28f488153288c3ed8a4d071a092454d812101522a4c4f7897900a2282c08384fb19360e1c55082a30b22424ca1f842906dd0a8e38c80f90bbe395c8558505096e025c3b9856b21262f142f782a3231d0e1e083838d04920e1a27dcddf18fe13ea1c3c0eb0cbd04862878a230fb62934425812114720e1c01a8aa70bc6086c64745e390960e1c54d87db149a048451c8035154e2ecc1058c8e870f02a43ed8a4d1096048451c8a23070e178c5498a6f15421c242bf8249099e266454d8ef3126a354c365493594460c443848d8291032a4c41b8a6e909729bc0548a93106f03e4402ccbd151118162488e628baf0fdc242458981e22d920a0c50d28cd02a651180a914de175c0a087db024216245054141815229bc51181411542175c37b8a3919621c3426787db1901)) (q (ReplayFast.packedGroup 6 0x274a050c5392365027e2d28225138e04cc4df897d00fe01f403d805b127a015c02c873d013e1f3c3e98323065a0d8c19789c30ba6315c26a89cf10e222a4461824b2411027e39e80a10146027c4ef875313c61bb43d3409f8e7a028405186e70d361e9c3eb89e30fee1d544f5409d844a271c121809d013e13ea125c225138e04cc02c824a877b0ef4112c243044a270ca1584f30eba0fbc4f589cb0fba27bc83f89e30dda3e22112c133137e0eac2cd82252855166e4dd8133137e0eac121809d013e04d406483570486166a2c7c3ab16c5090e1c889c70486163c34989da8ad31be42b4458f8b1e0e444e3458f8b1e0e9c4dd458f870608941cd89c2844b04cc4df817d044a032461689d284871f744f7422593a604cc4df807f00fa01ec02d805700b237dc9048243044a491a121c9d3139e1bfc2508f94844b08c411385e7009e48bc0a5807901fa04542c784ab044a13fa0beccbf046245ca099c6bd13ce0e94402817d13d620dc35e89e70dea13cc1fa89cb0eba270c099809f014211d44108429013a09bc36c8e391ab6274c85a89d68267028404e86bd13ce1bd4402817d13d609bc12489c71d52082c09989bb09e61d741f69109138504ce02c805b0d7a279c37a8837100a05f44f58e710fea208c050809d04de090c754879712fa027c49e85e3026602bc2e68ae10db622f448a869b0e9a088c1a28808900b201441b417d82fa270c2cd80a1013a1af44f386f504de09244e38ea90416027c1aa835b075a032409a89ba82fb1af44f386f504c20cdc754817d04161d9435e89e70dea356474b8f94906f1af44f383a513de1af44f386f50142027413782490fba271a402cf8b13c51dc629c87328ebb101427946bd8d7a0e347a246bda8521f6c4e38437129d178e04e809f075204d22cdc3ed09e515a605080a30ee113ee0838132877b10dc4e341219d564f4c69f875b0d8a308c0908d1524f90e1e29c873885db1cd43e084d105da0c7217ac2c71a2505a66af867a8223148419092ba81eb202c40384090e92222a054c0a905ea044455380f5080a05a407c895681eb02a407a8a3907721f6c526838722e61ec41188a5f197e4edc505438781ea02a417a871f0bca28e41dc87f310ae48e454d8aa1022215a217ac0a905ea0e1c91c8a38870f0bd40b4838721de2f7c553438781521c544c980f485eb05a40a98a9b14fa29bc05486e90d360bd438d8aa11e962ee43cc8bda85eb2a6c53786e902d234ac3ed8a4d01ea02a417a80fb1bea329455042f5a71e29ba0b4c0f501520e1c2cd8aa1077a05a417a8853154e1f8c63f85eb1536178c39f84fb147117ae36286c7097a08cc311807885eb0e1c07a81690bb602a43ed82f518fe1fcc38a8a9b0d36178c35e8a388bc72a6c34d838718fe1f6c52680f502d202a43eb832b14be2e5c8b9459b81ea176c05488570e360bd43f943bd870e03d40b4838718fe166c51c8e3d077a1a6c35280f501521f5c1958a5f20fa2e5c392459b8bc60ef227dc0f510a63c2c55343bd95fe2a6a1c3c60d01eb0ef427d8aa1152602a407a8a9b0e2a1d7441e86c514de124466e40f581520e1c0888a6f01ea20121c3c4fb15422a9c07a8386877b02a44ea83bd152617ac07c8a7d09f6377c2cd87f3106e29bc088885c8b3702a438f916a89f7166c07c84fb0b3603e4544803514fa2a9c3cb8979136e27bc09189b88b3700d45538a9301ea220450587db0b362932440c0f5151202a438d8ddf0fb6080c6728a6e900b201454945eb952617ac2ef8a6f197a03d454445eb910217ac4eac0f909f71f6c27d47698ed245ca0a4c1450292179c02a49af94ee1cfc53a4999935e25c45624957999e2a2232fc2910cbd253e3ec89ee8ee31cfc3d346938c8a381a23fc47f1d4119a603b80730c690896263905281eb00840f58a9b01ea2a8405480f9044a389c51c861726862a9a112c02101ea07ac07c86170c1a463c3ed8a9b1542282c5498aa7149a1cfc0548dfb14be2e5c9f340f581f2186433487db231e183401080350152177c5498aa70e3629341018a0b020e0e3c6fd8a5f172e28e45fe84291f9603d42e284ad02f608949c9823f222d19a601081eb15361a6c054918f006a2a9c53786e905ea19a45db83b30eea2ee2334c71b1c4e014c8de42f58cd202a20f5c2f50fb607aa1bdd0b10b6507ae3498021154e0bd40f581bd06f61f346d9949126ea477c227817925e6329c31c8603228e250c53e921f0b6a38e424880c9098e123c346437b80421a4c55381eb037a0bd440583ed26aa52449ba91df089e0dea0f5c0210d262a9c3b8876d12ae00840f5477185ea143e30992bb1c6e0a84303851f0a1e0faa349c6930ee11f860bd83e885eb008434982f50ee22a9a349c02112421f8405442f58d260bd44a780f91332463a4a7c021157606f217ac021015206f495d8eb1018a44f4105823705a20bd44a74693804229343498abd154a275451c84f7231e29f47588bbb018a1b14511820b09221bd4124826b19e216cc3ea846325892af601080a907f203e24eac021066e1e5c40186930bee32342028abd14fa03e44ea8aa4957b0084526861907f22ca4054820b12822a924eaca39154e26dc4ea8c0e95774aec4ccc23315790fe68c7861907f1255e95d823715791f8638a89208d273ac4010869314721f840628233231e) (ReplayFast.packedGroup 6 0xdc72d42e580ae00dc17247e1806e015c74d47b380ae00dc74e47af806e015c75a47ab806e3752005c03700151ea601b886c8eb300dc604471f806e21aa367c03715c1180e01b80571585177e01b80571125175e02b8037110516f601b805710e9165e01b80571111021601b80570109158602b887289a3015c445406580ae01921cec057110d0a8e02b8ae48507015c5f5425d806e2772116c05712fd081e01b88628407015c58141dd80ae2b1a062c845018903e63c58d72818b031410187d901520fe407c88850546185c11682070fb62dfc12e8a0313e6332c64c877503ba121212ec3f9020e1f64054820305461f6c1038dad086e2d5491a836e845b1584414420781f203142ef82030c2e1f6438f83b90fe62174636918f27de34bc5cb92f10462501416383590f662b7c2e18d1c8407398410380f9018a22141fc87d90152080c414885d1a921582101c3f90fb61f6407c80c5110a081c116871f04062dfc1fc87d9015209748318a0084bb0fe43ec8c33015108b638f80a9145e4a341018b5513e9081e07c80c5110a1f6405487db0c2e38841039381251a1fd45668996840f03e48c787d90c2e0fdc24282a118da02a43ed8d2f07660e749e88adf0eea1e2c66a86030c0e09740e2921325e64e4c214868d01ce36545bf40c581f2463c1038eb1018a1f641198237058a08b41688adf0fc2175a103c0f90fb21f6c26885bd0f12137414180770eb2165c36783210e724bac2428c23040e0b1c16187a900aa0fdc4d8835b2136268404647a98e361f243f382868d9f13442de878b0eea39843ec80a90fb61cc4367817907d610a46ca92291b7d1b3e2de877507f21f640548acf090916f626880f9231e1d644ce873521460b0c3e287e30f8507760ee80f889a339843ec84d1105115865aa813889a31f6405486450fb64fb21fcc7db07f2292c01a8a470fb202a4730890f14810fe63ed87d901521fd42688b470f56290476087a90fb6134452186cf148e1f6405483f91a0a35ca1fcc7db0ac21b3c52383f9193212141ce82a905421f6405487f510160fb42028a2501e622421cec7390e7634bc2de839d0f151eae3ed87d9015213445218d050f561f6c3ec80a909a22d1c39a87330a321ebc03c82a11b251ebe30c85608f571f6c2b086cf1d1a291a3d4c5090bf50fe63ed86cf148e15844428a3d0fb202a43d583f90c321bda1fcc7db0ac21b3c5238e79096a2bfc5d9870d0fb213441fc918f07ee265489e82d10fc21212268c4d10fb61b3c52385610c4634ba268c7db0d9e291c42b84d10d2a40f2268c7af0f52158426886c50d8e17ac25e84b5132a211426f44d18fb628f43d786cf148e215c2b08623105a25dc2688078905b1f6c56d8a448f5f1f6c3678a470ac21f643d780a8828f1f6c0a3878a8fd70ecc8b947a98fb61b3c52385610fb202a43d487af8e32183451e87aba1aa29023d4c7db0d9e291c2b086230dee34bc522885706ea413c1dc903d0c3e410451e8079099e516c26846f78e1a2e7c5be46cf8fb61f640548c2914861b3c4228a408d9f1f6448780a88ac31f6405487db01f22904327856121d2291a2b0c7db0fb202a407c8a41147e31742b082f914891a5607d813c8ac31f6c7cc8a3e85f3015c01b87f51da2193c56b87f11efe21d44818e390d36193c3fa86cf09aa465c28685fa83931bdc5dc41c38ada19ca044c8570e1a0efc0a387d903861584339808883871a540ce882d253601e2044c8570e1a0efc0a387f3006a158434c80130f520be436286c7038619a40448bd28387082c3ec80a902460e0c8b982d119aa331c4478485038628845838a4a83870e0c59a90a11a89051e2f4805510ae00d43ec8775012a079444087af0fd6051c34c87a9108a07245d986c5132a070a0e4c0350fb202a47108adb1452403c53641478fbe17a402a81e5015218e433081cf039a07248ad8147167e1eaa3d7c1e510ae17a40a687af0fe522060f288570bd20eec968814d0f5f1ebc0e68698870f089c117919d070e08bc10588070f961fe43fb86b51ed23be454043878e7a0e1a438cee31ca2286a1c3c205070e18b241ed0970a7218b241bc057006e133c2604805882a3f3c49847b9a626296a27ec71d09f91d7671c8a50877b248c54a4385877a0e123a6c0e506ad1af66168a7a8d271fd46d045e38e0a2ffa2cdc7671af115a657782a9280909fe3f9827f0f8d00ee02b87f718d2202c2fd85ff057e14ac0c58f3e806f15a401b803b004226dc2cd89a30c8a17522cdc03700761834829899a8ad3267c2d28f6e85f70cb417d44fb88fa37aa0b8c1710d1913ce17b83bd9b461ffc543424b8f961b6a121ca0318062912112c45507c60f940b5809d15a22c3c39941338f961b72051cdef145d027e37186c51551027615482a102ea05ac28b80788127024c04a82c90bdd01fe39f8a8a80af01fc4eb805713ce03e4306942a80ff015c4f387d90fb627bc7fb89c680fb03cc945407b904e20ac3e78d6880b721547ef405780ae272c11289c704861ee202bc057048650a202cc16f00f1015e1de89ef191a02744dd809f00b2016c4f58057139e1bcc94f405b90922ab202cc9db0c764c9202bc5a5044a271c09989bf00fe01f403d805b00ae01643fb80a324121a6c2b48f1b0fae278c4ed83630e3a30146c040a3826626fc3f7871706f6)))) (q (q (q (ReplayFast.packedGroup 6 0x21d643a8602910b323c516485d9006456c6d1845508a6004c3c885490fee1144520842912c245543e787cb006a20cc5428391258a285c42e8a81125a075c4428f2106d60da4898902d021a043c12782510f5d24b63a987110e66156c3df48858fee1f2c3e7880322aa2584214915b1b461144520845508a6004c2a48035150a217454092c5142e0e441b58369226236a4087824f04a21c543018a2d117e1014110834690bb0e44373836b06d224f4086810f04a239c430185bd117e249c3c2873f15aa44c488e89e52265215e2ef88c704a51e3e3ea878e90a743244df47198e3214323f9c0f11a2a204c3b447db9092263a3ecc0771b151da61db91f28e9b0b5c68a471ba0921a3238cc8eb0c051c5607883b7046a0d622f2c4bd0bc91c3604288db06251c2638886f787564232368c25727891b363878ee08d930adc033469583b225f22f5c5d702161b3a2f4ca2d213e294a2cdc2350756166c84a45e58ece1b322edcaa524062a6a062c179231e3f1c22780c500421f7a22fc77b29090fe611f81dd235202b21e7c2d104560eb43a643bf8f721f5a1ddca8f26a218ec0108a848773077c0ec92d505050e4e87a828286eb34e44168b8e84ff1f4c1c983fb10ba358c2ef40899dca174a01ac0890fb200d4062915b1bbe0fe45ca80a884731c7c2ef4035806a03143ec80a904721fec54180891bbe43441fc4239806a1f6406280891bbe02a43ed8c5a828f1ea4458413d960e081a07bc5a5145903d62a18dce811303d406283f90fb202a43ed814718c6022442980f7145a418450b8d4910ca27fa07bce3301131f6405480c501ea0224543900f145a04f454180f709c648e4540414787f21f6405484370fb202a407a80c5028e04f44878c5e827b179442b8719027a0ee43f94147828e1f6407a80c50fb608e41e08695125908e607a85e5018a1f6405482390eea1ddc62f88570e32165434a827e84733654054414f8d9e0a0a0a3c7d9015203140448c5d07f200d40a38f150c9e2baa0a3c7d9015203ee3fd8b5081eb03d41fc87d9015210dc062845f01120fe40628c5d0fb202a47fb8c8514c503d607a80fb029e1f640548777018a02240a38ad714e1051e07a80fb029e1f640548777018a051c56b8a62828f03d43ec83f906ea133c07d814f0fb202a43bb80c5028e34b49368a80828f03ec0a787d901521ddc06287151bea3c1207ac5e9018a0fe43ec80a901ea0eec11c88570fe60fe43ec80a9086e0fe43ec80a9018a051c38690791502348c53142f38bae0a0a11cc14f22c210dc0a3877704921b848d3916e81eb03141fc87d901521f6c07a823905e50dd621b80a8847310dc11c42f3a11e28b211cd061028f41e450b40f5818a02241fc87d9015200d48ad80f5086e3884364832318ba37c207acbb315fe1c3442b80890d8a03d416582f30472164c00e84be81eb215c38681470f81022606287db0bb603d442b8375110a1c342f583bf01f61da48b986c7059602243e043bf8bd603d41ba870d10ae176c1e783be8bd70dd407a86230ded0dd607a85eb06ea1c6c1dc904e86eb03141fc87d901520dd47fb8a1686eb03d409e88570bd60dd41fc86d114062cac53346d181ea1f6c42b85eb06ea36b41fc8ccb0eea1fac82c84848bd703d401a87d9018a456c1fc80a9006a2e544b1864f081b403c51642fb8da244cc35b40f5818a1f6405487db05f6188407a93ec85f7188417d8715079f2bfc2f542fb8fb203148ad80a90fb60bec206814e85f722148b087d9018a456c1fc80a90fb61c241e782fa881b1ddc2064709942e243c50e43cf879e193c8d38c0313fd0bee44287d90152208c3bb896d1e2a488443640f58c9e1c245414037806e0bea02bc05701e9266602b8998957b015c79f49bd80ae00dc4de49ab806e015c4d5466780ae00dc3334abb806e015c85e4aad806e015c86d49f380ae00dc76a49ef806e015c60349eb80ae00dc76b49e7806e015c69b49e580ae00dc74c49e380ae00dc7cd46fd80ae00dc37e49df80ae00dc57344c1806e015c26049b9806e015c4dc42b580ae0ad24eec0371c9d276e02b8b8293af00dc02b948693ab015c01b89e4802b015c00a4939806e015c49c43fb806e015c1fd49d380ae00dc70948e3806e015c471409980ae00dc04c49cf80ae00dc71549cb806e015c7f14497806e015c24b49c780ae47620aac05702a9270e02b8b04938300dc02b8d54922700dc02b8912848b015c01b82448227015c01b8112937f00dc6d54293806e015c14949bb806e36624dbc0571ec50aae02b8037055518de02b86369363015c908447380ae11ca4d1c0371831267e02b8f2a933b00dc701499b80ae39524cbc05723d5264e01b80571ea125fe02b94a092fb00dc02b8ce092ef00dc8fb493780ae00dc49b4377806e015c1bb495780ae00dc8ba494f80ae00dc8af493d806e015c8ae4923806e3aba449c03700ae500a448c057006e505a445c057006e4e8a444c03700ae44ba0afc03700ae057a443c0372001220e02b80372205220602b919880cf015c033487580ae00dc8c341b180ae00dc0d84873806e3962436c057006e3faa435c03720a1059601b805702c9132e01b80570995218e02b8037163d04c602b8037026104a601b812890bb00dc620484580ae00dc7de40c180ae0302416c05713811f9e01b8eb68fc7) (ReplayFast.packedGroup 6 0x1d648378c6a834f0f240d38e7515120ac62158c5e834f00d45428bf10416325c543839b064a0fbc1a4865b1a4211c42378e35142e21bc18487cb05622a04755875b1cc61b8c38b8a63034e197c1e941a7831a069c0588163116222b42cb89e716950ac60e9818d07de0c9401a8a8512c2085437c88cf05620f4c0d380b102c622bc45888ab0e3e15844ed84990d65233e01a8a850df203241cd896111a6233c46584d113b61acc2518499093e29c438f8a63015e032c61389ff14821784563486f87de00d4542839b08e20c941a4818d1a422fc41ea886f17f1196e54183c90cb51c363d287a3057a14bc15146af800a033c11087ab0df2276c3d0465b94a60fbc01a8a8507360c943cb865b198e1f743578a4114fe10ac0bb9057258a190c690870d08dd331e01a8a850736294c19283ef06922a243168e750cb211bc2388bf9031a21ac0588ef48d5f294c64b805b150d196e529865b1e3a31fa32dc035150a0fbc19b8a4108560cac1c8879712c22fc461d8d2108de082c11f81f304c6254c1818a170626196c46a89a313f51aa601a86e715090f1e5418c1110120af44b0828311f616746658cc70d5e1aa42db87d703ee02cc1e386ce99970af455e4c119822368a663c96110120af43588abc99631a8c38f4ca5986214c47e94c9b993637cc3a48fec993716bc62e896108120aec1518907006a2a141fa8a53080a0e445418ca51936271c19681f903e62f9c3eb8369182211940b48a7e994b1ac42d94c9b841e0aec64d46ab89361aac01b87d69937258420482a3120e00d454283f514a60e4454185b30b6a201c250849b1396238c60880af14fe0dac2328168991f048c19b82bb006a2a144b0873f0df2339c7f68df3191e29046468409054621e40258c471be60aec2b088a1138e001406e85b4991f0fb41059108991b00d41c88a849913200c6418c818fba456a63fc7dd151131f644c90e31a1e1e82637c23522cd317e3ee8a4096e3008401a8a8512c20e441558a7116e208d40be89ff0c6e2c2c3f78a6296e3008401a8a8512c2206462f83fb0eea2b66720917292632a040108a9a91df043c1b58801837230f22e0ce45100113b63fa8b711f060bca25ecbdf14f50c1e04288ee820b04142ee85e1126104160828021148627dc65a8a40820b00d452485d9147a1bcc0828621149504162ec8a3d099e27dc18380211d8229043498c57020a39b459c8701148a12f45ef8a24897b00d45248693074e176451e8307141e00845da8a47046a2c2c7e186cb0922170425e84eb09da4bb4945812b07da41dc56c4b0b8e7a3af440480f31d711c0634d8b8b2052215a183c03514921c0452283070f0e1d4c39a8ccd147a1c2c2678b0b13ee17d4023884f09de15c48fd4b0b8e0229141838753199a28f40108a410bba2c2a183c701148a0c1c39e875b14961a4c4034307804229043808a45148e0c1c51e803514921c1c1308c6f0bba27dc39484cf0d8a12446684c6f804229043808a45148e0c1c498cb4712610c1e01a8a490e0e09844a885e1097617644fb8dd114862d1c748907519ae4c2c0808c6f0d96082c59c84d5045a09ac1368307061a04ac3d5867e98df1cf43ad8c6914951c0638085e10bb227dc5218b4718851c063808021148228f43108b0b997a290a380c701148e292c3498c828e03008452087010bb231bc8f688471d7e2c2a637ca4312a2292c3498c6d98d21d2434d8ff88e030084760870113ee17745a3932c8e0328f43cb803514921c040108a41024617d433a8e911262193434d84cf2052125a498c0211d824cb240ac8ad031120160108041082a30ac4988815100a4acc1db940698bf285c0108a228283201c40590f5057e14c455e40038fee3a3a000c8ad11d60a8c000800312ba25840b081409883279c30187a10a9a092a0bbc43502ee11c2619c6ed12820d1c7dd83271bfe094c36e4c198f36279c0d5c46f035611da608c80322b6213c3c38ac497c32f845384b05a1ca0c2c2038439160a11da607c7f511260a0c151882513c622dc18f4c0984923b322e5c7470b962022603c3a91d0130167cb8eaa98071b9c8648c95165918ce86286330b892c661948160846708cc77046338a8618cc0cb8b1896572cac39b4beb9efe049c2eb48ff8e3e23fa38cc64f0d3621b4a17922d1fea17ec26a87188fd30c3c3f44bdb815e0daa5e9c7351f4e1f125d9c1e5022e05325d7c64f16e22cd42ff88ad02c12e8606e87a911412e6601480250b712e5e3c08b34831302c40c4816097072f2451e4b7d8cf607844dc4b6382ea0f9259acf7f0fe2180a12bc25723512c1658281e29657147c0094b0997022c2258fc5bd12192c262eb940a960b165c45d4b038b0201944864aff88a23712573c48b0d892b9633b8476837f06fc546414f81a6036c0a74ae1974e26c2347c68f0f322f9a2f5d1930b8e1eec25285eb11e52b7e724827c8c5b37e46f18a5e860318a468a861723664014180429f8c52345430b829f0c592b6e1cf904a959f16947db87d692331c742c885068b0f013c1db8dc912310b2e26888da851b229c2ef428b8b161412052c04f0762161c03c80a5095a0a2c12b81151ff90a2e14582cb0519161e25b85870a0d2b1e1d88d7a89131c742444ac5a2b62174561c7b71fc926fe4f38fc08efb1df4301496385423352496c9951eb9)) (q (ReplayFast.packedGroup 6 0x2c6c50b85d90c422a1c067865e800f29c400380511506098c540445788622d42131cf9109c631fa119c631033e03cc610883480a329c4028875f22e629c2028d173097600d45428051142e0e9436585d9041608dc51686211e862a1c0648b6a80a31c5c119400794e2001c7998a80800f29c43108a871822202c01a8a710c422a1c6088a850dce1a6c1af84e112c20fb41fa8409080e10145298a2d100e1cf43a4828300ca23e402886b7094a001c004889708fd01467ff89ff006a2a143108a8706b21b9c34d8c110bb22584105933d06b6285c02880f308ae2bf43ee84c715121b7c8148f9f04c624e421d8ed288af12b425b8cf2848325842ce90f509d9070e41f87c10ce6304422b8a8921fe09040e186390d863c7468d8b9d14a61fc42cd8261178a273c540870f0ea61a1a4e7c6390f8219cc608845715122e7468d87f112c2489c87a89388b37021446d89cf145a20fc3e08a170e3a19cc1ac8035150a115c54487970c7225841d5848913fe3c74529859b1502489c1898fbf13bd273e3e087b70ce520fe3e0867318220d6401a8a8508ae2a2431c896114c62e5468d87f11c5a20fc516840513f61bcc2678b9d0fa216a436f822d179e215a41fc457151218e43e0867318222e545208d1b0482298c01a8a851c5a25844fd8d1f0de6133c5ce87d10b5203f436f823f045a0e041d58a16906347f45164673950e115c54487c10c723c743394457906228b43e08457150e1ede6088bde88af1edc31c845713f51ede3ee8a41006a2a141c887c1109e199412081c30b2a134c50b824918761eda418c035150a1f7452083910f82199412081c323fa2a1c60880390cca09040e187b6807310ac01c47b78f6e294a3e0c7c115121f7441845d59c5a133c7b285d50ef2273a418ca83148220fc54380cf1502070c64c8a5315b2290441f8a71150e00d4542896115061f0454481c31932294c4188ac5055520fe01a8a850f822a2431c896110922d74540808f0d3618845388c5d1c722cec26a894f16b6294a3e0ca830c721ddc8b78a41006a2a1431c8a830eee1bb43e0881904823e445388c5d18a23d9469487cb0f9e18b407e86dd1686223411f8d23070220fc77585b4907f135c26a835f12c211cc416822d03e6285c58e83ab145920e66408a2c8f831fd48798a828d872e5452046878f821a1c3e1403986560fd461d8dd907aa08fc01c4673a0fe294a120c6390852090441f86c288af188462e42419a1610a401a8a850ce620e422b84531482294c195824114c6165426989a9a58a285a120c035150a342c33994891502114c529845714820cac1c884290c72258427086ff18764edc716824113f63d6426789b1049e268c2a88c0c848300d4542839114a6309c086810f276e30ec33a8961048226a43678a2d116a47f4543838507ea43d40f184708ce7342c04b81cf0ce5342e21486651a1634645418a890c72209c83f915a9a3318e468c4d23806a2a141c18359074a0e6c5438a17145a10541aa8d1d8462344a68cc7970d87107454441c383861b0c5444b5d8d161f9441aca2d034e294a0e1c7750c7202443ba86390386455441141c396b620d45ae915b10aa2d240e14b5d906a2a243ba8b5c9a1f16a43eb4cf3a846137a673c2ff039e15b4009409d8b2a1c3c3df4059854e0a8404e80130a2a147402c4ce1808e133c24b87831a32209266ec0350dea2a12663c749054511ae2b088ba86b3331c235835914e2320601a8a85074a0e9c4dbca1702fa27fa46ecf7b0bae26da1acc5af198e0e0c46e8c81150208d41ac80c918ba16dc2488f60990300d45428cdd006a2a146738cc708d623741c18c89150612248918a6291bb00d446e8a8488d700d4542846b11bb0e9450b446b806a2a146738cc708d62a0411a8ce114e237dc99e80c907da447c405446b8d5200d45428a7f19c229c44018cc7070625841c88fdd1482237439f874919020e0c1f6840908d633cc03284a1121a05a246ec80f11ba3fb41f6820b214933ce2d985bb0192499472e4ce1806a2a146708ce787222902670ccc7006a2a141c18803074e27fc7a483ed190332044054cdd874e27fa665c69b1f3e277a2c3c5e10b0d331e01a8a85073628b2647c10d1059033e01a8a850722258437c873f019e093c1969193165a34e41098369086a279c82688cf8812118c151852d0f4d0bbe65f8da8819f00d454286f90e7e2cb459991930b8e0e441af88cf191e340c3d3830f209a3f4c0678463145a087c177836b117a27fc08185d6991f233c01a8a850df21cfc5968b332326171c1c889610a5a41347ee8fd30812271c1518b0718d710d430148cf8f9e320a1e9d113065a0da2177c20b006a0fb46478a7102fa46aa139c3b70e2e0bba067c035150a1bb434d86b50416101451683f514a6101c20484e3151229fc01a8a8507da25842e38b33019e29c47f68ce70946323c24d85b5054627fc06688790c060e9c0b291d2819f25841aa835b0706032407889ff03c204bc06781a502063fbc5c28a40819f1eac34040cb8622285c1848035150a1bb4105896107a616a405780cf0196315c4ff8a630bc209cc437c69b0cbf2a0432dc717229909ce1888a17009e0c0c01a8a850dda258436e86db047e135c13982850e2e0ec45408a4102ee21144be89db286a1e821e9ce71040e1b7436d81f3105a) (ReplayFast.packedGroup 6 0x2d74540808f06e9070603e80070b3a007c2d7867512c20d64816913103d229040e08a2d219e32945f091e308d6509a0e0c241006a2a14003801f06b207a4520807d0382285c18891f1185a0fb4064835b04f7082c7fd41c1806a2a14003801f12c20d640f48a4103822a0403e859d18de0edc4ff8b150f9e0aaa120c035150a1bb400f41e98fba007c03e8359000e44c44018a8922b6346c7bb824080fb007c0f48a8700fa2a040e0cc89019e290203ec01f006a2a143768035000e007c03e82750f2e07a442c81c10866317a13ac1b51001070600f81e9150e001c4b08c3103821cf4403880f1882101c46741c183d22a1c00f807d0f2e00d442c8a85000e0704618849104ea28b4365820b046a285c188826b0492317a13acfd315d231520f4c07d085221245448e75039335bc68941c38eee4cd42cd41c186b22a1c4248a891a4639d203ec035150a01f41c88a411a4639d463f407d80fa2a1c0e08d13082e106c41a41c180fa0604543407d80fa0fb4204840707ea10142318a53145a200c0038035003e10a43cb8c31185a12440648d3507ca0f8c02c81c1100e2b143ba872d013e1e8a0e0c491003e258439e873f0e8a2a04151839d11ee1b1436587330dc64bb41058775142e09ac3d2827105ce04a42748f4680fb200c0038035150a007c2ce87970cea2584618919f1016203c24887cb22b61fd4562873d0fba1dd43b5809f14821b6c0d284330dba2cec48989c2803f007c5208c7f15060704540875300fa070c5dd840c83872a0c03e8c11006a001c87a81c115021d4c1ac8a850cea258450b86f5282a16747c18ba91a3613b45828407061643e467083c714c609c4387812d1cce1b120e0ca8300fa304401a8a85000e258487a81c11512489c0d7cba9035d070600f8c5e835f346c4ef4163868616da03eca8703d22a0a00fca83003e28b403e91fd150d01f6541801f145a01f421b8035150a0e44003867512c2304487a8d95172a2de4405840708923e0c1208c0f05d23b0a03ec07d14c647f45438c11006a2a1400389610b3a315c26786f309823b9450b869b01972ed4540407d951247f45438c11109e00d4542800706be16bc0e18669186230b44058807092203241f6873d06ae0d6c1c3807d17960f1413a8fe880fb1654348819d04f601e4693823a80a310ac1f783231d0a3c3c61d8349179e0f5c06981af02c61f5c45785a10e3d007e54181a714a6014483f8a86800f007c516807d150e001c028c7b71505001e01a8a85000e298c00f8a2d00fa2a1c2028a7103921c140288a41064605dc87b8941038219d44b085d520ae244c2ba87790f4a304c065407d8c4229c200fc07d150229c40e4801f150607045448621095101f653881c9003e2a0c16781c115121a2c5438c9914a601445208b71150d014653881c9038231fa00fc2cf14e207240e08a8923fa007c540800714c600d4542896100a2294c3ee8a41099e130450b8711046a179403e8b2880a347f464c8a86803f2a1c0288a71039200d4542800714c61bfc0e08a89109e070c4b087dd14821a6c7ac84cf0eea3424044884302aa11542298549003d0b3e53881c903822a241678a810fb62a1c2648c111505132653881c903822a24254ca87019e317a167ca7103920704544868b09e60b3c3118ebc859f29c430f91730c46111425a8cf2839300d4542839b107107065388819038218848ad41c189921ddc411882509921ddc3188035150a001c53187051e9e10e43cb82610e5229c41678a81038229044b08fc1186a15ec094873d11ea07242678e710fa21f4c3ac84a90d8e315c0578cd1041627fc1a584e3145918c62648b51087600d45428f77000e298c38281c10b371ddc5b784cf17721b8435188568b13133c299c5d71836222a264ca83059e2a040e08a410992285c3848a2d034e294c83f851197be2a1a264ca710c422a1c87a84c889c717741d68588899300d4542800714c61c2c0e08a411506132451682cf14e219d44b0880b19f60fb42038fff13fe011c271839d00ca23dc486896f1acd138e385852f0a6239f2264c1a714a641fc8078a86859f0b3c3fa8c4b059e001c53187f50382290440584e3006a2a141ac86ff22021a6c7c3939d244e1fd45388961081210144ef839d09a228b421d9007113e236c7ff847513fe0c4c25bc04701c10b3e54382cf14a600d4542800714c61bfc83f8a830d361ddc5dc42cf800e298c01a8a8514e219d44b081a7145a320416784b707ea188454344b788621ff437f8b791e3a3134238846f035a21ac17085d711d622d446a81e3096e13241418c9521920abc8dc86b489930b84031849f06261e743cd911b0a66132428844b78dfe2de41888ce0859f070452081a7145a29c46408431000e0fcc23881d303b627fc2ee83ad02fa015463c41c1838210dc8708f9114e1070654181c1150e07a683f8a53034e20c20e0ca71150645cc608835f1032014440583ed12c60eca028cc9914a5001e538800700a22a0c3108a8703822a246318d950eea45cc64c83b314a507063108a870b2a17648b987870386213c34c8c111086070440581e9080a28b40789273059e1f12028ca4100a212dc52981a7276e26444db8a2c896f1dd43109173150e39040678a8084c73494150917280a300d454285d912c2014443783fb142d014601a8a850dda))) (q (q (ReplayFast.packedGroup 6 0xd454281a714a60e6c7428a7104ab09541f143f9834e0fe4529441d800e2a2401a8a8514fe069c5298bdf150e106454186ed05de0e6c22f896107da46cc292841d0eea1dac61a85e30f421e8c0d28577061e25f430185df20da22fc47a88c7060e30cc1918d3904423a1434d86b308fe129220ec1a714a646cc57a877088331e1c3aa841885df2f7c54381a714a62a2439e82ef15061e1c20ccc2b23661064180c5391ae50bbe01a8a85000e29fc0d38a530736258437682ef060210a4229845508a23634836846f08e243244ec8a4106121e6c0ec8549064634e486786030fc20d240578e7686030bbc01a8a8507361bb45438961083a118c3ba876b034a0c043e98327065237fc41686da860300d454281a714a62a1c8d98525082e0e6c4b08347060234545384301857a3a1414189970d3608541804463950e107422484631026210a231c2ef006a2a140038a7f07360d1c15e8349034e294c54391b30a4a258431c93111dd63a2c1ce8997042a1c7a20ec73d083a0dda224c32318bd107639e8b0e881b1b5c2e942ef8e7a2a1c0d38a5307da0bbc1e383f9844a1daa1e3c3ed06ef069c52983e30e66069c5298d350a72016484342ef880610041f68035150a0e6c54381a714a610a42288a410646433c82b82ee86031f8c3eb42ef88a611544ec854908a229040038a7f12c20bbc1518603036e07645fd879f0cf90bbe3a08a8110662cf2174c3290e3d081601a8a8519ba1b9c1028a16859f01647f842338ef20dda102c7ef150107a63bb841d1a52208c21480fd0f962fcc1c041c1819203c45c689fe820718ac18040198206070400c81e914a6069c5168833131d07a64198ebe8383040c00c81c1150e0d6401a8a8508521f3c1c2845114824b141b48a17047e46a410582271109070654381030032070454087dd03d2294c15492530f222c9472087350a7601e439e823310122b2c1f68167145907a65208359006a2a1400c8429192e0cac51692c506d608bc1778a1683830d6401a8a8502060064214869b0382294c64b8a2d0fba29041958d9b06d6285c6d48227197d070608180190552494c3c88c770e69040e00c8429000e29fc01a8a8512c22a2408182a903822a1c8ad8b51150636549778b790eea192c6e38735030a1cf43a98d5115021b9c4ef82bb1659070601a80070032040c1548ebf032a113c42f878b1db5065601a87de820700642148a890c5a02460038f028033001c53f8035150a25840ca8a8100322a1c0488a8922b63a540818a5307fe358447389de82072a240038ddf25dd024601a8a85032a2a043738019150e1a6c00e89610fba29040488dc50eea1dac3c390fd0db639c40d28a8309ae27b41fc40918fba290401a8a85032a2a0400c869b14a60e140d38d9b145a285c1138cbf20bd006600381031bbe040c00c8a830eaa0a7a00cca890f2e1ddc0488dc51a6a329c5a484190031040e0f48a2d059e294c17481c1040a1f745208991276e040a174cc8d18bd07060f48a2d059e294c0ca8a8103820ba43e68035150a1b9c34d8b3b108e2a0c0038a7f12c220bc3ee873522ee290439e8185132210ac178894f2326300c24c888285d300d4542869b003a258441787dd0a3629042a4832b187605560aa87d6859f0aa484f41e98382069c529882f1b89070675f898f106906560f4819514a6069c51681c1045e0ba45438385059e2c2c5418bbb142e1f743f642e98eb60a7a167c00714fe2a1c1c28b0b0d96124425d8cdb14c507a60f48a53032b0aa469a8ca7032a3af441e41e9951237e41e4800714fe39d45b941c1806a2a143718cdd0dce07c450b8abf1501040e4ff8cbf142d01f663f8a40803f0754081812e800f07a451681c1150e001c1678a80800f007c8888006803f103401a8a85000e007c3cb82e9011e2a040f481c1150e01f433a8961205a344c6188c2d055a126c151839d116e227c1e38a17062211d459880cd025a059413843c7800e30b406481c1150e07a45168d13083618941e38231267a4a2c5208da9184e294a206c035150a001c0e08a8703d228b41d283a7142e27fc1e3cd13185a106c0648768870f399c36542e983d228b40e08a87059f001c6898c3109221112122c7750483390c68941e983822a1c0f48a810c4a09020f4c24503d2290401a8a850736001c03e801f205a069c0e0859d0b5e25847be8283186230b45808be913d6218c25080c920ba26f47d5834714c6199c46f85e7142e40cc1d88ac7009e052c0e980fd08ea30f432c897c848b00d45428007003e14941208a810e82128c8c94241834e294c0e08a87236607a4520875b0c4e344c67982a11c6e147416441e9806a2a141cd800700fa007c81681c1150e069c5298675219e41bc43283231f6a043469081e90a4a40bc8d98241284e22d445b82cf075e21245449033048a175c50b83090efe301437187a4848300d4542801f034e294c0e08a8703d2001c1cd807d06463484867810d20de40b423a8bd70622285c1208a892066180c167875b15be344a167c797006a2a144b08a81011e1d044f24241800e00d4542801f073607a403e90cf021a40b40e08a870f2e21245ae8a81011e1d044ab41e9800e00d4542801f073601f41918d21219e0434432906f205a0704543859d0f2e19d44b082a3116e078c23a8bd712fa40cc44c8a891092) (ReplayFast.packedGroup 6 0x2461b8801918c602421b8c371150e00640038c6514fd0dc61d6810914a610541ab8fff019201c20e0ce3b06e22f0a084c00714fe383c00c4041875a38ec1b88b4c80332a243ee837914820424516800714fe07040848a2d00322a040208a8706f2312c5208035150a25841ab835b046a285c1bb83c486f329040208a8706b200d40848a2d00322a044b08a7121ea202c40383ed080e30b4064835706b608d41e2812318ba16cc2988283073a227c06e80b3015e0de44224377906e298c157c5e11e8501065448109145a0064540804114a60ac471d852507da00d4542800714fe25843ee8a4107220cac2158c2707aa0f5c238846f055e02dc1dc42b195120ac44ff8d9f142e1fb47ff83ad14e20b066278356856332ec54180070476285c11a855c8477001c53f82b1237d010654487dd151204245168019150201044238a83006a001c20a8a8514822acc11d89ff1b3e285c188870704f610541ad80ed16be251a14ac70704e108ee01a8a85000e00645408109145a10548538a7114fe29045598a890082211c54183c91006258409181e1052a08ec15b847508520f949bc900b19560d5a14ac00714fe07840918035150a2acc2388e250852285c1f2823525ad08ee0f08bd70d0232e42bb857d00ce06442dd8cf9003e11fc03ed0d70c05006611d801914e200d4542800714fe01f44ff81e1074e04245168a8912c22a1c87a90f91906202c40383c700ca1f744868a4102d2326c25086ff1d4908ee01a8a85000e29fc03e89ff03c20e9c0848a2d151208ec1f6841508e20ac4529423b806a2a143738803003200d4542800714fe01f44ff81e1074e04245168a8912c20a5439e83c7221e30ac54186810f3e11dc23a89dd0476019a14ac01914e204245168b2d04163c8a070c7d1202501f60038019021228b454480e106ee1aa44078a8700fa294c20a829507a60edc50b82c115060f6e4238804858300d4542800714fe25841888c351a0647c423b81ab05d610a40ef85e90f560a4410c82c087a729c41ab83550192082c35a87d10b690a561c190de80fb00d4542800714fe03841bb86a900fa0e44195842b184e11c423783d707aa0f4c0ef80b7055e0a521bbc69b06ed0f1e39e85250e921d045438a831c7630aa1bbc01918ba0ddc00c800714fe29c40708109145a2a244b087d70fba2904195906b065a294c1ed843307f20f1c0ef8e8b0b661a0424d875902510fe639e874b0e862a1c541841518550f6e23890c903be0f1e4e585b286ef00d45428a890722317a070c01914e208ec0708c5d1be508ee0c8807081c30064538810901c2048c4b0823b09360ddc033828300e216c45e3869b12ed0dde00c8a71006a2a1408480e1150e0fb454483f105760afc5298377019216d43e8841915aa2a0a1bbca2d24d21a0c50b423b8b6616ec3e885a301ba22842b082bb057e1ae2070c12314e225842038409100e1d241ce889f01c216cc95a85ba81c3048c403840712c210243a4839d113e0a0c24d80e1000a037461640e1900e1d243f1901111c616d205dc70302d2012c236827080331a940848a2d000e02ec00c80e106ee03c41e383ed06b61f6411d43c78176202c543437781762a1c4ff880b01762a1c01a8a85000e29fc1ac80e1142e04242d789610812078487c8c83188650dc340839d00ca153c44f890d096e160a070c0bb150e0d642d78035150a0424516800714fe2584373869b1906201c4058fdd0e920fb4204839d0506019444f8869121a0bbc4ff81e11886038434081690a9e139c8148785171d0bbe078926881771a6c01a8a85021228b405d8391074a0e9c5208a1705de27fa05dca890176317a177cec50462345209ac4151f722e144789407201608947f740bb9512042451680bb065a0cac1978a53026a10a41b181fb1a7634520fdc00714fe03240788bdd13fd04d6516841506be00d454291ed15061a94047800714fe25840fd8ad50d66082c64a900b23560324078826113fe087c0f08135117a230c367887f092a01320fdc41523da2a0c0038a7f12c21d0c68a822501d60a8461280c313b208c42a486fd142d02ee01a8a851512042451691ed15061a94047800714fe258417780190176294c68a82a11ade030c2148231160e285a05dc7d7085630ec61380bb06ee1adc23f81fb08ea1e7c34041fb8e821d0c0ef83b913b60f6c0fd86ce86ef309c05d80fd187610ac10581f3078e11e436789db06ee077c5eb43c7811a0d6c74f868c86ef02ec2d389a3021e17243ac89db0c0615dca0442ef806a2a145448109145a47b454187d70d4a023c2d7800714fe258456a86b3041611fc1778a530856309c64a83d301761b3c45e88f3043e1724714833f8f761292177c00714fe0704805410997be2a1c01a8a85000e29fc0d38a5307362a244b082ef08322a0c376845f067e10a4229845508a241b44ec8a410a920c8c8678fb51a42093c08481550d421b5436787a10afa0a0a084c6ed017604243eb87ab0daa1e8219fc007151200d45428a7f034e294c5ef8a8708322a0c37682ef08be258420e83f906ee100420183c70eb62a0434d86b30d6a2ccc19f87d708fe16a434d86b5042a1acc4f286cf0c060a0c32387ba86ef11241fc8035150a0e6c0d38a5308322a0c376834908c611ac53880d312ae2a043ad837688d7069c12a8a5288c7)) (q (ReplayFast.packedGroup 6 0x2a1c00c841911be23845418001150e1d6c00c87cd000e29fc0478a17018615fc53187ef0e2e0dec53840c3806a2a1437680190f96001c53f80c30cf21a0418481d90c06279c83840c3806a2a14376800714fe1e9c11987a4811f01c45168035150a001c53f839b00321f3c3e58961127e023c20182830afa15041198fc0811f0c443768dff08ee06ac0ef87ab137d01c60008a87006a2a14038808f142e0e940618a830622032c3838a4101fe09ec80540ff811e285c0658a411322294a061c0c300022a1c00c88471af9033ea038fb881971f74061408f81861f740478a7100321f3452080cf019616ca067c0c300022a1c19b8429085610cc21a85e914a61054529881900022a1c00c8225054e23844ec85490c05032e01a8a85011e29c40038a7f14820e44061807100022a1c00c87cf12c20dac07e80cb07da38ec0bb847108de14940e981e103be35f44ff8847076e350c0a28a8314c60114187897d094215fc38284ef132e1b02065c08f14e2030c40c8001150e29040658a5305622a0400c8d7d108e2a0c3e78035150a001c53f839106d60da403887cb12c20d6c934820b13fe1dbc0f080ff08e20fcc12789ca819700d4542808f14e2001c53f839100e20004543833700321f344b083c9201649a411a89ff150207846f9847108ea0adc03381910b69030e0388035000e29fc0478a7100022a1c00c87cd12c22a243168d7d082a402c42f83570f2e0e0c2da80c318c6032c934823513fe2a040f080d718862c4c6f9868108e211d432482b705b9032e5448c63148200643e7803513522a12061c0190f9a001c53f808f14e20004543862d151201c420a8357070616cc2da8df9066e25841d583ad142e27fc0f080d718861a0440f852d1c3e1b2423840918f9a2bca038c0c900e2023e0008a87003200d454290af011e03c44ff83a703f6030c6d481350121030e0478001150e345400c862d00d60a84061408f80022a1c68a86290c560064047862d1a7639ac1508ad1038e05fc26f408f80022a1c68a90af00321f3c01a8a85011e294c8058d3b026a08c421489a91481023e0008a8723da2a0c3148e3b1a2a023c4ff823b276e285c41d8a40811f00d4542800714fe000454391ed215e2a0c68a82ad0c5238ec54089610ed2285c04784910b8a1784531849f19c627cc714408f80022a1c8f686291c7600d45428019215e023c54087cb16461ada048c7dd0c5900060488a2d006a2a1406780010dea1b9c0658a168003033c3cb80191006456c3ee8a41000e29fc3e68035150a0d6417887cf20ae024451687f50f96258459d85d7010a22f447989250f0a0fec69c86db0dba39c45dc8a17176a2a047ee8001043e0bec59683c70949033e1dc80191006456c3ee8a41000e29fc3e68035150a0d6417887cf20ae21740488a2d0f96258454188610dda033c4218b3b150218e42eb8c43162e27ec2e789c310ee27fc02588a9188a285a1dcc0191006456c3ee8a41000e29fc3e68035150a0d641788091145a1f3c3e589610eea1e1c1fd8a83142e1bb40678c13131634e47388bb91502270453182350e2e061442542dd854642ea125d0c3073900062eb89050c06001c53f85af00321fe43e68b131fba37cc0b481df0001088637687792269024601a8a8506b200640038a7f080a345c401915b0fea1f3c3e589611fa60af4110809114c6092c3ee8a4102ee1bcc82b8085124a2ee43c2874513e5092e0038a7f0ae6190c33c4221880a00641ac8035150a001c53f8d171fa60af4401915b0ff21fd43e589610eea1e1c3b58a83034a1cfc37687451bfe092c36e8bcf05ba175c2cb88bd050623b4110906d0492112a048c40500320d640038a7f1a2e3f4c15e873d0f9e0d24401915b1b46258404883b90852114422a91e320da11bc6c68a4113b207646a68fb506e215245e787af07f3175c71843b98032368c01a800714fe0d647e9873d138a0cdc39a873300b2101468b82bd0f9e082c401915b0f9a258490287dd1f9629040c29057021218e432188430bae21841418ca50e9229c43668a80821319e42e7854d13dd024600c90151b4500660488a2d00321442043c7530e6a333439990a323f5006601a8a85012228b41cd81090032001c53f8f6d1d2a505430188cd010e1a6c1dc83f9064e08541009195052d0fe600c8035150a024451683b912c2001c53f8f6d282a021c34d8d0907af20b41948d0e877300d454280870dce001c53f8019012228b47b694151d2a177c453880312c20ee45ca882318a21b641e9885710da3bb21e9c6e70d360e6c19382152226465474586b706ef14c44cd42cf8dce1a6c1cd91951806087419488210d6e1d6423d8b8e810f001c00c88191502377c048810914a60064413882318a210a43ba8a8325de1d5439a8ff100b20f948d985371aee1c440434091800e29fc04889ff03c200d454283a7003225841bb8439059e2a1c87c837986f219ea167c01906ee10a419b810914a617a45b683b910461dd43bb8a8325de0b3a1dcc0191032001c6ef4377800e29fc00c8f6d012227fc0848827104a2de41dc8377150d0ee60038a7f03c200d454283a700322584405840708ea0b841bcc891221a33ea1bbc00714fe078401a8a85074e0cdc401847508e20b844f182b711aa2394482840f00c20644340879d179a160a1b8c0b317b5) (q (ReplayFast.packedGroup 6 0x4fc2da81cd1f19031e04880210eda031c15c837d007e1a340cf8b3f20460f742278b2a807f00843b6809106fa00fc09f437d964a329c28f93da818f28dc04880210eda1a5c52580c706fa11260d1856886fb1a3407e8bfc818f067c59f902307ba1cd2048c03500421db43e780910a32147c398872b07d60fa48a0842906fa0fb48498013089e374c0d181a72426031c34680c902e21fd41a48a3682e300841a48a38818f00843b69393018e00d411f8dd30f9e2a9c6248a4a818f00d46e987cf0fea1a4c51c8af11a2d024630580210eda05c43e6856d018e4aec8c789430d1a032404887f50b6a29f20b8c2a107d20b5439c40f980421db40b9860702e203e40bd43e78f960f9c35941718c0e00843b6817902e62a9c1548b250e721e2c2a38eb1153e01e454c82d3278e4e4a09fc0c500421db409f817b0c0e2c9209fc0210eda031409f80750346184c0d093fb287e3084548817100261dcc08a922927f104fe010876d027e0aa42af413f818a1f3409f851f0c1618e432e8a91188628242248cad0d1911260738090827f00843b68013054e2bbc9fd40c580421db4290813f01890f9e2488bb0818b1484010876d0f9a2d5c31c80c5039e0bfe1f2895b18b2123a062cb5700421db417f9457136a4aec062866c85ff332495d93ad02220a8416a82ff07cd04fe0b980f982f2022c07c813e811705e40b98521011638dc27c80790a26004a09fc035153e0084290876d154e1f2c5518a99207604fc4d084910a861acc03c873d064104fe2638b90818b2d5c01080c50cba40e4758927e8123024453d4137806a2a8c1cd8a36818b00d48ad87cb0f2e2a8c4ba85490f124dd428f80c51532182c8418a210c721974548867927de4f2c4da81850e7a29ec35a8be71f92086416e40c5a2b62c348ad93ef0346031404b851f0c161db45bd943e818b456c3b680c50f1604dc009851f264204fc32e860a827f00d43e5876d22b603143c581370026147c592932115464dd454c86e70f9a48a421384c727be162c6bf85d101fa4f2c4da873d1a0204fa213d2290b9d031622780c502f24bcc53d83e5194e3f1c31c8661039a068c03c85430a7e38e409fc0351242131c9ef89a109fa1404346813f0be104de153844d026d10765488e230cf510162d985b501ae272a1e3c03505de46aa1dcc39b1b110dee5138bdf14b90d66010808e8637136c3b5431383be1a5215bc6790cf615fc63342b193aa180a147c47d09e909ee6698a6684771ccc56085171b4a01e2119cda70a8e1dc2102c5470a721cda0fdc11f0d19069e0d18426826b076421d84708197121452d40a981522a92038c0270f2e087410a821b1be2167c43985ab0b5a23643ac87a9114201c452f83ef224a0d240f081df01bd01c631f8019972e208a003c2a10269000600c808f00022a1c0388a2d006a2a1400381a714a60e6c3e780cb150207ec42f8205167907ee00c8035150a01c451681a714a6032c5408001150e0e6c3e781fb040b0fb48d983470416150c73141fb803201c451681a714a6032c54081fb05420004543875b0f9a2cf468a8a71131216cc4ca84910e221b120fdc001150e0064047875b00e228b401a8a8507361f3c00387390e6a159c4b58e630d8a082c1a383ed167a1eb442f40cb800e00d4542801900e228b40008a87011e069c52987cf0f9a258411080cb10be07ec1028ebf14e1081610a89ea83f700d4542808f000e217c54180190f9e01c45168001150e0e6c3e5834718e22b520e3d0890e721cd42f785670591032e01a8a8500321f3c0388a2d00022a1c11080cb14c6069c52987cd03f614946f991b314e234540e38205011e001c53f85e11bbe310c4ff420580e228b400c87cf00022a1c01a8a8507361d543e5820518c1071e0388a2d034e294c1508001150e1d54105821b038d08861cd901883f71e5c0658a63000e29fc01a8a85003201c4516839b0002023c54480ff0f9a1f2c4b0899b0506134480688db03f60884119843b08ca34442eb4233800e29fc01a8a85003201c4516839b011e2a2407f896105061e5c110823305ba3aec2eb4233811e2a240038a7f0c921e044154221811e2a240038ddf168507ee50b871d0f2e01c45168035150a0e6c00c87cf000e29fc1a39125041607844ff804f03f611bc1818313051e35341d88a4083f7001c53f81d90032023c54487cb08721aa491685d681ff41b440f8e8a819700640478a8900022a1c0388a2d006a2a140038a7f034e294c1cd8961162629c475f885f0f2e03fc24f8d1503f60ab406541fb8032023c01a8a85000e01c451681a714a600045438b1314e23afc42f87551a2a0a8440986ff0f961ad4806820b038f285c09ac31b05ad03fe0478007006a00640008a8712c22a1453f8071145a2a245898a71034e294c75f885f0f2e1bfc1cd87cb0d6e1acc10e80cb0af219ba065c99b0e9e41b40ef891b087610e47748084811f00045438071145a069c529808f08322a0a047c08f150200d454286f9103200040388a2d0736001c53f81a700321f2c4b088df11c2032c4ed840320da077c6ff847718321e7c36d80c10cf9032e01a8a85000e29fc00c8071145a00040478a811032069c47085c70442180c0ec867b00e228b40db81b90fba433c52040c38436403456d83470322276a047c81900e228b40d38a530002) (ReplayFast.packedGroup 6 0x73c0ba83df03d700d4008801700021fdc3ba8aa30f9e1f2c4e49203144208fc104820b044e0d1c51b41cf80220e148ad80170ed6115465380ad006a004400087f722b6005c551878703ae1bb43b581a50eea25d4062413b806a00441c280010fee456c00b8aa30f0e075c376876b034a1dd44ba81c5055202b40b880c581d60dd2045c011070a022c39c832101f20f7c0b880c5006a004400087f715461f2c8ad80170eea1e1c1c2808b139228843c9801d06be097c3528967039a424c4c68929050e0a2409d9336839b123c00887cd092212c40cdc5b31e41031623c801122b60e1400b876b08aa07340e8819b0189073601a801100021fdc00b8aa30eea25d43e686390b9e480c26b82030ba105c600880010fee40748ad416d802200043fb915b203a04fe01a8391154503e6008915b002e0e143b5845507ca05ac062c079002200043fb80c527be12ac24740c5806a004400087f70d4a456c00b8aa30f0e075c376877507f9022e008915b002e0e143b584550e620f8c01a8517002e0074352801100021fdc8ad8aa30f0e075c376876b034a1e4c3ba83850f9e1f2c1f6909312ce28dc11e839b240608fc1a38bcf07fa37fc963821b27be135c494835f10ad005e01a801122b60e14062808b027e1cd415386650e6615943368455034a00043fb8aa315c6145c00b863901f22a644ba87cf0f9a335c2e887dd27ca35d45258a3707da0e441a3821520ae323a09fc08b0e660044062856517a9005e008808b002e0e14088c73500b21cca062c035002200043fb915b0fba292c5518391006a004400087f701f22a648ad813f10860e140458735002e1ccc02c83e507da2a8c37387dd149625d48aa87cf0f9a1f2c0bb9057018a2b8c6c3886119ae2cec3cb89c30b7a384490140c58f9e004400087f722b604fc07c8a9910860e143ee8a4b20ae022c39a80170e6601641f283ed02ee0314153825f052225d43e6884f03ae24ec088836d049e098c790911120a620b426a86d90b6a034415a89c0822300d45518a990dce25d43e787cb021a04441b38d09040220b2062c03500021fdc55186e712ea456c3e7836906d6093c128810f021a323c1ba8cd71f6e213c0eb877908b2031209fc03501161cd40088385002e1ccc02c82a700021fdc8ad87dd14962a8c21484550026147428a839119e61f3c1b58b1501fa04fc50440f980220e140458735002e1ccc02c80f90a6e421c01a801101161ccc07c8537070a122c679896b0a92124400087f71546456c3ee8a4b0e6a005c02c850912ea1f3c3e687cb085205b436392c514421c5c49e93df090d03e6008808b0e660e1439a82a722b603e422a80130a2a147467987dd002e0164365816d806a10a400087f71546292c1c887cf258a288411a836b078203f409fc0e30d1903e601a801100021fdc551915b070a1f74525839101161cd400b873300b21f3c36583e504160fb44a08a37212608d41a8851714423bf4346408b802200043fb83950022456c3ee801100021fdc39e808b149603e41c28d2505421c92088c03504162a645518975021e041c50483671a1205b46478889042a288451b804f076e0a1207cc035002200043fb8aa32076075c54c8017070a456c214845308aa004c2a480c5806a1f3c55192c514420e441b580fd0f962b5464a90210d6600fc4ba8b15127a043c0628a0908f2126c24c85d714da29ec44188bd01ce44cc152840320cd03163e79193092a26c2045c01122b61f7400880010fee292c54c808b006a004400087f715461e5c8aa8433086a031468492030aae031e3c285bd124d0316008838522b610a40488ae300020d9c83a408b806a004400087f715461b9c5258d2f030a1cf44ba838522b61f3c3e58391007e094412786b50d660dac64a808b08a611540098549021e0434158408b80220e148ad809100021fdc6c38ec7011502464278ac2811725d43e687cb1676080a01fc7cf07220da200bc035002200043fb8aa3070a456c3e78aff164a27146e28a4b0a7610a41c8801718420fb48498a371282082c5df91a8802f00441c28dc50022065c2b1401180421db40088179002e05ec154803f0e7634944e28af90a3e4f6c230403f80421db4008801702f60aa43038739006a3ac4010876d002205e43c58775002e05ec07c87250fea0b4c8d4823f0bb5005e01a80210eda00440bc81730bee022c00b803f01521b9c06287750f1606f40488110818b515c7c040918e7a14843e583e700f21b6c2a28f34807f00443fa80f8802f2a643fa89308023005c01080110a422d5c31c876d0f9a0bfa00bc021002203143fa852116ae1db43e68ce7039e1cec4da82a714fa005c6e085b2802300843b6809100220f941f48c210542031c01f813e818f073c0e5860b22b21a3201fc03500421db400883e90542308495d8ae3231e0f949fd87cd0fea07ac0de8a7d15361e5c2d984a1094616d47ee80c90d1a072c00985490a3e499c7b54011812200843b680c701221124010803f0fea28e43b68091039a02a41f687cf034e00440b882a11f8e032439b84290d1a147c07e81c500260ae467a8692839b008401f87f501524d0401080910eda031e5869092807f00d404880210eda2a8c06383a707360e445048a3714960df401f90cc818f0084048876d0f9a031c84984130a3218542b48a7b0c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84047805919823f7c00880a70f2e1e1c00e87dd109e10a402c8cc11fbe025c2ca81410dc61b9c3e38a9914ae291418183911bb105063cb8787003a1f74427842900b233047ef80970b2a0044010808f0282255452e8a3b14ae169434d90f50fae0cb419786bf1fba1cf43a482830f7e1b3c38e84d514223b946044141803a1f74427842900b233047ef8021011e16940b6814082e31c744d3416d865600445b08df11531056e38e804f0bce42aa0a0ca4b01a3326451d4097806a0084047801101a2029c04b8f290282169408f414180221f4c34d8969027f2ce4570411f8022026c83d8a4e8137133c0444097806a026c0918011148a292467e8ec1147628f434d8471099e3f9c04b8c571a1206b4199864d12a611ca068c0350042023c04d81231ba603445258a4912a22ac44dc817d147d03461c880350042023c00880a78f722e9454b409b8136027601a91c702b6292204dc0350b4a004404d8a451492254467e8a3b13ee28f434d8f2908e2133c04b8fe718ae06b40958d09178e19341998701183a08b204dc09b12d24bfc52b864d06562b8204dc69b0fae330c195836518ae293a04bcbe320f501663c387dd109e198c1f083b320fe16342a48095003a00840479173013a06840ce819703461a6461080970e6615bc39e8059179613640fd4059806a068c0d085f300b249a4a244059806a016479480111ba641945a2809b17be292a04dc32315c1025e2c68663109e1f741f0907f0f0e0ecc8b9809d032e068c1f48c210342025c04a801d0042023c3cb851d0e5e1a343e287bf17a603f408f86e30e3a09e46488123168a026c4dc8e08813b1e1c01083010c69016601a8a6b14f233a454b401d80b2213c3c387530e66007401091fb0b1a25ac04e948900261154a2f409d80b2213c3c38753003a47ec2c687330042164c291809d0fba02444218fe50c721a1414d80a704761c4440c8d2b17c64ef202cc13f003a0a9c3c387530e66016422a80130ab620cc8fd4059827e00743c38753138a1ccc02c80d11e5e1b2c38884c507ca14e484940d1827e034420c8011003a1e1c3a989c50e660164010808f26da14dc67983e501c60fb434680fd101641d454840d1827e106400880d10f0e1d4c39985090d4a008404788190f2e1f748e3816d1a5617ec7738d871bda05042d9416d806a00743c38753027e271439980590832008466680870bea20cc11983e50c6614dc849416ba77a32f466c40a78ea6029a09fc7870ea61ccc00e8021027e1c3c053c6c7014e3cba09fc7870ea61ccc8518509003a47ec423813f0022008404781578b4a17ea09fc021011e361c09dc63b263903463c387530e66008406885350ab6428c291870f15cd03463c387530e661424068808a81f3050461840d1803a1d4c3c3884723f5022e01a8021011e16941dd80110bf500763a98840802f008404780111f2629ea008c01122b61f7401a80d1002200043fb915b002e0e143b5845501162a641ca877515461f2c525813b003a0f941f1816b054201e425986cb046a2724510401d802200043fb80d101162a643e6801d092212d40cd401d802200043fb8a4b01162a641ca86cb002200043fb8a3701a200748ad8017070a1dac22a892d041600d400880010fee2a8c1c5915b002e1dac0458a99072a1e1c0eb86ed034a1dd44ba87cf0f960d2c36d80f927be034c3f78a7a827700d400880010fee292c1f6915b002e1e4c068801d04be022c54c8aa30f0e1dd43e5813b146e04fc4b389c9128228841058717125104fe01a801100021fdc8ad801715461e1c0eb86ed0eea4dca09dc03501a2004400087f7070a005c8ad808b15322a8c3c381d70dda1dd43e590930966145c79a86da81f31f2c36e86db1a72094441640d1806a00441c2915b002e1dac22a80d1194e02b400087f715461e1c0eb86ed034a1dd44ba87cf0f961f74525813f01f203f436d8d391f4620b207cc011070a00043fb915b002e1dac22a80d107ca1f74525813f07da329c0458a99072a1f3c3e6868d01920d2451b808d06a20e1c79040d180220e1400087f722b6005c3b5845501162a641ca879102ea34d484b83ed12d61f743658a4b041608bc09f8d17146d022e00880010fee456c00b83850ed61154045872d07c60fac1f687dd149604fc06881eb02e90346008838522b6005c3b5845501161cb41f187870d4a48ac16a80790e560342045c08b00220e148ad80170ed6115469a8b63039e0f8c150873101f1022e045801122b6005c1c2876b038a1cc4150813b2126069a09dc13b01a3073c0e6408b806a073c04581710022456c00b87870d4a1c8427080010fee2a8c0eb86ed0ed606943ba8975070a1f2c90186db049e094464784d706ea175c0688a372126149483a80be81a300d445e816d0022456c00b878703ae00043fb8aa302e21dd4901825107da1a9439182610e421dac0d28975070a1f3c63982210692080c3578ae2817f094412787cf0f9a1f2c0628c8f09ae13542de85d711f2243445e85810f420f644ed82fb02ae129406880be840703247ce80d3141229ec0f282a4839f00d4008915b002e00043fb8aa30f0e075c37686a50eea131c1fe408b8022456c1c280170ed6115404581cf1a6a2d8a0e7c035002200043fb915b1546073c3ee8318839f0fb40458011070a456c00b876b02e2) (ReplayFast.packedGroup 6 0x8601a8de90e3a096402783830042038c0738bb30b2a360442a8f090ad600c2073c383006a37a401080e30fba4d04027871d145e37bc07387550a0628ac0a281710a0e02543c484ad1e7a271408a41458ae219ba071c03501c61f7451c40e38bc228ac2f38a2f006a37a438e825907060d8c0718a31036200043aa93cb0026113ca1840e3809e1c747558f2f1a4e08a425789f1022a038c0ce814486c720642f380e781464302010c137002e4d0401085e718ca28ba010c0172682039c5138021086241e400040e7802e4d0400880e7145e37bc5b984670cf5039e00b9341006a37a438e8259009e0e0c5d985951b020d8c7848edd09b2039c214907906cf4aec0004021804200d46f4871d04b2013c1c190c101462ecc2ca8d811e12141c26c860f26ea183426140e7806a0e0c6e281150296039c617436386c60d963ee803486c71dd401a8011268220944118c4d15ae10a431c8a2700024bcc3c5850f25190c660089492806b00d46e94303806a1bea180c0350bb50bfe01a83ba85f300d41df42d5806a4c3a169c035124106f601a81bc856700d44cc409f806a027a158c03512650a9e01a82b2809300d402442a5806a5102148c035263d0a3e01a9364851700d47784287806a4f02142c03524bd09e601a932284c700d48d5423d806a492a11dc0350bd908ce01a83c4841300d450f4203806a2a3a0fdc03512e107ae01a885e839b00d42f841c5806a29220cdc035153905d601a885a82db00d45514157806a29aa0a0c0350be903e601a8a78812f00d451a4091806a281a047c0350e51022e01a8720811300d454b405b806a1c9a01cc0351551007601a8a8f154629e400b80a912e200441dd8e8b1932032c00e80011016101c01c852505063b447b687f10bad00e601a93c128864b3a00ec035002e02a464c80cb104e10a456b877525de167417c8a970ea6202c0888c9e802f1e5c3c3801d0072025c044805b002e022c40c8d2b004200440478797171202445488a7b02da0714037c71d009e01ba048c0f914e6353c0488a7481f303e454586e70d36202c61887d707ea1024203849b09460a0c59d88ab11f6143405b40f996fa381431e8b11101616cc2048407094626e405ec2dd195d022e01a8021011e1e5c5478aa3077629e401a897116f9005e0458021011e20648ce8b45017a2a4454c8d8714f6005c5108c1519ae2ce48888e8b1dbe0e9426a8130817b46745a28011017a03e453a40bda33a0044405840708122d1464c88071a561d2434d82830fae22ac70580b78bf618040d980bc80b7022404b8039003a1e1c3cb805b08f24db4399850901160044010808f016e361c0ab40b7802202dc010808f1c0a055a05bc0110042023c40c86e70d36202c2048407168a201c02b87490fba24941ce8233020a0e4401b81cc81171ccc284808a80b700d404480970072004400e8787016e05040fd80110042023c8ce819b168a0f244e280ad00b62a4454c8d87258e19ec34d85a50bf617fc35b81df051d016e634880b17be4964517904300b50506010808f003a00e404b80890f0e20643cb81eb02ea00d40a08a8e83f72a8c9e0880a83d702dc010808f0072025c044878703d6013c2f087330e3a07ec29b891883f7148c8a4828a83d700440b68bdf145e033e65e8a28816f0084047801d0072025c04480110f0e02dc067858705de0fb4405816da7be05b2067c021011e1e1c01c8097003a02243cb80b7019e20640ba41d7905a0774219836e839f1f7452141c58042023c2d28d870fba28245758a4a82eb00440ba8a911b0e4fe20bac17512ca2a2c50086e70d3616944058b61100e10242038a550e920a0c59d8e91138a22ac47d8869015a058402c850d0c0105d631d8c43128a31b450140cf806a2a3c0ba8035151e161c65e8a6a816f00d4010808f0b5e004405b8a8f15462a5c1dd8a1f006a25c406781c51fba3a2c0e784d519ad073e1ce88f70b4a05945f184a51ded07163a48c68819f169476f85fe80b3135402c8e70816f46745a28021011e00440678a911532361c510867b0d36169466b8b3b20ea481433c83a503be17ec2ff84d5016e149c09840cf806a0044010808f10160fb40e781c5138a023498780cf06b5071698e813b0389073e7ff83c7280e1cd20e6c6e70fae415c439824f1a7234242ab8784838b00446218a0916c227e20d3c2dd0d01066e0cd8a5d1c2a2a620cdc021011e305c8d04175806a050650383bb188503463eb8ba7160e16b436790028113050401c8d2f030a1cf404b801d0022008404787dd01a225d45488a991b0e292c8c985a507221a6c3738089165a1f5c26a81f7065e1b3c83a87bb06c6300c141416d99ae2a420a0c035012e2a8c08fc73d01a3004440340978eaa30ac04b84190f0e068c97340978eaa211c3c388170ee238ea048cc6900b71d247fc4059a0521e1201cc787003a1f74427805b00b202447f2879701a200e452e8a4b08560e4404b90590b2a134c51040398072034601a8787003a1f74427805b00b202447f287971492296c2158097123e4c8a01cc787003a1f7402d8059012200e43ee878700b202440684039909e3f9416c80110042023c40c8797072200e44aa8a570b4a1a6c373811f0b2a134c508824916360d8468485570f0a015c49240a78d3a1a7c4e04059806a10a442787dd003a)) (q (ReplayFast.packedGroup 6 0x1e411893468a8714fc3ee80a9070612bc83c8431019610541ab806b06a914fe04e838d01e2345420dc41b0ed114ee17f8391168d14de34d8779169506ee0dc81ba8a6b1904301452f886631aa293c63b1385148e23f87388a4305cc28f8dc70001147e2428732888f111c3c188248a3711fc9b74519997a080a039c48900e60d9a1d9c77f0ef90ace39983b308fe01e2087c10f021a0aca288cc6902d906862f381a11af5143e67b82bf0739140e37886ed041114068d983e489f740d424c44f9875a0e6227ad08112ed13c6282856b2155135e1689172899b0d5c1ad8235046512d640b84ab2365103e25a86c487973db45bc8602862711c417dc1df03b20bca10fc4d51c71073606683ba823f204c9b540a3812e028c51886e7002e28cc08f877909ae2e3a08fc1cd0faa1f3c2668a2f002e28cc0518a31012e0d9408f88030dce410c4a68359043e0c4c56a85c70d661e9c29683cb08ea11dc60082fa879714b40ec86770c0613ec2fd4313843e07342668a2f002e28cc0518a31012e0d9408f88030dce410c4a683590e821d0c18981df0546134447481d903be1f543e7860313ce37fc3d2840f0cee44e2189c0171466028c51887430e8207341b2811f1006253423a847705f710a41e58a2700ce35bc0c88cf91a2a28aa10fc1cd099a28bc00b8a33014628c404b86e7208625341ac830f06120c4410f87410f361e7c1899203171e07f427885df10ae230419781dd08f60bea278c4cd145e0d64320867e843f0c44184830f145e025c56a81f7043e22f460a85d6839b13345178359197a13c427a84f906b2133451780a31462025c373894d24062e3c31d89c3039913e61ac84cd145e18ec1ac84cd145e005c51980a31462025c1b2894d19ae1354109833f035206d45d6433f93ce23d419f91930f3219e2109ccd709aa1dec81a8f19182a3a2c77587990f56279c3ac821322d113d61ac84cd20ea28ba278c0a320863f9c1ac44ef8fae16b42cf8ba70dce0da412786cf11e6034459686b70e82276c25281df203503461b4824f192a0342266c0a320860d643ee84cd144e223c7a085a506b113360ff811f814628c400b8a3308d628da051c0170145033e3118b9f1999028e08f8a370022033c0518a2f012e28cc099894d0fba289426682ab145513361ac8097129a39c41fd89d3141a28a42ec865a823f028c5178849075e1f9451387dd1bae344c51282d113222ddc50640cf814628bc3ba80cf10921d6c6898f2d1679033e51b8011019e28cc3bd8779129a0d643288603100e1d1c3a290f50545033e06780a3145e047c2f385d913ea28ac7f081cd8fba289208fc0cf0eea07343ad811f0729073639a81cd14563a8c137c6c50d961c5c4ca41cd8976196c6c840cf945233941ac40238afe3f043d283090046133406786410bbe21ec340831303c23d3427840238afe0f647e084ef09d63d340118680819f15fc33f8e470625028e1ac80cf012e19d40108a33026625341ac84f9008a073427a8a0d0622028c2d2826f052a335c12386d9186a0af408444f586b213d4027871713ea078433a80a319ae4e9c33f44f989f2073633a84e10d4a0d640518cd709aa07342f08c4313e907362d28675014628ac0e690351e3216cc745843f024613f677588a289f30d6427a86750146335c26384ff0ae219e227ac4910976386451544f38d42274a13fc10f04fd0e3655881c5071a0822273c7a30a5e1e92002c6df2052215c0028472814f1f4405344518c8a114202ec05f00b90a4e191829280af1fdc02b44df8022393226dc09d125d134e04e8ca2816f1f5405b44c98fa61e3a088c9c5022113160be858680e701cc71b44c38bee18ba00dc5f7003505fe2fb817e898317dc291417b8bee19aa000c17b000112f630a8000896f186400044b18c3a00020b9c173000105e60bc8000895f185c00044ab8c360002254c6610001127e30980008933184400044958c1e0002245c60d0001122628f8000890b1484000447f8a32000223cc80300223592237c8030022202a235c8030022320a231c80300222f7a22cc7970071029e3e980a688a71fec4af4025804a26aa228c77713250bee34d82fa856b1fdc7fc405d80ba0ad2089c113069102de3e780b688971fec59a4027804e1c3209ec7d302790ef61de819a88931aec4f244239366032a18bc09d062d0dee008837a80331fec00c44198ff62faa1fec011097902962f080a487d70e6c7be43e780222d4a1f0d0ad02d90f7e38889f0871f1c2c603401f871e007a1e3c6e71659053e012814e878b2ae455643c18ff63dfa1dfc3ad09110eee01489ca8717009c4e3438580ee39aa1bec029133907061d681c081df177407742598e3a09620f8c6e303e10dd677781fa86df2e6c0cd436b8ebe108a1b1c6e701510b4e49580f8851b2aac101423fa68202a2114d08302d907a66e580a8833b260c0fd4145955e03e2099cab5012d03de6f3820881cf35f40084021873637a401a8383074e27d405180e701ee28a40278365268200845198ab51d96314469481e90ffa03f41698a2721160e0207bc0e7145e00d41c180a31a3e03f41c08be308521f3407b8b731c39039e051823f01ce28a437984cf2735039e11f83a713ea028c0108a33156a0d949a08ecb02663142071c60b000100c637984cf1eca3bb43c087830519) (ReplayFast.packedGroup 6 0xbec340402b800e006c1b28621000e46c40158105011200e417f81d30036028c310820303b20d6466b801b014646c475f869b06b2131c64e80910bc220447298c610412345431586291026082c02782a102f61d3428284ff0502170c7f941d98646074e3ee81c4839f085435b41bb8cf619e457d857d05f50416310801b000e008426d835903a61f3c5a0810503761f7452241bb9d7e16942e784d5167226c4214881304a9041600387dd020905362e784d5067e06ec0ec8bac820b001c8d88039003618840e9814d09b6028c01581cf00361884010800706b216942e784d516721f3c5a087cb20ea13841e480a3103216bc401845507d6134c0828c61042a17ac3a089db0ac223ec3678edf0b81074e00384db06b216942418358829b188400d8021000e0d642d284db0b9e131c051802b039e41d407e84e1236225b454a845504ba1f2c3e782211d7e00e459c848d140a17844088e5318c234544098a1d04162f0433c82a1009e074c2b8874d029a0a04282425da3622a544b683590b4a173c1e4869b09aa1f5c194825c839f0d64545869b159e0c8c0e744db8c42006c00383590c76136a26ec9db0e8227cc83681df080641dc81344db81460d64545869b159e0c8c3ee8b46891f100c4ed402b800e0d64310802b054f14640ab402b8c42001c01583591f6e1594247801b0c42008400391b1054e00ac3e78b4106b23edc05191b106b216bc66b90752442158c26a926b09a741bc086833f0189123e310800700560d6431d8fb680e31d0460f402b8c42001c0158071091e158c533448f8036001c01580a30fba0d642d28fdb265911560ef8bc080e30d646728a648057001c1ac863b0c42001c8d882a706b22a2c53285a5099e315c34d87dd1dca2d1a003c00700562a6c00d8119047e28e452f862101522fc40de8a9300e212ba015c02b000e032c3108542882f131c380402b803618840108007095e0b1483c8ad724ea4b7c0f782eb0ff60f0466b85a508a9001e00d8621082e08fc54d81bd0f2e2a4c4bc80a9147200ac27084af0b4a18ec75f83630eaa1a6c59c84830f9e08842468a0b0bc231847298d151026082c0038a22891b0784a1b930b05ba19fa241cebf1a2a204c2ff82a102a20fa222dc4830bf511567d5869b07ad01c63ff807085ab2f240e2402b8036188418b842b095e00ac51c823f0232297c54d8a9307de1ffc0388c38805710ac31082d5062e12bc3fd842b0c42006c010802b24ea2b5c83c935925be0bac41081ef1c8e115403883470696064468a8e951eda0ab417944558faa2f8a215c621095e0d6c20bc4af1a2a105c83c842904a9106e5ca8a4286b7097c54943218a2e1cca0bcc52102f21e2a18dcb8314c90c5e31081bd03d612bc68a862b17460b1c6a38ad685df3c7406542d58a86032a015c02b144d0b1632790c08587193c78b41d181fa046a07dc44f03a1025607d8094856f1ffc17b429f86b218ec4aa8a5914761754527401ba386006a0f7ca930862295208ec1f70715025683c8aa080d74c6452c401b80d6006c0788fff0bc242bc1ad82ef041602548f686211a2a08ac2e28491095a0c0c1ac80a719b241d407e868d02a22eac3e587ff0d6e295a04ac01b05de03c4857835b280e3ffc4c7829b0c4212bc68a862b0c5207ac04a90791d59006e00d87dd023905ee2cc8d6b0f221cda08ec621131e12bc0f581030b4a1fec3278ad70bf61dd42848ff0803742bc68a801b05a9011634d87ff056d006e4c78811053e188431581ef215e18a468a84af00d60b1429f8337019216fc046817b23da1824053801b023a3b9c26d8d6d0abe134c18d869b0ffe1ccc2468db1008a0c5c19582b7885613ba0bdc98f10220a7c0bd808c853710a484f8cc485131b9c54d414183ba0da2081ca93196a282a045c5a50ff641e4327903e80d7022c8f686211a2a01ac078841b1ffe12bc08193bd1c2e334c66c41039a2a022c053c2250ed6390a035c08b0fba040c04587dd00d5022e68a898f055a42bc314862b095e188429f81eb011603c47ff8095198a41e4549897914de2a6c5268a5f0c76169490287ff0656391c3b080a71fcd02566b782a1070a024c3b9817f09821532045c08b0129040e85782d51a29025668a8763215e18840a085c5134a0c84611835a81173454315898f0c4207ac3b1829f011a040c04a909b095e022c31d84dd091e14242d285fb0ff6097e65e8a6e82f71884257817b1a2a18ac4c781eb020607bc857854f023a116c00d81d082071e2c6b991770a3a0a6c009408b95264354532406ba3da188402984af00d6157c6b6863b056d01ae8f690af0c5634542578103184a01ac04682630116097c14482c307d2427c22a817e85ab0d6c115835b04620b522b2ccbd14cd034652c9319065603422afc93514b10b164c788130589156e06580a90a8710c43fe8b7304050b16162855b0c42150a2adcfff012218848f682030152078465484ae858b18842ad898f215e02240e2855f1a2a18ac40987f304120c0c89682c50d36351c58d4563997a0d622afc55b131e07ac1ac81c50122169417f8aea8ab7071431091ed040602a45e484ae8a9f1d5414f898f102634544a4826300d60b522a6c78b2321151e1d389f9005a282a29fc6290a7d15161d28a228a871f740f5898e8a7f150c29f83831c763ffc1ab835501e6))) (q (q (ReplayFast.packedGroup 6 0x3a1447790571672175c482891504821dd44dd84210ea216041ec41c9864643645d386a30e3e043420641598932243c18a410b8ff61a2451f40bf88ea442c238404d83f202a408581f90152001c54d8aa10df234ac026869b167501360fc8a9b017e056452f80a9000e2a8437c8a7d1a5625e40bd84e10cea0724026842f205a076451183010d3639c46018275023228e459083ef179e3f2413e4275875609d44b941d98df211741888504809b02a437c897909c219d40d68e870b6640b42018a39092210b418885df144621ec0268ec9171e282c26385e70382013c94841c994be02a437c8979198a2934816832b11de06b614f87411375056652f80a9000e2a8437c8a7d1a5625e40bd84e10cea22640e4877b03b2288c1888403068610bc23a81ad02b1100e1f9902b08ed0d0e2eb84ef00c609720ecca5f015229f4695897903b210bc8168c030686046451c83ef02250d0e34d86f9075625cc24d827589460a0c27a87ff0931076613086750ef602a437c8a7d1a5622644bc84e10bbe175c43d804d243e128c12e8e871d9228e40ec8a0a8393297c0548979198a2934816832b11de358c60184ee817f07e405480bf021708fc2a283a70722282c0ec8a4c817f0f240fc80a9000e2a6c55086f914fa34ac4bc817b09c219d408580bf06021a6c59d805d04ea288c18882470522120c0e4427581521be453e805d0d3634ac59d8a4d079225e427086751006098413a8a3908060d0c0e48fc91f8a0a8c14188c511be094c328835300da30f450580c901fa179c1d88c3688070c244a9840305210726183902d09dd02fe003817b03f22a8454d810b01521be453e8d2b12f2138433a83010d362e3c73880eb1a722cec4e1805d0a2e1f3c7e488ef1382244c7e280be82170f2405486f914fa34ac4bc84e10cea200c44c81c9149a1dec0858a39093209d48888a23062205742eb8307205a0972085c77b0d3602a437c8a7d1a5622644bc83eb06863f147e484ef0506237c328815d187a1e6c0858956868729f4695897916423eac24683430ce109d620a8d1d2679057613a815d08e9072605486f912f219d434d877b0a2e1f3c7e488ef0bae09740e4902c8a2f25e4590906b065a13244168f27093114163a1829089ff195c59b429189ce0a42277c6030bae0a8c4ed84a319bd136e4468ad71eee2dbc243c60311d6177c34d859d1f561f5c1eb813d0936252c243448f9ce222342ce8ba91eee180c2ef813d0fae1a8c580875883f3136c0fc41fd83fa094a0e4c4290391030e2eb80c310ae444c2478bce89b71ddc0fc8007246e2a5453b84990ff6226468d87830c0623ac24c911108a5134e1728c4c8473126c11c44af864e215a246c49b065204f41dd85df090709d4816425d920a09720bdc17b05f30be405443c3882a0f0a17cc2f9033510ae62680ca879b41e424c43c39a26071e15081c686cb1f5c86e8b2e84fb053c616417b82f6001c53e8d2b18a60d943ad86c5011e09f4689436582f6001c54d8a7d15420c5c537433f872230ea18bc69b1eb2133c347417b82f60be63bb81f885ef175c174c97d13b61e8a14fc9bb12fa1d0c148cb030f4909764ed82558b0225f43d342458cb2346c78e82f6840f1ff468d41938cb23bfa0bdc007032629640bd875b139a31343ba873324fa398c1058bf1146607d611a808e82f7001c0bd4193800e064c0fa81f995ae12620faca77104230fc53441d98c4a07020c9c4990ff60914412417b94d229dc8918a9482bb19440acc1a9187900ae01b85de8037344c27d823712f5001e00d800702b200ac25d875b1bae09bc9ae402b805618840ac81570a320d620acc0070c4205643ad8dd7199a07aa0acc02b085618842ad407185220822015c01b0056028c40c86210042001c0ac8071097605743ad8e630fde09bc04f820b0e6a1dd43b581a524ea2fc452a8a5914220c441c48fc104d615dc1238249060e214a0aeccbb0eca345416886cc80e3056400d802b01461884010819302ba076493a83591f5e0fbc3ff8071020a0d2431d85a519ae3bac0bd87d683b3028c1ac83251f5d05760c9802b002e05720c9c02b002e056400d80a306b21884010942114aa299454683ef069201c40828fb7174e25942d28acf13a6315c59c86a3015e0f14239417b8d4620b20aec56314d10566015800712b238fc68a402b800e0c5c3b28ccd02b200ac003831700361884257815d00361884003817b00663eba0bdc021284229541f783cd0e2234ca0aeca5f257e2fc4388819282b3001c18b8765199a10aa09ec32705d100ae3108007062e006c3b28a2f095e32f46668a28800f00ac3ee800680e31ffc0ae947a805701c4003802b01120d64065869b0ffe169417c4105885a3e12038c02b0036001c05183590c4216bc01080711516295c19283ef06921f74082400b83f2081c0058759062224744f387a309ce1d42082ca5717e20c944b48ca1148a04146908371027904161f783250ffe2e9c3eb8bf106922fe41ea85ad0bf205640fa8c430f5222847984071800e1f740bd40238d36008c3bd857f00e214dc082417b8056006c44786210042001c051835906ea005c0e981d90b4a0dd400b803902f60d643ff8df082f70d642d78a3b053e18ec66b907509c205ea0ecca59148e01ac3ff813e83a73edc52183c3027d05ee26a84d2820b) (ReplayFast.packedGroup 6 0xb0c9a48f6d16f21e0c30182e3119a0b940ec87d7144a22041b440858d361b9c74a8cef0fae1f9c301407b800e006c01f80210586009c3cb8803010a1f2c3e687cf15c601ec40e881f087210dc6d78a3f148a0c548ca80430dce480c151899b22260bd646282f480f7006c0428ae30f9a009c01f802105861e5c401807b04aa291451286e71be6300c18a81a39336275a03dc01b010a2b8c3e68007007e008451f864500f6173a042c027000e006c01f8021058602147b68fa5034610e421b8daf1d2a177c3018a45062a1b9c34d8cef0fce1f843eb82f7843a431c09e41a38eaa20943ba84b1056502165398a8b148628bc34d90d8807f009c16c8cc5000e006c3cb82db066e200c16f82f70f9a1f3c3fe8a3b14ae25541c892c5007e09446f98c03010a20ac745878105f6068a042c6490c96021217bc02705b236ec00d8007004e0b6416d864505bd0b9634d86d5067e2912171ca3b14ae25541c8869b088e209c324864b0bbe09a43eb8881189109a63ea8269006d0b7e7d88a8b1486295419591d685b729cc51f8b9314a10b663aa8179082a0fa425884ab28450b46539803314a1006631f87fb00320f0445681358b3e04d2055ca73147e02ac52842c594e62f2451f42558c8a01ec71c423d9216160a0f5c1df032205a423b8471120a0b7c2eb41a380ce13448f341358b6a06247c940b59eda1f5c58480b90cfe07842394085810a0bec46d80be809b041c7664027803606f40f58027040604d412a80b5196e013205ac01b03d6095459e81a3001a009c003823d016a107a12ac0270112001c07c819b0036080c0fd81bd05fe3a2c228423f887610e42774135804e066c00d8777037902d61688b76804f006c0f5802701ce1dd41a786e3000e0034010875b167a068c1f681bd016a04d465b8c4d009a4fdc52c8955144e107c18a82ad058e0b4429e8b770f2a108c16c87ab204d039e3ad8b3d03461cd439982c705c502d64b282c4804f00e400d81eb037a001c40180e700422d1416d82e5047e095405a8a31062a0bdc411882b17ca2d0c3e7843b05f215dc30180850f5624fc4be80271192100461942f7862a192432583750f9a1f3c40f8d2105ee0c2422f84e7132d0bde17b8f4d0b650dd63258649062a2094a0a82f905ed0c56941947685f315f481342f7a41225f41ec840115c902d6003801b037a039c01082db03d600e4172823f016a095612a8a74847f0b6c01c8b45152a08fc51942f5a01a094a11fc69b14ee06fc5a1922d047d0b9600d81bd0eee039c00d81bd1d96001c780802105b600e45a281eb152a06c41728f1d14b212c425591b31ae10b963c187810c96206c4108cef20da300c3f0423f836206fc91b8be31d1637cc17287cf232a0b7411f42e59eda121a16dc039168a0b165398a8d1f6239a413a8a2e81cf006c0f581bd000e0a7c16d80e71e0232da073c0e71d2a0b1216dc01b03d60a7c0de8e6915ad03fe3ad87350e66265493e8e62816b006c0f581bd0df232dc14f802105b61be473d8b69016a20ac745843b08720bda05ac6f91cf62da43258def016a03fc40f897d26710b6e324857717c90b16073829f1eda00cc31f90351f26205422542c386ea253214fc4b1095638ec6b8425592ba1914446882310562f9407384391cf615dc0108a2b0c060fac07f82a2847f0bec33f40f79d163c9414140b58df20fac7bb8f6d204a33bc30187e10fce51da026c4b509622d7a00dc007003602d405480f901ee022402691fd012e032c34d909c816b02d400d80f715360d8c8fe8a39047e001c53e89790f2e200c0268a5f02323a1c11089d70842266a120c6e71405050e8638098816b006c83f8fa9016a03dc8fe8499078250540938603119a050c21882c503b30c941f78f8f17e1050e2cf91fd14ae289c7d59111028502d607b91fd000e28ac1cd8a751a9e41fc7d48a5108620c941f78bf11c023c745fc8c9507aa0d2410a80b50bf20b6a0dbc1b70a65057e24d871f02be2aec7c941818b3e51da0a1cd1309f616cc156849b029d03de24c91fd0eaa215483f8b3d0286343407b8d1282f71ce426082d11bb5050e42a82f5030104ae3738a3081ef0b4429e87391bb61302026d07f003501061f782e4803703dc00d80a90336032c7d48456803705ec026814301ee006c020823f07363b2c9ad40418b1e4d1c312804081ef006c026817b0eb60a7c1e180f71bd20e5c04b401b85f2050c026817b09c219d400381d912f229f4550801b14be1bb424c8b390256288c0aec31100c6100c0ae83891f82139c14890c90b0210b458f412b8e2e163c7558a3904162fba031c77b16721bb4188840302ba175c45a89050482018c1f8825508ee0af40f18271074604ac36c905284830a0c13e84210a81006e00381d914fa2a844bc804d0d4a05ec27086751006126400d824114721bb459c87751ce20a7c511831121a63f042738581120e242447e813d289d0a7e38b8c0484fb40bc58141d983b23ea4161849884eb1bb424741f989a63cea0ecc499048205663ba8ad6828701340bd8143006a0274454838c8287050c0ac4071819622a4038415985160f340544143809a05ec0ac81d9149a050c38b8eac8287297c0908eab028628e20ecc159198a025424c4159809a1d6c352817b09c219d4003880309320f0c0ac8a7d1542293451c86ed0646)) (q (ReplayFast.packedGroup 6 0x60458085b309221b14387871114ca2864093941511ae124c43a4019804201ec3fd863f16b20f040198019145629d474a8c430cf6112c0ef8465115a227434d80ab0faa41a2055c5ff16321f5a03dc7fb12ca29cc5178a8b0782167c7d58b010b6a16cc49b849b17e21c7c457813514e6444451781810b3e1fec7d583c112ca194ca0a84190c060b3c1414051801a0144054801b040601ec037c0330195014600680270036001c0288a7d1526167c0558545074e2ed45058a9b162201bc53740ab801a001c0288a7d00362a4c2cf80270eaa16cc24880ab0d8a1c3c12f40ab801a001c0288a7d00362a4c2cf85b3206a25e419b8027153637cc24d807b14be1ffc5e380ab0bf63e4c33c854b0a1a02c447f40ab8ffe167c2d9849b1be62c4460a903512f21e5c31e81eb0d361f5c27a80b31136241474980dc80f7001c00d8051001a29f481a80c9008210541ab83ad02050146006801b000e0144060801b001a01ec0f7907880f7003420a808a80a31fec5398b59006610a45288b6d02a22eaa020c07b008200340138007015629f45268a390b3e16cc2488e631e5e082c387871118e603fc1f68050815701ec006801b000e0b142cf80ab018300cc00c40ab8ff6290c51784370646322c41286d50fad01ee006801b0182009c0208bb5071a00343cb801b000e01ec53e8a93149a288c2cf85b3182a12447318f2f04161b8c387824914de09b413584e509d20c1437080c70cf101ee03d800d0ff6009c0208bb500360f249d988270c7e336203dc00d0036001c162807b0032290a03dc007001a009c0208bb5071a006c16288d10b3e0f043fd843717922de450c9181216e0da476686f5282a16cc3e9832f1dca180c23d875880830034013801b000e200c06d80410ffe01ec53e8a9b149a167c5fa407b879201ec055863f0b3e2a2c521832b0231036e01a879702d225e453e8a9b149a28e42cf903506c60c8c06d80d3022616cc26584010946266c14188870d6905a603d863f14e62a2c5218a2f0b3e07b208cc7fb1be10106006801b0082030610182d501510106006801b0082331452f8b5914a90106006801b000e105402080c114fa2a4c2cf8c430b6a282c064900b24d2501c1f48cd5032e081426140c18082003400d800700f71fec16293a10362106a020c027082a00343cb801b000e200c020897914fa2a4c54d8a4d0b3e18f432083910b6616d458884a30192402c1ab81eb04160f1c4cd8c03221e0a6c0f09407076e282a020c00d0036001c3fd863f0ca619544b28a731516290c2cf869b088e00fe2ef82690fad0036013801b000e00fc03d800d01820fdc02080ca818301ec38889cd1a4e12c41ef4041800e009c01f807b001a006c0108a5f14aa289c9a2920516860102028c7ad16790106528831512aa48cc3ae878d0086350426a870f0c06177c09e8eab0546082c80b400d801a04843878db508fe49f42228050807f00fc00d82ff007e02a4013807b05dd00fe013807b0f2e006c0038803008225e453e8a9b14be0d8c01f8021023228e41108e8507de0d240698957133634ac6f9403f80360104549800714fa2a6c1b18027007e01ec52f833703820674217842d01823a2c0fc81a30cf215445c740c180f6297c216842f066e2a6c1b1869b0f2e200c25884ab00f20ab40638b8f0aaa03042eb81a311fa241403081df0e9e2f9c0b440c78ab2031a0e0c041007e15141d381c11415067614f8a7d033a204c6218a0b075a0b020ceca9b06c6300c03d8a5f05b20cdc4bc87550f2e200c0ce8301171e155432381a3048e093412a419d853e1dd428f84b10956204c03c819d05c211d40f08a0b075a0f3c1aa419d8ab20cdc323819c8083009c01f807b06be1e5c00d80071006010421881ef25be10e421d895514a207640108a270d360c5432280850f9e20747e4822124060a8c4cd83d305e9021634d86e71f3e33bc04285df05ee1f820ecc07b08622944218807b0dce0cdc21d8439268a3a2c0ec881d171e07e6745943d0345076634d86e7066e3e7c0d1c4b10956261c0ce4041804e01ec3cb801b052601040fc802103461ff46b0844305b22de41e588cd03b228c4601819c8347200c52b8a2712aa1b9c601906d04623f240d142318dce33bc5bc8f6d282a1f820fcc2930082009c01f801b03f20e941d382db07060a7c0138755189a1dd428f84b10956204c03c835504620f3c9a342db80f628444fc81c1895607020fcc07b10063b3c0fc419d8bae226c0ce87b3050637cca1b92b483f30cdc52b8955180607e47e49345168620ac745878100ce0c4a0fcd345104d047e1f787fd03f10106149803f00362a2c00d8007004e01ec52a8fb1104e313408f8021008228ba08fc29f096212ac4098079023e0e0c1d283550462286208fcfb10d36300c08f8d5d0fad047e19983310faa259408f8405075a2802149c02700f6006c0038a731d9e294203dc75502f212ac8d983e9054201462588078807f009c3cb801b000e200c01f897914fa2a4c54d8a4d06c60e4434d807b198a297c601832b0dca264412782d904aa01441f787cd0225095612a8df305250b660ef83f308e10a4e1c5899b078d095634d87e3124624541e386b709461d3a03dc97905b228e41c8832320ae0a4a01fc01b000e00fc03d8cc505b6008416f82e30ffa095451d42e3911e) (ReplayFast.packedGroup 6 0x31c021867b0cf2154417d40a1801a1f740038019001a028c1cd800b014e0d6451f905701420d240bb84550c762ce482a8eeb07f10286003800d06b20064051800b0736029c5a0905714ee100405040a780320034051839b00160d6440c87d306460c9419380af062a40d446883410fba30545238afb014e1bb46ff40af801a00640518323000e51a2005c00d0fba006400680a307360d6400380af12ca29cc7db828d151a290c2cf83230fae060482b80c51e4e002a062c00d06b2167c013801901463d9c069820b0c0a16da005c00d06b200640518323174e167c1cd80270d4a200c03888b90bbe031481b894103c6300400540c5915e003400c80a306b20fbc2008161073a142c30040af803200340138359015721243f283af1a1a1d6c0738d130f220b1c0bd40a78fc20c1c8954027801a005c006800706b2006405180270112066c01c87dd038a00d407c859f06463a14075869b03f6044c4eb8183160216cc1f789db0776132c465824f1ee901ee57d859f0b6618ec83a8be31d8e010c2398f5306f9009e00687dd004d01be0c0806f1f5601463eb804586520eec0b140278032011400680071006005c01080a306b20b0c01c80270b3e01445458299148a2a5481a8c1515f6415c58085b30bbe165c30188b100e21ffc0c4807b014318ec0dd407b8802345c1088eb30eb211f42fe4071974e32c43eb4051804e44440c0859f007201c43e587cf1f6e088481a8c1500ca2c042d98937123a126c35a874f15f6267a013c03914e628fc53a8a7708aa0c8c82b805115f606ec32080270bae1eac26e86810f4e1124234846d06e20d22038cfab00de1f5c1918a4707d627aa037c7d3222208847d5869d00c7053c070834a808b00343ee800d06b2001c02280f90b3e022400c80a3038a0c8c0ff82b71be1014610e840118e5011600687dd00320034051839b06b22064003801703fe223c15b8039168a34ac3eb869b148a4eac09f40278c7a14d200cc00d0fba009c0068359000e03e42cf81c50032080c17f8aeb012201440228ddd00e2055a022c027001a0d6400380f90b3e071417f8aeb012210540228d9f03360e3410483110aba082c124850304d501460138019040600341ac800701f2071417f81fb01120144104801703360c0c34d821f00c607ec075806f0e8606ea037c0eb043e1a6c22e877923ae324c087820f0d69018e197832d00c61b3c3a180f680c70cbc19686cf0d6a086407b4051804e022400c800d06b2001c07c859f038a0bfc57580910d36014483980ca80a3009c0068359000e03e42cf841515e649a2022c00d000e0f6a013c00d0fba009a020c63b20ea115470d8eeb1149009e00683590082167c013875b0d16005c35280450242234402890350b66124463a8e630a1208d404784e119ae41d478c863b178211ec0d480af087e17ec2fe818d094e1ffc0b088b311f101465218a5507220cac0e94045801a0d64020859f004e1d6c34583370792105457680a7044a15743b58013045e16d4399851d0a2a02b4064850900f213340c2812301ba226c45590451f6e18ec33d8fd70bf90106003800d004e1a2c00b8a3f072229dc0a28a7312ba0d6440c8d2b19ae41d431d8b3909aa149c69e9329129e09cc5288a15082a0c446c1855c807f167c3ff8bc715f616cc24d88d12222305434d89770fae0ccc3ac89e708aa0ba2019c69b0df200cc66f86b70e8609f41c580631f8100ce24d83bb0d9e0c3c1f881ab04b9009e00d8019001a005c1ac8007004e00cc4b48a8b152a29d45228ca114ae167c1c887ff065640d43eb83710b66305457d80408067009c00c800d066e001c019800d06b2167c02288d10b6616d424d803f14761ffc5e38b4718863a2c7758ba0807f00341ac8017008a0e4460a859f0b662344373869b007e014457d80eb0bbe1aac31d9075021a084c062405194b21ffc06840458b3e3edc5218bf514a900ce00b833706b225745398a77147e29441c8832b0089009e00c800d002e0cdc1ac8007004e2a2c54a8a7500662912020c7d309020502019c59f0b6640d413d84e10c76415422a8ec7008613f2013c0270032003400b83590b3e0cdc019911111a216cc2da8c1509360324805820b007200fc5238b4715f63a2c775869b0ede267a01fc0390b3e16cc2da88d122222c441e386a70b3e18ec82a8cd71e32115459d8eeb0a4e037490188a10f3208f2019c0270032003400b83590b3e25945468fb714861be4793869b01d62cec01f4027801a006440c80071a56005c1698a3f072229dc539895d06b218ec1788b1720ea04340a680c480371f740064019801a21240cc400d800e006c013800d00a2006410180f90152010404487fb0c7e00cc06587551046209c3ba84290156036a020c0a9012e080c0fd806f07921fec31f83c1160203fa00cc0510036010400680270eaa001c401801914fa167c2d9849100f61b147318711132a4afc21e853d01420b2203dca7d152628e42cf85b3206a034c0c08c1512f21e5c54d8363222224dc5f8807b01fe1f2c3e786b50442266a07fc59f0b66126c7d58147026901ee31d8a928033001c028801b001a009c3aa87fb003201ec31f8b59104610a43ba80ab01b6030416840db82221402055cd271aee1c4407f407b800e006c0138755001a014400c87fb12ca29cc51783c10b3e)))) (q (q (q (ReplayFast.packedGroup 6 0x447d680d280db001c01786e7168a01b407b8aa680db001c00886e70d3601b451b8a2f01863db4063406d8022001c37380a10d363e7c3cb900f15223db430180990b4e16a4036875881cf004482340df8912038a04cc0110d361f5c7d58329000e00445538975084e102c416402f802200bc1ac80a30dce2d1404c8d651f5a015c56588c90e920e7485f80e6813300bc0518011000e1a6c1ac85a50fae0c8c80e400d8022003439f8f0a805f00bc130809901be00e45a2846b017e2a8206fc099005e1b9c5a280df01ef118c51c40e780221b9c34d85a51f561f5c191813d09aa3424814825281bf1e5c13080bf80221b9c050939d0d36030c06d9007087643d416580be81b7004437380c7a1ea0122061c0110e962b744044099800e004434d86e7154e28dc4ba802f04c202847cf8099153e45ec5a88b87104606e421b84af018502660038a3712ea1e5c03680110d361b9c7cf80a11a360262036c0070d361b9c4ba8327042a01b41108347165a1adc0c8837681330044373869b07ae3424380832302a900be04c8463005d0266017919d20860262057c01108320e4a04cc01114723e7c5068361129a346c87a89de80a300443ea8333081620b42de86031ab6240c1338758805f001c008869b154e4b1c5108a3712ea467400783e11dee02847cf802f153e45ec6ce8b51170e2724411847b03720264061402f8022001c51092c71dee14c434d8f9f014228dc33a85af0f2e346c2de891d0e9e1004185910f005e01440968270814f00447af40858f7e428c399405180be085c185893f069a11dc19481e322f2037a007c00f00a2066c04b8089000e4d0c0b640718022167c0384051800e00440078051145629d453d8acd14ed0146003801100a201be9ec8a9880c71a8c7e0825280a3003c01c805106b2028c1cd905b0022001c1ac859f153e060c03740518022001c9468051159a403c5504051800e004401c928d168a45ec54f84db154d01260088cca801f001c0078049003901160038011101605b2007c0490042001c0078a7b1456005c8078a7c801f001c008804900a2003c5ef8a98801f005c0248051010a003c0228b4100c61b9c0534085800e00444ba8aa7152250547b683150109029e00880ae808b1f4c3ea86e70089018e3e8869f0d3a37cc0314051800e004400b8a37129a28bc5188a3919f63db43a5880b1d2a10244ef404980a2022434d80f9012e031c0ab8049014e03562ce80d8814f1ba434d80f90faa029a063c05101f2025c04480c701aa03e43ea833d0672036c003816d01c21ab42db40e18022203206dc00706760ca4193869b01f205b435b80db07761d2c4ab40db800e00446b2816c818f031c028808901aa03e206cc0110fad035600891d6818f001c00880510112025c0b68fad00a2025c04480f9018e1bac003816d08f20ca419387d50412022407c83bb0b6e0c8c0e287d501f2032406c80910bce013c48883b10296131c07e85d2818f022404b80070b3a1a6c022816c814300443c19400808b004467787d71f5a3594022405180a229d46a780a1018e001c4ae8a2b14f6298400886e71f3e3eb406880d388f2277a068c0110cb2209c0da8d1e8143014453a8d4f14560284063c01714f90286003801114f61384373895d273a3eb405084790b4e16a406240a1800e29ec4ae80a0818b019414188f90d9e12940e740a180221b9c8808f9f1f5a1f5c7d5840b06460ca441689df0ba61c04239821b073e0352028c01700a102065c489b880a3020402880a1153502ae0b98d2f02f102860038d5680a302040508f2901561a6c0088f29168a01442ce8faa8157001c95c8a6d19661a6c053c01106c9028604080a10736179c2ca80ab014e1b8c8ce804f122205c428384d917a102be67780508157001c09b8011000e1a6c37392b9154e02840408cef0fae48b420583230156098420b89108157001c34d897514424b1c0a140a181420202053cb45014d028600380a1154e25e450586e70742029a050c0a10dce00446b28b451f5a06ba053c01119de1a6c028c0111f5a35948cb82830fc60142050c007002225d450492b90dce1a6c3eb9301245a3fd424d813d282a177a040ca31010228e204fc6b723260af408e4081800e004451b894d00163b4487a840b13be1d2c1e382bb101101ee008840b09d900460038010804f1594545401b94863274500401985ce0e3a006ca471fb628ca005c59d1455001e0068017001a1f74005800d0032028c0e2801b01960fbc003401b8016071400d8007801a0d64003800b01f2167c0138019014616cc7328c728037009c00680190146002c3ad840107920d6400380f90b3e0714191803500363a140cd867503f61a9440185b30b6a12441a2809f00f6055c24e8493054613444cb814f11a61a8c1278201052e02044f38bfe80f7009c3ad86c5003200341ac80070e2e09bc21e853d0a72330460584c28037002c0138019001a0d6405582028017003400b801b00320034051839b00160d64050859f0b66124481a80d3182a3f4418a80a71682009c352875b1cc6027c1058347015e01ec2008c1520ae1eac78c40af801a006405180a70736002c01383590142167c2d984911682398c105834708020fb45f8875b013e40d40698c15062a20645238a5920ae2bb40578d390f5e15241128012815f) (ReplayFast.packedGroup 6 0xe5407d80d30fde01ba07bc00f08c6028a05ac7dd001f02d407b800f02ea061a007c0f70016003c0928141022604340f18275021d04ce4498d94824b0d7c231800b129a04cc5198ecb0fd2050c21c80a702f2018e449839d029a48b409288c700c5003e007800b031a078c09f818f8c9e122a0c6c00b08c6003c480848a830f002c10b802082eb403c0058daf028628ca09ec311003300647df8290801f002c0de813d0016003c0de413d8016118c5178ecb1a0d00660c380470032063c2374019850a011c053813d05460ecc3018d9502ea006209ec6590279061e3a3830d01c20aec220415b8aa6020a09ecefb025904ae85c80a705e503ee12483fb01b21de413f836c814b13cc118409785420d9a018c2b120ea061c5e0402182860432007c1a90539002e00b8031012e00840058035072e082400781df01f207ec08c8797192e0b4407d80ca801f00c40108097001e046464b8211019500c600583b9027a28e40108675001600d41af8797024637a41d280a5034228a426786f301a200c432b823d0a65029600583a51bd2048c09e8a390226008433a803506be1e5c0078a310256029451484cf01a200c432b91010a6502960ad871d0c46029209ec39b00150086010804582320a1c02240cf8352034c018c0d100610086010800a8137239c6b080488017005c005407d8de6026a034c21720f1002e005806900fa118c0c6407d828e03fa034c00b00d20af435284e1019e04f451c81131456193c7c19079186238e421c843b00f904f609e905b01fd04f606784630282043c327907902d20a7c09f84390876135436985df027a03520d0c70f0b2a179c0ad8911009e0ec42b587131dba01e40f381a083bf187c31183de836b167c2378099080e102411e8127078202bc30185310a5622b40bd85b8834b125c02382471eaa1b8203ec16909aa01f20c6ca3921aa28a20a3d0d501a5047e86a8a4e822f061483c400b801602d207dc0ab00e60a947e38366801703dc0da806901f625345158113001605e412a823d09da0ab41b340fb80d20af43a9811f00e64f4400981a5015606d433a879708c60504087820102d208f42de890d022e034c12f86f3279a08547b8858509d6124c4bf83c5023a03ec088411780d20af43a9807301561c3c08b814701f642c40c6411782b6077a07dc2b9002612a40f2811701f5056e2ca815a823f047c5db80fe823f06d413d8113021e01b40c2811e84f7305c13d894d1456289c005843102f2038422190c900f509ee64b8296836b122c03441618dea1bcc5094147842e06d2034c0f700d228bc807810280d30b0c13d82d300871e5c11e801182c206a41008069028e38e461f813f00861b4c00842d3857a1a943cb8cfb16d209342378161057e403c0bc823d0bae2af444d8531221a16cc2dd81e1256909ee13d8a2a85a32fa44dc42c3858603de07b80fe8587048415e82d1058628bc2318102858704840438775027e04dc31f842905850b4616582bc859f0ad463442cb83120b263ba8086858f12dc25e80788423122c054864f22e61ef410841b3836604d215ec01705790b0e25e80ab210d0af600680b5812e02a480781188023004405a415f8022057a0e4c01103910ade008845a856300445d542ab8022106a003c0070a2109d60088274853f001c17e429d800e0c6214dc00728210076003801c8137004404d4299800e107214bc00706f50a4e0088b08851f004438c428d8022172a142c01116dd09ee00383fc84e700445d74271800e15a2137c01121f1099e0088bc684bf001c9ef40258022009212ec0070d790956008840a849f001c8be424d80223db211ec011282908c60088fe68453004468d422580223dda110c0111751087e0088f168273001c09c421d800e137a10dc0071e6d08660038b7e842f001c34b40158022005210ac0111cd9084e00383e68423001c158412580220492102c01118a1080600392b883ff00449a441f9800e0a720f7c011055507b6003900883d7001c6e641e3800e45ea0efc0070f690766003891683a7001c41441cf80224bba0e0c00715a506ee008929c837300449d041b5800e0a3a0d8c01118b506be00391c88357001c9f641a9800e48a20d1c007050906760038f5a8333001c94941978022493a0c6c00726010626003934a830b001c96d4183800e496a0c0c007045105ee008904480d3001c0344179802243d20bbc0111ead05d60088f7882e30044835416d802240420b4c0111da1058e0088b7882c3004474a4155802227820a8c0111b75053e0088b72829b00445c0414780222ef20a1c01116a105060038974827f004441141378022209209ac0110bf504b600888268243001c0ba411d800e292a08cc00702d9044e0038a368223001c504410f800e29ea086c007153d040e0038a9081ff001c55340d3800e29b2063c007084903160038a9881330044403406f800e2882036c00714b900be3a58cc6801b001c008806f000e004403680a306b200bc00785af0dce1a6c04c8b45001a2a4454f81830046115466b85a50c7613543eb814d065239ec062400d8dce02645a2806d0022028c1ac86e71aca1a6c0618c9701ce00f41ce84d111a61f740068a470faa21cc10a824f1a720da410082eb052d026600b806d8022001c0368039005e2d149468829037a1a6c7cf8f6d2462)) (q (ReplayFast.packedGroup 6 0x41601c8b450442081c46e8105152903a6074800a800b002c0068005156226140a48151176a00341c88a3b12a2291472f8a3f008b1a6c0224151801602740be8ab0829300344c2853b02a103b60be800a806b0e4408e4005801a00d400293470a8a01c40c4800b001a4d1c1c1818503321b8c0b086f51d4e13dc6938a1100f203b40f38149022a33b403f4199801a4d1c0c281230f2e2e240b483a5047a28540d289b902ea284a0c2cb89001a05a41d28229047a284450d8603203e05e4017407180e2002a002c00b006a0d7c006838304c2061407f83a7022205f41df80af021e034c12f80c51e5205a406890530d3600120c2c00b006a00340c281a116ca06643738bb5031906660058bb5001a0e9c5c489f914060ffc0cc41a18016061413080350f2e00341c18123077e02bc794867503422a6c5378d2b14fa133c9e6869b17c62cec81481b6834308f40d08a7514ce08840d2c675048a16220d0d227171206660bc8245009106361d38a02830b002c006803502fa151c2454035801a00d40c28189874a01ba0c2c00d006a15141d28c65143105ae399873505da11fc244825b23f50576005800d02ba4d1a01ac03501fe040c0c2814e81370e9c120403582d600d40a68bf6806b002c9dc8035176a4a5a01ac09917121a6c3a58749014248b401a809b14e63574022416b801a057c1d38a0b13f239bc500415f801605767ff824f1d8904ae5c489b921aa298208bca230752282a082c3ff009102960078b45153629340a98a7d0d36030c0b885bb232e092a03fc70f1a6101ee2c587890f8501b60bc803e80d70f04095403f8b3a01ea011cb4f15ed003601f8023001a01b408893b70fba047202fc4d5105a08b443e4033881a0362011c117007e04340368141001a0d6401180d30fba029408e4023801600fc08b800d004601b408686ed028219d41ac84e100d6043c59c8033018a22a40ae806e8067003c59c85a50d36444413380d5066600cc02f83f30b6604140af406b8016008c01f806b00e33b1426b8ffe80d7002c0be8198807f002c08b800d103200fc03f806b1a5605ac2d9809909221cf436581f50d8901ae08b807f007e00341ac881900d64d846958b8902d616d42d98ccf014e070404c80d7019a124439e82bf0ac20e7463a88b100e21424a3383d1016d05ae01f931a80d7002c270807f001a048c45487dd1932045c0358955147628443768179014e311c124828d01df0a8c883406b94b201ac50e93e9148d00fe08b816b007e03bc2af8ee719320622052c32b014906264fc8a4f0c6e28ea077c00b007e045c0b5807f004600341ac8715011e01549de85a518ae03f40778bd882d701fc01181638976002c2229172807f1f740064023807e008c006811102060d643ee9055023900fe0068359263a008c01f413b96ce002a01fc1c10276310a01ec1bf148e32745024023801a0d6401e8103004600fc020ccbd01a500fe005800f02060d64454811f021e066481a835f182a0102011c03d022e04343768103028200341ac80c5007e034c10d8bed004500fe06286ed020601b41ac8163007e043a0b1c00b0b0e1f740cc403d801a00f40b183590fba05aa0b1c11700fe00f40068359023e02640b18cd91c2e46840538b8902760ac4167850f1dbe1a8465841638016026439e8819075a34ac0058359234204ec1f6813510a20d5208fc00b01e20aba089c96d137229da03fc117037500f60058117001a0d640dd82350e2a026439e86cb09223264089402780fe2a32010c027007a1a6c65e8021148500f601e8a68822f005c00640ad899e2ce405641139c322942057d1f9001502b674881a4808f26e44fe40218b4a01f2006c00d01fe06140108047001a045c07f40478016003407f818500da014402380af0016043c3cb80ff06be053403786f508863c7462681630eea0e5428f8733035211fc322820702ea034c12f84bf279a125c64380ad08e5011e005800d01fe06140368051008e02be5da8198808f002c3cb80ff0e1201bc37a84431e3a058c1ca8ccd0352034c12f8645040e138c24b8110801b4ee4023800d1932255452c86ed0286029c3f48439015d011e006804714be0fd46674047808e32640068955036a2942023c051001a32643a98ccd023d00369dc804702262e240928c990019061e00586e30dea1bb437b8a1c801b48cc52c823d0019049678093f68227011c10f848b037e1ddc0c44047a772002c02381f1024a05d4028404780160494089879700a22e245da8175008e048c64c86750f1a48cc5288245047a05e432b84ed0b2e46d4137417580161c3c1b58366824b4ee40288121024905365da800a824b002c04c81890e7a1dd45da87350e660bb48fd870f2145044e2458112808f326433a8a1113f2293c122823d008e133c0b4888a82274ee402881210595030608780ff0182040a07bcc7d04f902d603b917281471bd450e405180a2050403680ff018a1a6c78e81170352122c0878201008901469dc92970dce1a6c0618b45045205e4024404581b2099c373869b245a0ccc12a8df3088608e402840358132295444889ee801f0cdc005400d82f205dc03d400b808a02d401a800f01460d6400580f70282043c08e859f0646415c59c88ef0392177a005c0b5006a003400780a306b2002c07b8141021a047419185a5014a) (ReplayFast.packedGroup 6 0x2c3cb8123033204aa04bc001012e0654052c00b000a125427c4097832a002c00180050002014402a83ad09f201d43b3809304763fcc05582b90a46025c1ee80c6812f002c07480ab01ca0f941a88dda8127002c25e84f8810b1d4c0b5405180160edc057400380021e5c091811f00a2000c0c2407180161d4c9e8836b1b85000e0288001000a008c08f86a50f2e042c0078123000a0f242cf8b9919f6333c15f8179157a000c298852b0b7205ec058820c80a301440ba800080a30004002811f0f2e048c02181850002047c002804300461e5c024c12300a20b12021c00b024222a43a980e9015601fc0b580e50e361e2a011c00b1a4e13e2000c049018a0004011810f01a608045884023809200040628023031201bc07f8181008601c410b812d0c9e062403781370eea01c424f800b023a01bc0028c0901d234bc055851f01fa4332038c4e1024600141e4835f040208f434d84ff04aa175c2ef80d910ee012c007810f0282097461880b3093608b444a81f704d9010e0248001021e010c08140018016012401180ff01e2000402a80710bba122c034800b075a07440a540718092000407f81030306053a000c04901fe0014000808500e201a2042c00b000a00040788049004603fc081863f16b2085c1d681cf1359012601187970246021402481850f2e025a024c0a5010a0124005800522e6188c30f841105420f8c2f7809307d21dcc6a5817f09810296042804900461e5c0918071030a025e8ce80da810b002c0248005015612541b390932871016e055809707d101263cb8123009202940d08023009202940cf88710242016c0738a9b14462934634869b16361cf43ba808481cf0124052819f21aa0c6a052c023009221c43cb80e7014a04cc3cb8023009221c407380df014b048c54d8a230a8a0292073c00b000a03c405dc00b096e12f403c80ab07090126011879702460014270804912f22a6c0f48a230a8a2a4c07380a5000218ec7ee8f190b4a115409a854b05b9029654980e712f229f41098fdd08de05e4017828310f2241c05d86b1041e1f8c2d940498046013c024919d168a41e456b82eb10420aac63481b90b4a489c08440498f2e067c091919d00a20122027c0df026501265a28a1514ea29cc126942f06c2039c0a880488003002c07885e10b8a12dc25e84ad00f24a2c11580010709008e052802301fe013c092800b02fa043c2cf864f03390496005804f004603fc05283bf00d1013e01180ff014a048c081804f16b210dc067404f824a008e00580a50f2e048c011817d009e0614005817d0f2e048c095404f8016008c0be80a50f2e048c027815d0309013e005871d0b2a179c0278507092205f470c805282bb002c0be879701b7048c5a289b914ea0f0491380da8047002c05283b70f2e048c011846f00a20fb47a48a7c8047008c05281a50f2e048c028815c834b002c1db80451e910686028815d14f9067e0058199808a3ffa0c2c979137229f2028c59f00a1008e00580a50b0e138413087970246020401140a5800a029408280ff0206053c092818381fe048c0a9c35f019d053e10b814e824b002c0818587021e010e02180fe814b00140528105801625241b340a5824604140c181250266054c54d8a7d14de1bfc6788409014904ce00280e301d3002c055813281c70014055804507d24fec1f2842916f611846ca80e303961dd4074412580160edc00281251e91060e08280050292037c4c0415f8016089c12b40df800a02ac15c80de82bb3ca45a28a7514c229cc6a79227273a3e1c12680a113be05464488e8a8293002c7ff8125897a424a082c00b0b0e041409289791536293453e821302f23f743a4839d04d216740b64125820a1c74090800b000a02ac0998005015604941f493fb07ca2dec23080e303961cc4074c4850e5e03a415941338552308484987570a45041600585870e3a1384130879704b2008c082828902420014055812507ca10a4227801309124a040714125801600148498591000a02ac3ab847f0f7e038c3ba89e8820b003c0918b4501be2a6c695821302f21d2c0b68c2d1be60e7405990c281bf0114063c00501560f94214844f025a004c31c80de808b0fb4237402392ba29f453a8a730c8a02fc096939d08ce10ec21c82930cfd0036011896c800b003400280450fba0272022c00d020a002c022800506b2003411a8715018e00d40878df7035e167c0648386818f002c0228715046a031c092800b000a0d64006838308de0fb4789835c824b49840064105818e2ac2022c00d018e00d4022836f252e1cfc00680990069031e3ee800480a71b9c53a40518b6600a44dc4045802e00160068045156201440298005018e06242a281870eee08145c48657014e1fa409940c7874a2872029c00d008a05745584045801600341c18045013a014c0828df72122060c0cf9099018e12fc7b040c780160034022809d0b1e0412029c00b001a011404e8383020a08d46fb858f212206bc85980f300a6023436880c6820b0034022800501870e9c09c4045801a01144c2800506de1ddc0ff4045801600140af8045046a37dc0d780c90d96124433885bb024901160af8261000a0a6c0ec8b89008a030c07f40458b3a041402280c4820b239c08240c3801e167401c8179020a2a6c5508b750d3637cc06182670715))) (q (q (ReplayFast.packedGroup 6 0x10d434d824916362e2c3bc84d500560552033c00b000204341888141000a0f248f8903100cd01f6036800b0b4a000401180c5023a04340a0869b01d601f406c80d3065a0cbc0be810f1e4e020641684c880db00040058023021a0d6407f82170285008e0058001004601b40f687dd03c501b6005806d034a034c04087dd21aa03fa040c023001601b4000810d034a034c22f826106be0d6407f80d1038501b6005800100da002c0628023000204341ac80ff0292080427f82250452177c463808103c607b2040c26100460d7c005800103c643f41e381f304a5008e005800100da008c00281b500160d6407f8001053a12540d440238046002c000806d8fba03fc327829c8047002c0008023021e0314086812306b203fc036818900de0c441128201044208a42ef887b0b661284358804b052901b6005835901fe0004011810f018a0d7c08682610402088411482250bbe231c2d986a701b2078c0fe90fc80470014011800b018205ac03481490fba03fc03680db02b209c2036c00b01fe0d7c09180ed030a033a02ac0c122e601dc0288108801700340058098801b000404f8038801703945c4800d0b4a03ec3a2874708de025c000808100162ac4072800d08de2e2407d806d024628fc41b8054801b0394040800b17120d64006874700da03bc52681ef14f903be5c480010356044c0bc86590b3a03ba089cb89147e3c041fd400d80022e245588aa114ee28745239185246e05e4114823d21ca13b2005c0e5001a00140da8525001603ec3a387dd022616942378b89012d044e07d890f14f903ee00081230225002e002800d036a125400540e5810200340058001023e023c0ba91728103003439e8021800a000c0ce8020801b03943ee80e510320454040800102462ac400680370e7e1d1c98a8a451436169441b8c47049203ec025826b065a21e445f80ae806f003454a8a1d148e0ef43a5874900ae055434d8249124a1b7c2ab84d50f0a00dc17082eb20620e72072c1150102000439e80052552039432780c1027e1dd44e281b10046036a08ac00b00020d6424581d925522e242ce822102f208a4051874701df089427640a3952a1d2c4ef40818016000407689af014603bc1ac8b8901021cfc0f78a448103048c04040ef8146000400580ed135e19d409181eb25522e2421b839102f204b47c18193026e4324141856113c622ec18f40a38002002c07689af01461f74072c001135e048c954864f040a0202051c00b000a12541b38c2d01e603240cc409f9f42069403ac6ed0145015615f895d14ee28fc50a84090e8a009e0778c468043010c0d28181037e04aa005c0010246008400580550b4a009c04c8113171211bc3a2874700da025c03a8a72812f048c2da819100ca0e74481889f1b6e025a03aca3f13e60fea036ca1503de283a013c027004206ba013c02100aa00045c4802680ab0d640ca800b8042000409187dd037a015467d800b02262b5c3cc8cea80ab00043ee81bd0042027c0c3819717122a347348a730872304c036400b80021f740de8cfb0002008401180050fba027c0da8125001601d425984b900aa08ec0478ff302a20392005c001000a1f740de81970852027c09281b50e7a002c0118f730a360e042898114824b00140dc814f036a010c1f680e10e7a1b2c259815f01c9027e00081bd18ca074a010c19f004204940c5811f02ce259450c809f1485059e000811f011e0304634846f0e7a0fb4207816720ea432c158418b8002067c0928039001a009e0c580270131062e00283c918d20ac4018846f0c7616940c588b1057e04d42958560824b0d640ca4021833e03040008005033a04940c280f3004212f20a4c149000906be0028003035e010c0d2818107da04ac070873d037f1b2c93e84b3212e0392000c0170001027e41b8a64801f003c04f400b990e002a0ddcbbb001506e6848800a836f133400541b589f2002a0d7cd9f00150696454800a83432adc005419d8e2a002a0ccc7690015059e0b3800a830b161c00541838b1e002a0c0c399001505fe564800a82fb1314005417586d6002a0b5cfff001505765ec800a811b023400540e581ca002a0a9c6f700150546593800a829f37dc005414b9292002a099c7b1001504ae648800a824b49a4005410ba67a002a084d28b001503f6131800a80cf003c03340f3a126002a078d0950015039e741800a81bb003c19a40db935a002a063c0f300150306078800a81630d5400540af801e088a052c3570015025e00780dc8127104400540698826002a028c23700150126117800a808708d400540418756002a011c3ad0015000e1db800a8003010400180ff028e00140008003008203fc01180688083002c0208003000a0004028806f0282010c0698837092a13e408e404380460652020c0030002010c08180c1023e0102021c0050002014400180430ea603fc0918153024203fc10b81370eea05aa001c00b000201443cb8123000601244bc8a2314de024c05289b914fa138c04b40a5812600040288003009229bc5118979014a025a049c003009229bc0008051144625e40498097906e2932049c049000629bc54980050002025c65e8092812f002c1d68a7d08de0fb41604049832a002c0248097000600043cb812309c604aa024c097000600043cb8121015e01241648ad6815f) (ReplayFast.packedGroup 6 0x3c0008023037a25e45058a7d154219d424585a516723a440bb8179014e25f414182a3073a175c4f38f531ce20a4438f810118ad008e002800f000200dc53b895d13fa050c0118025085229cc023c495007703cc1f283e302e6508a01bc00f000208f47738037091605e401d87e900d500ee0008025140900de0008ee7047a000c0cb843b00421fa43bb8205006e008c142803b027a286201dc35f04c2060c0e18dbc806f00046838a008043000450280231519003e00780370329003e001814d001e00045b485af0f2e00145059121007619d400c80210e1e43ac70c403b8002282c00186a51526487c0f080990a6209bc55e4037801e2da40bc80df199e33ec09383c11c320afc11e85d70a620a0a00fc00103aa10d400f847107da03240db403580ee0144078402980861c440dd85e5173e031c084400f800600a4007819480531d4c0a6800514fa219c00c812114e63414042400f80061d4c0a68797000a3334004800f0cea219c010400f8ea6333409080870eea2b5c1ad40098156006425e8121010e421c227878a80070024001800f005204340008111021e0d64062803b028200d433a803716720c5c0d6877b068500ee2cf8de4806f0d640008353022100d600080090222000c087800f06b2040c70d90348053005c007c009000204440628003021e0e9c007810d01fe050414e81e30d362e445c3922d043a017411f81db01ae1734097400f8012000c08780c5001e001400c911101fe0f0434d80a1245a16f4481845280330d9c049805a801f1e5c00480ff0006043c08180c501420042001c009018a000c00683590d360434000811102821f742d28e91023a0364075832d065e0202006c0ff03c604fc0c781a88007000c004801701fe03140008111000a0f2434d80a1245a0f04301859711d6003403785a50c9e274408d80d9017203742298135041e14a40fc400d802e000c002814b22e603fc00081030c7e0a62001c0050006002a004c019001e0d640048099001a26ba004c005001e0024000802901c20fb4015820b280e3ee41f18b2d148a10a45018a1b04920132015c7dd01f900a60048001268e2d1400c800f06b200a45018a1b152a4c540bb80a71d222ce47df9209073a3d4c12388c1015e0e8a014c009001e00049a3801906b2206439f87dd006d006600b800f80320004007813900124d1c5a28e91004a288c54d92a915420c441b090d3014e279c7df82a2804b3a442d280050792046c3278d5b09fe040422582b7026a23ac286806104e50066000800f027200245a2802903b216740bc9347004a19d400c8a2315364aa4550836106fe03dc6814019800204e40048b4502f208f400c9227007d00a6007800900022d149a3848b004900660b48a1b152a43ec18887e900310096000813903a606f4011c1e104de08f41bc400f8012000400780230b4a0094006895d13fa29d450a939d051d0096000800914fa288c54d89791416045c6188c2d0d36128c24d80d7019a059435a826506a62ce4017860280470014055802500460d9a012c00900024d1c5a2800f009e29f45118a9b14162a4c90f8c2d02f21a6c6a09205286e035424d80b30261008e0499438801f0014004800b001e0264237873d07da071c8b940218002288c50580ad14dd003e5a28005013211bc1f6808b15362a4c34d87490569002e25e80ab01e60fa41f2940701fa0dcc058400980120d64005800d8b3e00141e4846f0b6610242038029206a026429880650ac2240c458817b08fa056a005c00b0012005c53b846b14e90026005800903b205e42ce8b45013211bc9548421057e08a427f8893007e028c3bf8d94801300040058b4504c200143cb800f00120414074802101c62a4c4c08d2b1536282c52681e1224e37942708fdd1be6069a004c001168a00141e485a5206a333c0238179080e16cc04c80cd0a62009455e80650ac2002410a816d120622c4041855500190086130800b00022d143cb800f000a041406f8d2b1536282c549921f0b6a37947ee8df31622073434f8b3b0179003e00089fd14fa003c53a400d8a1a02da005c0990002002c3a287470e7e280c4b4800d06b216947488b39031a1f745228243020e1b5c26a8033065a0cbc4cf882d06123efa006c73f0f2e4aa4783890f0916074a005c001001620641ac8017140a25b454a874b0d36169406c8b391d220e9c02b892500b21f745238107065a0cbc0eb84c880170984000800d0015003e1d380be801b003400080050296003c0c687490d360e9c4a29173056a2802007c00d168a16bc130800100422a6c50585a50e961d2434d805716723a4406c892500b205e4017839d001e180c47b84a5099e40a2010c261017e1694327803a801b0984000800300172a5495480c312da02fa001c00502960b1a000c00d001601b402f802b0046047401a8001021a0504091845f000601bc0f68837188e1de402580d2800700ac00180e70041017e005873d004201bc036802b0046047401a8001021a0504091883707f6034c3bd8779188e012e08f804b021e21dc79385d680430084015c00b0046000401a807d00de00ac0868d0303da1544062811d02820924596806702aa2e2c1078435065e017a033c001001604343418cdf0a5a019a015c00b00fa01bc0008023006a031408e810d02821d043a180670866)) (q (ReplayFast.packedGroup 5 0x4e0008753199a0a9a008c775027d003600080cb001200b40544009801a0044005800d00120652005c00b000202a456b8001011202a400187810f06026423784090006001401782290c05002e006800b0023000400c801c80170034005800d00320004054800d002202441018b55038a010409982c68023030405d400f82f20a8a006c003000232640654005800207ea001c119000300440018001002e01d2000c01106b2003400180430002003c0a2859f00061b8c0028d8f15e60422008c001000601d400680030dc6054c0ca4001801a000c008816100061b8c000800502ea1d4c693807f27a21b1c18e80f300f2012403d816f02fe004c1f2844f046500460a6800c801f003400186e3000200140ae8069018e06dc0a980751e660582006c0030072005c000800f00223b9c00f8003001a014c22c846f01320afc7c18c3102f21ab455e401f8512000a008c0030dce0312006c0030072005c006400f8006000404d400d832a000c01c919d1e5200140a586e30082057c8b98121008a042c05280c7011a34bc03c83210b221f242df827709e1000e008800f021a00040888003074e00341ac810f0b3e05041a98b390fba047408390530dae00cc26a8171065a07743ac89e70db9000e000801102220e9c0a0800d06b2000c00b810d0fba047431b905501a6058c08140118022001400683590006000400b8021013a01140db80c926f20f942148cc10a922e2481a89fd147e29dc63d8179003e029c898825105e500863ee800c802300340018001000a004400d87dd036e031c05a815d1d7a01e402882a1006a0b5c140802a803702d40794011801a005c1ac80010fba027401e8ee702ee029c0bc8561054622c400885a51d22006c5a3863b0c9a041c4be8c5713ce0a4200dc00d06b20004621801a8023000400283c900622802007c017001b003c07f800d021a0a7410e842901fe00140d4890f008d00360078003001a1e5c07f823d000a0534008801915ae051c3ba870f0b2a01c2008c10f01fe0044081400d801e0034010800f000a000c014806f01fe00040888141072a333412f864f10d9008600780210002001400c8218804300140048002801f003c0018001013a4d1c00281b90706010c07a80f0801f0654000802316d216bc00780050792008450581bd1a562a8489080a702ee0a0c45588fb006e40d459c8e19059a05ea01bc003000a009624a803b089a113c03980128043008c5b4835f001e00840938ccf19f6025470c82bf0a62224a010cb6902f208f401080a70fd21ddc0318142804308f40bc800516d2008401f8495055a101c079807901c205cc7ec90c88047) (q (ReplayFast.packedGroup 4 0x1cf400380f900863a8c36540058006138400680990002000c00582090a0600441c6801d003619d43a28747000e33fc1ac81c5001e213400583110002000c002800b0022071421987a502f2004a007c73d0eea1ccc284800f0002000c002800b003a0d64008838d000e03e400a801913cd003e00080050006002c3bc87450e8e00440e2800f0a5d006e00080050016000c3a2874706b200440e2820305fe41547458026801b000400b800701f21c5c75181a0800f0034000801d000e0d62006c0010012005c008873d003e09e4006816300aa006c047823302ba103c0bf400d8002005c00881c5040600841ac9055001a024408f81568043002c000820900220e3428181c501520a2c3bb884c803f000439e8017002207140ce813b0122055c00e83590b4a321200ec00100160044054828b02850066001859f0366519a00bc00b0012000c00081a306b2022439f800680231f74008401385460a44094854b02690046000800b002602a43bb8011002e2b5c0124017800210ac05440138016000c0008203185202a2008c00900021f740d1400d80021462005c0090002066a004c017000202a40058009001a004407c8013000200647d981568033000c0a6870f0b2a01c43ba83b48027000400e80118002003400580090152193c00980110fd5) (ReplayFast.packedGroup 1 0x180990012002c000800502ae1bbc00b8011038a1cf40038209071a023c18882491b061b1a003c001002e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466175 : (runProg 6 (evenMask 217) (s2466175,get4 s2466175 0) p2466175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h51 h58 h59 h64 h110 h117 h122 h123 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466175 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3129 u53 53),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z814 u145 145),Z4024,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u32 Z1492 32),(R (R Z2301 u46 46) u173 173)⟩,⟨⟨(R u7 Z295 7),Z3359,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z4133,Z995,Z995⟩,(R u1 Z1650 1),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u43 Z478 43),Z3666,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1158,Z1848,Z2662⟩,⟨⟨(R Z630 u69 69),Z3941,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1369 u89 89),Z2033,(R u51 Z2823 51)⟩⟩,⟨⟨⟨Z35,Z3231,Z35,Z35⟩,⟨Z868,Z4046,Z868,Z868⟩,(R Z1529 u96 96),(R u110 Z2367 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3417,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1039 117),Z4164,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1707,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z526 u107 107),Z3821,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1214 u96 96),(R u117 Z1895 117),(R Z2694 u115 115)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3962,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1391,(R u57 Z2072 57),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3257,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z900,Z4068,Z900,Z900⟩,Z1547,Z2386⟩,⟨⟨(R u65 Z396 65),Z3491,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1079 u150 150),Z1742,Z2583⟩,⟨⟨Z570,Z3901,Z570,Z570⟩,Z1275,(R u70 Z1947 70),Z2765⟩,⟨⟨(R u71 Z720 71),Z3982,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1423 u96 96),Z2158,Z2907⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3316 u96 96),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z4102,Z951,Z951⟩,(R Z1585 u96 96),Z2412⟩,⟨⟨Z446,Z3559,Z446,Z446⟩,(R u7 Z1120 7),Z1799,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3921,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1333,(R u71 Z1994 71),(R u117 Z2787 117)⟩,⟨⟨(R u32 Z758 32),Z4002,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1468,Z2264,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4030,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1497 32),Z2317⟩,⟨⟨(R u71 Z302 71),Z3376,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z4139,Z1000,Z1000⟩,(R u65 Z1670 65),Z2470⟩,⟨⟨Z486,Z3691,Z486,Z486⟩,(R u32 Z1172 32),Z1852,Z2666⟩,⟨⟨(R u6 Z638 6),Z3946,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,Z2042,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3235 u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z4051,Z875,Z875⟩,Z1534,(R u110 Z2372 110)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3427,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u117 Z1048 117),Z1718,Z2548⟩,⟨⟨Z530,Z3854,Z530,Z530⟩,(R u57 Z1226 57),(R u6 Z1912 6),(R Z2698 u115 115)⟩,⟨⟨(R u7 Z691 7),Z3966,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,(R u57 (R u43 Z2080 43) 57),Z2888⟩⟩,⟨⟨⟨Z162,Z3293,Z162,Z162⟩,⟨(R u51 Z907 51),Z4074,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1553,Z2390⟩,⟨⟨Z421,Z3505,Z421,Z421⟩,(R u70 Z1093 70),(R u43 Z1748 43),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z576,Z3905,Z576,Z576⟩,(R (R Z1292 u58 58) u154 154),Z1958,Z2770⟩,⟨⟨(R u71 Z727 71),Z3986,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,(R u43 Z2183 43),Z2911⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3320,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z958,Z4109,Z958,Z958⟩,(R u32 Z1595 32),Z2424⟩,⟨⟨Z453,Z3603,Z453,Z453⟩,(R u7 Z1129 7),Z1812,(R u51 Z2650 51)⟩,⟨⟨Z607,Z3925,Z607,Z607⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2002 71),Z2792⟩,⟨⟨(R Z786 u96 96),Z4010,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1479 u89 89) u125 125),Z2268,(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u110 Z3198 110),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z4034,Z850,Z850⟩,Z1512,(R u110 Z2358 110)⟩,⟨⟨(R u71 Z310 71),Z3384,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z4145,Z1004,Z1004⟩,Z1693,(R u110 Z2474 110)⟩,⟨⟨Z495,Z3756,Z495,Z495⟩,(R u32 Z1181 32),(R (R Z1878 u5 5) u53 53),Z2686⟩,⟨⟨(R u6 Z650 6),Z3950,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1382 32),Z2049,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 Z3243 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z4056,Z882,Z882⟩,(R u32 Z1538 32),(R u110 Z2378 110)⟩,⟨⟨(R u1 Z373 1),Z3446,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1063 6),Z1724,Z2560⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3868,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1234 57),(R u6 Z1924 6),(R u117 Z2742 117)⟩,⟨⟨(R u7 Z700 7),Z3974,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,Z2126,Z2892⟩⟩,⟨⟨⟨Z188,Z3301,Z188,Z188⟩,⟨(R u51 Z916 51),Z4079,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1573,(R u43 Z2395 43)⟩,⟨⟨Z428,Z3522,Z428,Z428⟩,(R u70 Z1100 70),(R u43 Z1757 43),(R u51 Z2604 51)⟩,⟨⟨Z580,Z3909,Z580,Z580⟩,Z1312,(R u7 Z1968 7),(R Z2778 u53 53)⟩,⟨⟨Z735,Z3992,Z735,Z735⟩,Z1434,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3325,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z977 u148 148),Z4114,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R Z2433 u107 107)⟩,⟨⟨Z463,Z3613,Z463,Z463⟩,(R u71 Z1144 71),(R (R Z1825 u44 44) u164 164),(R u51 Z2654 51)⟩,⟨⟨Z613,Z3933,Z613,Z613⟩,Z1354,Z2011,Z2797⟩,⟨⟨Z792,Z4014,Z792,Z792⟩,(R u32 Z1483 32),(R Z2272 u107 107),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z4040,Z858,Z858⟩,Z1517,(R u110 Z2362 110)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3390,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z4151,Z1032,Z1032⟩,Z1699,Z2486⟩,⟨⟨Z512,Z3813,Z512,Z512⟩,Z1196,(R u117 Z1886 117),Z2690⟩,⟨⟨(R u70 Z670 70),Z3956,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1387 32),Z2061,Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3247,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z4062,Z892,Z892⟩,(R u32 Z1543 32),Z2382⟩,⟨⟨(R u1 Z382 1),Z3471,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1073 6),Z1731,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z560,Z3897,Z560,Z560⟩,Z1270,(R u110 (R u70 Z1940 70) 110),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3978,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,(R (R (R Z2142 u46 46) u58 58) u170 170),Z2899⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3312 u96 96),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z929,Z4086,Z929,Z929⟩,(R Z1581 u96 96),(R u43 Z2401 43)⟩,⟨⟨Z437,Z3547,Z437,Z437⟩,Z1110,Z1773,(R u51 Z2613 51)⟩,⟨⟨Z590,Z3915,Z590,Z590⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1978 7),(R u117 Z2783 117)⟩,⟨⟨(R u32 Z749 32),Z3998,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1453 u157 157),Z2260,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3352,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z4120,Z990,Z990⟩,Z1640,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z472,Z3641,Z472,Z472⟩,(R u71 Z1152 71),Z1841,Z2658⟩,⟨⟨Z622,Z3937,Z622,Z622⟩,Z1365,Z2022,(R u51 Z2812 51)⟩,⟨⟨(R u1 Z802 1),Z4018,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2289,(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3158,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z4025,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1493 32),(R u110 Z2304 110)⟩,⟨⟨(R u7 Z296 7),Z3372,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z997,Z4136,Z997,Z997⟩,(R u1 Z1653 1),(R u110 Z2462 110)⟩,⟨⟨Z480,Z3670,Z480,Z480⟩,Z1163,Z1849,Z2663⟩,⟨⟨(R Z631 u69 69),Z3942,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1375,Z2034,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z4047,Z870,Z870⟩,(R Z1530 u96 96),(R u110 Z2368 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3420,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z4165,Z1041,Z1041⟩,Z1710,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,(R u57 Z1220 57),(R Z1900 u69 69),(R Z2695 u115 115)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3963,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u32 Z1392 32),(R u57 Z2074 57),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z902 51),Z4069,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1549,(R u43 Z2387 43)⟩,⟨⟨(R u65 Z399 65),Z3495,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1086 70),Z1744,Z2586⟩,⟨⟨Z573,Z3902,Z573,Z573⟩,Z1277,(R u110 (R u70 Z1949 70) 110),Z2766⟩,⟨⟨(R u71 Z721 71),Z3983,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1424 u96 96),(R u110 Z2161 110),Z2908⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3317,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z4104,Z952,Z952⟩,(R u32 Z1589 32),Z2416⟩,⟨⟨Z448,Z3560,Z448,Z448⟩,(R u7 Z1124 7),Z1800,Z2647⟩,⟨⟨(R Z602 u5 5),Z3922,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1334,(R u71 Z1997 71),(R u117 Z2788 117)⟩,⟨⟨Z761,Z4007,Z761,Z761⟩,(R (R Z1476 u89 89) u125 125),Z2265,(R u123 Z3083 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z4031,Z845,Z845⟩,Z1499,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3378,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z4140,Z1001,Z1001⟩,(R u65 Z1673 65),Z2471⟩,⟨⟨(R u43 Z487 43),Z3692,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u32 Z1174 32),Z1854,Z2667⟩,⟨⟨(R u6 Z641 6),Z3947,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,Z2043,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z4052,Z876,Z876⟩,(R u32 Z1535 32),(R u110 Z2374 110)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3441,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1051 u69 69),Z1720,Z2551⟩,⟨⟨Z532,Z3865,Z532,Z532⟩,(R u57 Z1229 57),(R u6 Z1915 6),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z694 7),Z3971,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,(R u57 Z2081 57),Z2889⟩⟩,⟨⟨⟨Z163,Z3295,Z163,Z163⟩,⟨Z909,Z4075,Z909,Z909⟩,Z1560,Z2392⟩,⟨⟨Z424,Z3517,Z424,Z424⟩,(R u70 Z1095 70),(R u43 Z1751 43),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z577,Z3906,Z577,Z577⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1962 7),Z2771⟩,⟨⟨(R u71 Z729 71),Z3987,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1429,(R u43 Z2185 43),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3321,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z973 u148 148),Z4110,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u32 Z1599 32),(R Z2429 u107 107)⟩,⟨⟨Z457,Z3606,Z457,Z457⟩,(R u7 Z1130 7),(R (R Z1820 u44 44) u164 164),(R u51 Z2651 51)⟩,⟨⟨Z609,Z3926,Z609,Z609⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2003 71),Z2793⟩,⟨⟨(R Z789 u96 96),Z4011,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1480 u89 89) u125 125),Z2269,(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u110 Z3200 110),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z852,Z4036,Z852,Z852⟩,Z1513,(R u110 Z2359 110)⟩,⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1005,Z4146,Z1005,Z1005⟩,Z1695,(R u110 Z2475 110)⟩,⟨⟨Z501,Z3757,Z501,Z501⟩,Z1186,Z1879,Z2687⟩,⟨⟨(R u70 Z664 70),Z3951,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,Z2051,(R u117 Z2847 117)⟩⟩,⟨⟨⟨Z88,(R u123 Z3244 123),Z88,Z88⟩,⟨Z884,Z4059,Z884,Z884⟩,(R u32 Z1539 32),(R u110 Z2379 110)⟩,⟨⟨(R u1 Z376 1),Z3449,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1067 6),Z1725,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3870,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1235 57),(R (R Z1926 u46 46) u166 166),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3975,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1410,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2893⟩⟩,⟨⟨⟨Z189,Z3302,Z189,Z189⟩,⟨Z919,Z4081,Z919,Z919⟩,Z1575,Z2396⟩,⟨⟨Z431,Z3524,Z431,Z431⟩,(R u70 Z1102 70),(R u51 Z1758 51),(R u51 Z2606 51)⟩,⟨⟨Z583,Z3910,Z583,Z583⟩,(R Z1316 u89 89),(R u7 Z1973 7),(R u117 Z2780 117)⟩,⟨⟨Z739,Z3993,Z739,Z739⟩,(R Z1449 u157 157),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3327,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z985,Z4115,Z985,Z985⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R Z2434 u107 107)⟩,⟨⟨Z466,Z3632,Z466,Z466⟩,(R u71 Z1146 71),Z1828,(R u51 Z2655 51)⟩,⟨⟨Z616,Z3934,Z616,Z616⟩,(R u123 Z1355 123),Z2016,Z2805⟩,⟨⟨(R u1 Z795 1),Z4015,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1484 32),(R Z2273 u107 107),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3225,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z4041,Z860,Z860⟩,Z1525,(R u110 Z2363 110)⟩,⟨⟨Z315,Z3412,Z315,Z315⟩,⟨(R u117 Z1034 117),Z4152,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1701,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z522 u107 107),Z3816,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1202,Z1889,Z2691⟩,⟨⟨(R u70 Z673 70),Z3957,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1388 32),Z2063,Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 Z3254 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z4063,Z894,Z894⟩,(R u32 Z1544 32),(R u43 Z2383 43)⟩,⟨⟨(R u1 Z383 1),Z3472,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1074 6),Z1733,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z561,Z3898,Z561,Z561⟩,Z1271,(R u70 Z1941 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R Z709 u143 143),Z3979,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1417,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2903⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3313 u96 96),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z947 u115 115),Z4087,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1582 u96 96),Z2406⟩,⟨⟨Z440,Z3550,Z440,Z440⟩,(R u7 Z1113 7),(R (R Z1796 u107 107) u115 115),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z592,Z3916,Z592,Z592⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1988 71),(R u117 Z2784 117)⟩,⟨⟨(R u32 Z751 32),Z3999,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1454 u157 157),Z2261,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3353,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z4121,Z991,Z991⟩,(R u1 Z1644 1),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z473,Z3661,Z473,Z473⟩,(R u71 Z1153 71),Z1843,Z2659⟩,⟨⟨Z625,Z3938,Z625,Z625⟩,(R u123 Z1366 123),Z2023,(R u51 Z2813 51)⟩,⟨⟨(R u1 Z804 1),Z4020,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R (R Z2297 u46 46) u173 173),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3167,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z4028,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1494 32),(R u110 Z2306 110)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3373,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z4137,Z998,Z998⟩,(R u1 Z1656 1),Z2466⟩,⟨⟨(R u43 Z481 43),Z3689,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u32 Z1168 32),Z1850,Z2664⟩,⟨⟨Z633,Z3944,Z633,Z633⟩,(R u32 Z1376 32),Z2035,(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z4048,Z872,Z872⟩,(R Z1531 u96 96),(R u110 Z2369 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3424,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1043 117),Z4166,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1715,Z2541⟩,⟨⟨Z528,Z3824,Z528,Z528⟩,(R u57 Z1223 57),Z1905,(R Z2696 u115 115)⟩,⟨⟨Z686,Z3964,Z686,Z686⟩,(R u32 Z1393 32),(R u57 (R u43 Z2076 43) 57),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨Z141,Z3291,Z141,Z141⟩,⟨Z903,Z4070,Z903,Z903⟩,Z1550,(R u43 Z2388 43)⟩,⟨⟨(R u65 Z405 65),Z3500,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1089 70),Z1745,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z574,Z3903,Z574,Z574⟩,Z1286,(R u70 Z1950 70),Z2767⟩,⟨⟨(R u71 Z723 71),Z3984,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1426 u96 96),(R (R Z2167 u105 105) u122 122),Z2909⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3318,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z4105,Z954,Z954⟩,(R u32 Z1590 32),Z2418⟩,⟨⟨Z450,Z3598,Z450,Z450⟩,(R u7 Z1126 7),Z1803,(R u51 Z2648 51)⟩,⟨⟨(R Z604 u5 5),Z3923,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1336,(R u71 Z1999 71),Z2790⟩,⟨⟨Z772,Z4008,Z772,Z772⟩,(R (R Z1477 u89 89) u125 125),Z2266,(R u123 Z3084 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3183 u46 46) u58 58) u190 190),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z4032,Z847,Z847⟩,Z1500,(R u110 Z2356 110)⟩,⟨⟨(R u71 Z308 71),Z3380,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z4143,Z1002,Z1002⟩,(R u65 Z1679 65),(R u110 Z2472 110)⟩,⟨⟨(R u43 Z490 43),Z3696,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1176,(R (R Z1875 u5 5) u53 53),Z2684⟩,⟨⟨(R u6 Z644 6),Z3948,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1380 32),Z2045,Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3237 u59 59) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z4054,Z878,Z878⟩,(R u32 Z1536 32),(R u110 Z2376 110)⟩,⟨⟨Z368,Z3443,Z368,Z368⟩,Z1057,Z1721,Z2553⟩,⟨⟨Z538,Z3866,Z538,Z538⟩,(R u57 Z1231 57),(R u6 Z1918 6),(R u117 Z2730 117)⟩,⟨⟨(R u7 Z695 7),Z3972,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1404,(R u57 Z2083 57),Z2890⟩⟩,⟨⟨⟨Z164,Z3296,Z164,Z164⟩,⟨(R u51 Z911 51),Z4076,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1571,(R u43 Z2393 43)⟩,⟨⟨Z425,Z3519,Z425,Z425⟩,(R u70 Z1097 70),(R u51 Z1752 51),(R Z2593 u122 122)⟩,⟨⟨Z578,Z3907,Z578,Z578⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1965 7),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z730 71),Z3988,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1431,(R u43 Z2188 43),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3323,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z975 u148 148),Z4111,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u32 Z1601 32),(R Z2430 u107 107)⟩,⟨⟨Z459,Z3610,Z459,Z459⟩,(R u71 Z1139 71),(R (R Z1823 u44 44) u164 164),(R u51 Z2652 51)⟩,⟨⟨Z610,Z3931,Z610,Z610⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2004 71),Z2794⟩,⟨⟨(R Z790 u96 96),Z4012,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1481,(R Z2270 u107 107),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u110 Z3204 110),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z4037,Z854,Z854⟩,Z1514,(R u110 Z2360 110)⟩,⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4149,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1696,(R u110 Z2476 110)⟩,⟨⟨Z503,Z3810,Z503,Z503⟩,Z1190,(R u117 Z1881 117),Z2688⟩,⟨⟨(R u70 Z667 70),Z3952,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,Z2054,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3245,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z4060,Z886,Z886⟩,(R u32 Z1540 32),(R u110 Z2380 110)⟩,⟨⟨(R u1 Z377 1),Z3469,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1069 6),Z1727,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3871,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1237,(R u70 Z1935 70),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3976,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2896⟩⟩,⟨⟨⟨Z190,Z3304,Z190,Z190⟩,⟨Z925,Z4082,Z925,Z925⟩,Z1576,Z2398⟩,⟨⟨Z433,Z3545,Z433,Z433⟩,(R u70 Z1103 70),(R u51 (R u43 Z1760 43) 51),(R u51 Z2607 51)⟩,⟨⟨Z586,Z3911,Z586,Z586⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1976 7),(R u117 Z2781 117)⟩,⟨⟨(R u32 Z745 32),Z3994,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1450 u157 157),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3328,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z4116,Z988,Z988⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2435⟩,⟨⟨Z468,Z3633,Z468,Z468⟩,(R u71 Z1148 71),Z1837,(R u51 Z2656 51)⟩,⟨⟨Z618,Z3935,Z618,Z618⟩,(R u123 Z1357 123),Z2017,Z2806⟩,⟨⟨(R u1 Z798 1),Z4016,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1485 32),(R Z2274 u107 107),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3226,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z4044,Z863,Z863⟩,Z1526,(R u110 Z2365 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3413,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z4162,Z1035,Z1035⟩,Z1704,(R u57 Z2496 57)⟩,⟨⟨(R Z524 u107 107),Z3817,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1210 u96 96),(R u117 Z1890 117),Z2692⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3958,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1389,(R u57 (R u43 Z2067 43) 57),Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 Z3255 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z4065,Z896,Z896⟩,Z1545,Z2384⟩,⟨⟨(R u1 Z385 1),Z3488,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1076 6),Z1736,Z2579⟩,⟨⟨Z567,Z3899,Z567,Z567⟩,Z1272,(R u70 Z1944 70),Z2753⟩,⟨⟨(R u71 Z714 71),Z3980,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u110 Z2154 110),Z2905⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3314 u96 96),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z949 u115 115),Z4088,(R Z949 u115 115),(R Z949 u115 115)⟩,(R Z1583 u96 96),Z2410⟩,⟨⟨Z442,Z3553,Z442,Z442⟩,(R u7 Z1116 7),(R (R Z1797 u107 107) u115 115),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z596,Z3917,Z596,Z596⟩,(R Z1321 u122 122),(R u71 Z1991 71),(R u117 Z2785 117)⟩,⟨⟨Z752,Z4000,Z752,Z752⟩,Z1456,Z2262,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3355,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z4122,Z992,Z992⟩,(R u1 Z1647 1),(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z474,Z3663,Z474,Z474⟩,(R u71 Z1155 71),Z1846,Z2660⟩,⟨⟨(R Z627 u69 69),Z3939,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u123 Z1367 123),Z2025,Z2814⟩,⟨⟨(R u1 Z806 1),Z4021,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R (R Z2298 u46 46) u173 173),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z4029,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1496 32),(R u110 Z2311 110)⟩,⟨⟨(R u71 Z301 71),Z3375,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z4138,Z999,Z999⟩,(R Z1661 u161 161),Z2469⟩,⟨⟨(R u43 Z484 43),Z3690,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1170,Z1851,Z2665⟩,⟨⟨(R u6 Z635 6),Z3945,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1377,Z2038,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z4049,Z873,Z873⟩,(R Z1533 u96 96),(R u110 Z2371 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3425,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1045 117),Z4167,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1716,Z2547⟩,⟨⟨Z529,Z3825,Z529,Z529⟩,(R u57 Z1225 57),(R u6 Z1909 6),(R Z2697 u115 115)⟩,⟨⟨(R u7 Z688 7),Z3965,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1394 32),(R u57 (R u43 Z2078 43) 57),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z161,Z3292,Z161,Z161⟩,⟨(R u51 Z905 51),Z4073,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1552,(R u43 Z2389 43)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3501,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1091 70),Z1746,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z575,Z3904,Z575,Z575⟩,(R (R Z1291 u58 58) u154 154),(R u110 (R u70 Z1951 70) 110),Z2768⟩,⟨⟨(R u71 Z726 71),Z3985,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1427 u96 96),(R u43 Z2181 43),Z2910⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3319,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z4106,Z957,Z957⟩,(R u32 Z1593 32),Z2422⟩,⟨⟨Z451,Z3602,Z451,Z451⟩,(R u7 Z1127 7),Z1806,(R u51 Z2649 51)⟩,⟨⟨(R Z605 u5 5),Z3924,(R Z605 u5 5),(R Z605 u5 5)⟩,Z1339,(R u71 Z2000 71),Z2791⟩,⟨⟨Z778,Z4009,Z778,Z778⟩,(R Z1478 u125 125),Z2267,(R u123 Z3085 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z4033,Z849,Z849⟩,Z1506,(R u110 Z2357 110)⟩,⟨⟨(R u71 Z309 71),Z3382,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z4144,Z1003,Z1003⟩,(R (R Z1687 u105 105) u113 113),(R u110 Z2473 110)⟩,⟨⟨(R u43 Z493 43),Z3750,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u32 Z1178 32),(R (R Z1876 u5 5) u53 53),Z2685⟩,⟨⟨(R u6 Z647 6),Z3949,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1381 32),Z2048,Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 Z3242 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z4055,Z880,Z880⟩,(R u32 Z1537 32),(R u110 Z2377 110)⟩,⟨⟨(R u1 Z370 1),Z3445,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1060 6),Z1722,Z2554⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3867,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1232 57),(R u6 Z1921 6),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z697 7),Z3973,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1405,Z2117,Z2891⟩⟩,⟨⟨⟨Z187,Z3298,Z187,Z187⟩,⟨(R u51 Z913 51),Z4078,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1572,(R u43 Z2394 43)⟩,⟨⟨Z427,Z3521,Z427,Z427⟩,(R u70 Z1099 70),(R u51 (R u43 Z1754 43) 51),(R u51 Z2600 51)⟩,⟨⟨Z579,Z3908,Z579,Z579⟩,Z1306,(R u7 Z1967 7),(R Z2777 u53 53)⟩,⟨⟨(R u71 Z732 71),Z3991,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1432,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3324,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z976 u148 148),Z4112,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R Z2431 u107 107)⟩,⟨⟨Z460,Z3611,Z460,Z460⟩,(R u71 Z1142 71),(R (R Z1824 u44 44) u164 164),(R u51 Z2653 51)⟩,⟨⟨Z612,Z3932,Z612,Z612⟩,(R (R Z1347 u59 59) u155 155),Z2005,Z2796⟩,⟨⟨(R Z791 u96 96),Z4013,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1482 32),(R Z2271 u107 107),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3206 u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z4039,Z856,Z856⟩,Z1516,(R u110 Z2361 110)⟩,⟨⟨(R u71 Z313 71),Z3388,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4150,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1698,Z2481⟩,⟨⟨Z506,Z3811,Z506,Z506⟩,Z1193,(R u117 Z1884 117),Z2689⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3955,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u32 Z1386 32),Z2059,Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3246,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z4061,Z889,Z889⟩,(R u32 Z1541 32),(R u110 Z2381 110)⟩,⟨⟨(R u1 Z379 1),Z3470,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1071 6),Z1730,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z555,Z3896,Z555,Z555⟩,Z1269,(R u70 Z1938 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3977,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2897⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3307,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z926,Z4083,Z926,Z926⟩,Z1578,(R u43 Z2399 43)⟩,⟨⟨Z434,Z3546,Z434,Z434⟩,Z1105,(R u51 (R u43 Z1763 43) 51),(R u51 Z2610 51)⟩,⟨⟨Z587,Z3912,Z587,Z587⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1977 7),(R u117 Z2782 117)⟩,⟨⟨Z746,Z3997,Z746,Z746⟩,(R Z1451 u157 157),(R (R (R u43 Z2196 43) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3351,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z4119,Z989,Z989⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2444⟩,⟨⟨Z469,Z3635,Z469,Z469⟩,(R u71 Z1150 71),Z1839,(R u51 Z2657 51)⟩,⟨⟨Z619,Z3936,Z619,Z619⟩,(R u123 Z1358 123),Z2019,(R u51 Z2811 51)⟩,⟨⟨(R u1 Z800 1),Z4017,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,Z2276,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3227,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z4045,Z866,Z866⟩,(R Z1528 u96 96),(R u110 Z2366 110)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3415,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1037 117),Z4163,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1705,(R u57 Z2497 57)⟩,⟨⟨(R Z525 u107 107),Z3818,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1213 u96 96),(R u117 Z1892 117),Z2693⟩,⟨⟨(R u70 Z676 70),Z3961,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,(R u57 Z2070 57),Z2875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 Z3256 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z4066,Z898,Z898⟩,Z1546,Z2385⟩,⟨⟨(R Z391 u137 137),Z3489,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1077 6),Z1741,Z2580⟩,⟨⟨Z568,Z3900,Z568,Z568⟩,Z1274,(R u110 (R u70 Z1946 70) 110),Z2764⟩,⟨⟨(R u71 Z717 71),Z3981,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1422 u96 96),(R u110 Z2156 110),Z2906⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3315 u96 96),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z950 u115 115),Z4089,(R Z950 u115 115),(R Z950 u115 115)⟩,(R Z1584 u96 96),Z2411⟩,⟨⟨Z443,Z3557,Z443,Z443⟩,(R u7 Z1118 7),(R (R Z1798 u107 107) u115 115),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨Z599,Z3918,Z599,Z599⟩,Z1322,(R u71 Z1993 71),(R u117 Z2786 117)⟩,⟨⟨(R u32 Z755 32),Z4001,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1462,Z2263,(R u123 (R (R Z3050 u107 107) u115 115) 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3357,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z994,Z4132,Z994,Z994⟩,(R u1 Z1649 1),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z477,Z3665,Z477,Z477⟩,(R u71 Z1156 71),Z1847,Z2661⟩,⟨⟨(R Z628 u69 69),Z3940,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u123 Z1368 123),Z2028,Z2815⟩,⟨⟨(R u1 Z808 1),Z4023,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,(R (R Z2299 u46 46) u173 173),(R u57 Z3124 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466175 ok2466175)
