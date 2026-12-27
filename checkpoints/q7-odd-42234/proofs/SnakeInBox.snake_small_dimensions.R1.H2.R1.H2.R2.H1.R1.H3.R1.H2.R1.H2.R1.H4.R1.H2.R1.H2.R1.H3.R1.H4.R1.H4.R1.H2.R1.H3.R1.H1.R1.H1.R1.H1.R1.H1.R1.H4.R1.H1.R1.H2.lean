import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2425050 : Store4 := (node (node (node (node (node (lf 286739) (lf 132503030833321) (lf 1745044) (lf 3309873)) (node (lf 828750302635262088) (lf 68723570860077) (lf 1603336999258325028) (lf 3391859)) (node (lf 11476967587) (lf 9445602263833815416992) (lf 132507057823949) (lf 1966192)) (node (lf 129205167038635) (lf 15772246211) (lf 16980476092) (lf 129205167038635))) (node (node (lf 1417373) (lf 11363446580124630417428) (lf 1818778) (lf 3350935)) (node (lf 6241361941) (lf 139100906021045) (lf 132506789388457) (lf 3441021)) (node (lf 99517413499043) (lf 112713432342723) (lf 7584210991) (lf 138551351017536)) (node (lf 7315234853) (lf 15906480325) (lf 3195139) (lf 7315234853))) (node (node (lf 10403094675) (lf 4362543145) (lf 15101321375) (lf 3277139)) (node (lf 10805829787) (lf 1564735) (lf 130857723322538) (lf 125354526933016)) (node (lf 11275657378) (lf 4899528771) (lf 1657386792662171728) (lf 128658162139236)) (node (lf 3154468903) (lf 16040714443) (lf 3326221) (lf 3154468903))) (node (node (lf 117108525703317) (lf 11584834534455803985946) (lf 140752589668512) (lf 3457383)) (node (lf 123705863938201) (lf 11806208975238779568176) (lf 68727060930637) (lf 102266661453876)) (node (lf 128105521225897) (lf 128106595131529) (lf 9445818464106941382832) (lf 128105521225897)) (node (lf 1450033) (lf 132506252353737) (lf 3359011) (lf 1450033)))) (node (node (node (lf 1335443) (lf 1080961229026328744) (lf 14966907031) (lf 3375413)) (node (lf 10537361555) (lf 68723839311925) (lf 128108474179749) (lf 3375481)) (node (lf 29139809902627) (lf 5033746499) (lf 139104127590605) (lf 116560715481146)) (node (lf 129205167022243) (lf 7315497035) (lf 25636487230) (lf 129205167022243))) (node (node (lf 385055) (lf 103366442524836) (lf 68725987057749) (lf 3547567)) (node (lf 12684861595) (lf 106115557138589) (lf 131957033566376) (lf 3408255)) (node (lf 125905692598437) (lf 125907840311491) (lf 7449960527) (lf 128656283091016)) (node (lf 12684992683) (lf 5436465223) (lf 3350935) (lf 12684992683))) (node (node (lf 29138736029715) (lf 106115288703129) (lf 1826975) (lf 3277151)) (node (lf 12819095707) (lf 4228341807) (lf 1941613) (lf 98967321215016)) (node (lf 26940786663461) (lf 13490512067) (lf 132507192107217) (lf 138554169589866)) (node (lf 7449468967) (lf 1712209) (lf 3260687) (lf 7449468967))) (node (node (lf 954848893111279762) (lf 105015911211163) (lf 827491) (lf 3457387)) (node (lf 1008894837821505688) (lf 106115691421881) (lf 110016382146554406048989228) (lf 123157382692916)) (node (lf 8560118009301034123400) (lf 1044945627757707400) (lf 679987) (lf 8560118009301034123400)) (node (lf 62126769446953) (lf 5704933443) (lf 3162407) (lf 62126769446953)))) (node (node (node (lf 145140366901257) (lf 3557187619) (lf 794709) (lf 3359035)) (node (lf 12550627475) (lf 68723570810909) (lf 129757741613220) (lf 3473785)) (node (lf 55528357437477) (lf 13624729795) (lf 8855504637150434525356) (lf 131953878499386)) (node (lf 3288703019) (lf 6241755205) (lf 141304224555201) (lf 3288703019))) (node (node (lf 1695903) (lf 846777897163456660) (lf 68725718556701) (lf 3227975)) (node (lf 846764701413228692) (lf 139100905971885) (lf 61030211084331) (lf 92369177608216)) (node (lf 1026915284316102818) (lf 125908377215173) (lf 909359) (lf 125358553464916)) (node (lf 15906250925) (lf 6375989323) (lf 3547567) (lf 15906250925))) (node (node (lf 10182981046451145187346) (lf 101716906541208) (lf 6510338129) (lf 3514795)) (node (lf 14966841503) (lf 106115691405471) (lf 68726792478821) (lf 109962437656616)) (node (lf 10920724719606218145828) (lf 1646665) (lf 132507057856721) (lf 10920724719606218145828)) (node (lf 16040468655) (lf 12396644407632502292552) (lf 3195157) (lf 16040468655))) (node (node (lf 10671562903) (lf 103366643761306) (lf 876643) (lf 3342701)) (node (lf 2885984291) (lf 106115557105825) (lf 132507057873101) (lf 138550545711156)) (node (lf 58827831894059) (lf 1486230763086635074) (lf 208915598770268) (lf 58827831894059)) (node (lf 11216124835161333661736) (lf 6241820755) (lf 3457321) (lf 11216124835161333661736)))) (node (node (node (lf 368669) (lf 11289668610479358230546) (lf 794649) (lf 3277117)) (node (lf 1946378261) (lf 106115557187741) (lf 196819964149798) (lf 3219847)) (node (lf 10773348923201055662114) (lf 55530505183301) (lf 7584211051) (lf 123158187999296)) (node (lf 3288703013) (lf 13758980293) (lf 141304157438144) (lf 3288703013))) (node (node (lf 1812111379) (lf 4362543157) (lf 6510338079) (lf 3293515)) (node (lf 6375612447) (lf 9298023808194401697948) (lf 13355938164155175485482) (lf 105563317338136)) (node (lf 2751782947) (lf 1026937276696404162) (lf 131957436268718) (lf 125359358771296)) (node (lf 8707709976289488486564) (lf 14966989007) (lf 3195149) (lf 8707709976289488486564))) (node (node (lf 99516339626131) (lf 33539064487979) (lf 123710025113761) (lf 3457381)) (node (lf 106113677910169) (lf 105015844126878) (lf 68726792478765) (lf 128654135607336)) (node (lf 128105521160359) (lf 128106595147973) (lf 141303419314353) (lf 128105521160359)) (node (lf 12819226791) (lf 132506252353743) (lf 3162395) (lf 12819226791))) (node (node (lf 101715631349909) (lf 68723839311931) (lf 1876069) (lf 3441009)) (node (lf 3422871587) (lf 9445602264933595545776) (lf 130307900350637) (lf 1736788)) (node (lf 102816082665643) (lf 15772262603) (lf 17181941996) (lf 102816082665643)) (node (lf 106114751783081) (lf 46734814781461) (lf 3309867) (lf 106114751783081))))) (node (node (node (node (lf 548883) (lf 132504104607917) (lf 14295793812) (lf 3326257)) (node (lf 1269787) (lf 68723570860061) (lf 1603340847750348836) (lf 3424627)) (node (lf 11476983971) (lf 4765294659) (lf 132507057823917) (lf 2064508)) (node (lf 102816082649251) (lf 1053955576194228418) (lf 140754468831420) (lf 102816082649251))) (node (node (lf 1679517) (lf 11363464594523139899412) (lf 14899822746) (lf 3408193)) (node (lf 6241624093) (lf 139100906021037) (lf 128108474212521) (lf 3473789)) (node (lf 125905692565667) (lf 117111478853827) (lf 7584211023) (lf 116561655005256)) (node (lf 7315365933) (lf 1062963875027697860) (lf 3219847) (lf 7315365933))) (node (node (lf 10403111059) (lf 4362543129) (lf 15101321423) (lf 3277149)) (node (lf 12819112095) (lf 4362592315) (lf 1071986469458493610) (lf 128653061865496)) (node (lf 11678318759) (lf 5302198343) (lf 1657386792662171696) (lf 131956697071716)) (node (lf 4228243499) (lf 14966972615) (lf 3162383) (lf 4228243499))) (node (node (lf 117110136316053) (lf 11584825526706189451290) (lf 1153045214564843680) (lf 3359083)) (node (lf 123708011454621) (lf 11806208975238779568160) (lf 68727060930605) (lf 105565196386356)) (node (lf 6789194545579406164104) (lf 1044949476249747652) (lf 9445818463007429755056) (lf 6789194545579406164104)) (node (lf 35737416605737) (lf 1008921229322191048) (lf 3227941) (lf 35737416605737)))) (node (node (node (lf 1597587) (lf 1080969475564880044) (lf 1826967) (lf 3391797)) (node (lf 12550643867) (lf 68723839311917) (lf 129757943210180) (lf 3408249)) (node (lf 55528088969251) (lf 5570617411) (lf 139104127590573) (lf 123157785346106)) (node (lf 837765199746654370) (lf 5436448837) (lf 25636356158) (lf 837765199746654370))) (node (node (lf 647215) (lf 103366442524820) (lf 68725987057741) (lf 3195205)) (node (lf 10805813397) (lf 139101174472885) (lf 128108407095464) (lf 3441023)) (node (lf 125906229469349) (lf 125908377182403) (lf 7449960495) (lf 131954818023496)) (node (lf 15906218155) (lf 6376005711) (lf 3416479) (lf 15906218155))) (node (node (lf 46732801122323) (lf 101716973658265) (lf 1843297) (lf 3318163)) (node (lf 14966579355) (lf 4228341791) (lf 62129722712165) (lf 1376296)) (node (lf 31338833174565) (lf 13893181639) (lf 141303419363561) (lf 138554572243056)) (node (lf 11879702699) (lf 62128917192783) (lf 3293455) (lf 11879702699))) (node (node (lf 954862087519248530) (lf 104466222637226) (lf 7181475939) (lf 3178861)) (node (lf 1008911880453079196) (lf 141300197744829) (lf 110016824881924623630434348) (lf 125356405981236)) (node (lf 8560118009301034107016) (lf 1044949476249747592) (lf 203416228479026) (lf 8560118009301034107016)) (node (lf 11215908654132681343016) (lf 5704933395) (lf 3227943) (lf 11215908654132681343016)))) (node (node (node (lf 110512261243017) (lf 3557187603) (lf 696393) (lf 3391803)) (node (lf 837756402579759250) (lf 95507501207548606221221916) (lf 1062977070777794724) (lf 3506553)) (node (lf 55528894308389) (lf 111063963566275) (lf 9298240007368015970476) (lf 138550948364346)) (node (lf 3020251173) (lf 7315497029) (lf 141303419248833) (lf 3020251173))) (node (node (lf 1695919) (lf 1515577) (lf 12839366271999003951132) (lf 3342663)) (node (lf 1302559) (lf 139100905971869) (lf 59930565173291) (lf 98966247473176)) (node (lf 1026919682362613922) (lf 125908377247941) (lf 132507192090831) (lf 128657088397396)) (node (lf 12684992677) (lf 6375989319) (lf 3383707) (lf 12684992677))) (node (node (lf 86321931657363) (lf 105565532782744) (lf 6510321745) (lf 3375461)) (node (lf 53330676293661) (lf 105565935583406) (lf 59930565189709) (lf 116559507521576)) (node (lf 10920724719606218129416) (lf 44535120453701) (lf 132507057856689) (lf 10920724719606218129416)) (node (lf 11745452199) (lf 12396716465226540220488) (lf 3227925) (lf 11745452199))) (node (node (lf 86871620378770) (lf 104466155389082) (lf 811075) (lf 3285391)) (node (lf 3422855203) (lf 141300197728433) (lf 132507057873069) (lf 1523770)) (node (lf 10994520702001000833058) (lf 13893214411) (lf 208915598770236) (lf 10994520702001000833058)) (node (lf 97318524526761) (lf 5704933397) (lf 3162411) (lf 97318524526761)))) (node (node (node (lf 630813) (lf 1482805) (lf 598041) (lf 3211583)) (node (lf 6241361947) (lf 139101174472891) (lf 196819158614054) (lf 3375485)) (node (lf 95119098552483) (lf 55531042054213) (lf 7584211051) (lf 125357211287616)) (node (lf 4094042157) (lf 15906480331) (lf 141303352131776) (lf 4094042157))) (node (node (lf 5570207763) (lf 3825639465) (lf 1576312652513787934) (lf 3342667)) (node (lf 4228112411) (lf 9298023808194401632412) (lf 130307900137643) (lf 109961363914776)) (node (lf 3154452519) (lf 1026937276964839618) (lf 131957436039342) (lf 128657893703776)) (node (lf 3288719399) (lf 16040730831) (lf 3244301) (lf 3288719399))) (node (node (lf 117108525670547) (lf 34638576115755) (lf 141302345490593) (lf 3359079)) (node (lf 123705863954585) (lf 1581121) (lf 68727060930661) (lf 131952670539816)) (node (lf 128104447402121) (lf 110514274869385) (lf 9445818464107210014928) (lf 128104447402121)) (node (lf 16040452263) (lf 123709085556937) (lf 3195163) (lf 16040452263))) (node (node (lf 720660063086346376) (lf 33539064504365) (lf 59930162520101) (lf 3457393)) (node (lf 6644129827) (lf 9445602264933595545760) (lf 139104127639757) (lf 1835104)) (node (lf 129204361732267) (lf 13893198019) (lf 140754468831420) (lf 129204361732267)) (node (lf 132503030849705) (lf 6241820741) (lf 3326251) (lf 132503030849705))))) (node (node (node (node (lf 548899) (lf 132504104607913) (lf 14295793812) (lf 3162419)) (node (lf 1270031589472165906) (lf 35738221977645) (lf 130307766132933) (lf 3473779)) (node (lf 93469629776035) (lf 5033730115) (lf 139104396091597) (lf 105565599039546)) (node (lf 129204361715875) (lf 5167996997) (lf 7449862207) (lf 129204361715875))) (node (node (lf 1679533) (lf 11363464596172608667668) (lf 1654938) (lf 3440961)) (node (lf 10805813403) (lf 139100906021021) (lf 132506789159081) (lf 3359103)) (node (lf 125906229436579) (lf 125907571876035) (lf 7584210991) (lf 123158724870216)) (node (lf 11879686315) (lf 1695823) (lf 3227907) (lf 11879686315))) (node (node (lf 84672462880915) (lf 3825541145) (lf 15101321375) (lf 3342685)) (node (lf 14966595743) (lf 4362592303) (lf 129758144315562) (lf 131951596797976)) (node (lf 11678310562) (lf 1468216364308684866) (lf 1657386792661942320) (lf 138553766936676)) (node (lf 7449468971) (lf 16040714439) (lf 3211535) (lf 7449468971))) (node (node (lf 117110136348821) (lf 105016045559963) (lf 1153045214564843680) (lf 3391851)) (node (lf 123708011454617) (lf 11806208975238511067168) (lf 68726792429645) (lf 109963242962996)) (node (lf 8560081976655523119240) (lf 936859236700815496) (lf 811091) (lf 8560081976655523119240)) (node (lf 62125695672361) (lf 1080978823360118984) (lf 3309861) (lf 62125695672361)))) (node (node (node (lf 1597603) (lf 1080969475564863656) (lf 1630359) (lf 3424565)) (node (lf 10671579283) (lf 68723839311901) (lf 129757943210148) (lf 3424633)) (node (lf 55528894275619) (lf 13356277955) (lf 9298240007368016167116) (lf 125356808634426)) (node (lf 1053937981860438178) (lf 6241787981) (lf 141304224686305) (lf 1053937981860438178))) (node (node (lf 148439304618014) (lf 101167217803412) (lf 68725987057693) (lf 3162439)) (node (lf 12684894365) (lf 139101174472877) (lf 131957033337000) (lf 3473791)) (node (lf 125906229502117) (lf 117111747322053) (lf 7449960527) (lf 138551887888456)) (node (lf 11879686309) (lf 7449747535) (lf 3449251) (lf 11879686309))) (node (node (lf 29139004497941) (lf 106115288604825) (lf 6510338141) (lf 3342687)) (node (lf 12819095703) (lf 11732417495893935505438) (lf 68727060930667) (lf 102265856147496)) (node (lf 31339370061863) (lf 13893165251) (lf 132507192074449) (lf 31339370061863)) (node (lf 11879702695) (lf 62128917192781) (lf 3326223) (lf 11879702695))) (node (node (lf 87421443301523) (lf 104466222637210) (lf 6778806339) (lf 3195245)) (node (lf 1008911880453079192) (lf 106115691389105) (lf 132507057873125) (lf 128654940913716)) (node (lf 1400875) (lf 1044949476249731208) (lf 3080248) (lf 1400875)) (node (lf 11216124826914795126824) (lf 1522262859110170642) (lf 3309863) (lf 11216124826914795126824)))) (node (node (node (lf 13423018121) (lf 3959840803) (lf 696345) (lf 3440955)) (node (lf 1286173) (lf 106115557187765) (lf 7449894951) (lf 3539321)) (node (lf 55528894341157) (lf 1613893) (lf 9298226494919463764140) (lf 109964048269376)) (node (lf 4094009387) (lf 7315628109) (lf 141304157569248) (lf 4094009387))) (node (node (lf 13825851550) (lf 35737953542185) (lf 1826911) (lf 3162443)) (node (lf 2214846491) (lf 7084401006900703232156) (lf 13355938164705535475786) (lf 1245208)) (node (lf 1026919682631073957) (lf 954875284611965122) (lf 132507192090799) (lf 131955623329876)) (node (lf 15906218149) (lf 7449862223) (lf 3227913) (lf 15906218149))) (node (node (lf 99516071190675) (lf 1531963) (lf 12986944728738600452128) (lf 3391845)) (node (lf 53330676293657) (lf 105565935583390) (lf 59930565189677) (lf 123156577386536)) (node (lf 97318121824421) (lf 5436416071) (lf 141303419347153) (lf 97318121824421)) (node (lf 12819226795) (lf 114912858317001) (lf 3277077) (lf 12819226795))) (node (node (lf 88520954929301) (lf 1548349) (lf 811043) (lf 3375473)) (node (lf 6644080675) (lf 141300197728417) (lf 139104127639781) (lf 1572928)) (node (lf 10994736874783114616866) (lf 13758980291) (lf 208915598639164) (lf 10994736874783114616866)) (node (lf 106114751783085) (lf 51132995625029) (lf 3195179) (lf 106114751783085)))) (node (node (node (lf 630829) (lf 11363464596172608782372) (lf 14966939803) (lf 3277119)) (node (lf 6241394717) (lf 103916399665325) (lf 1612349146315407398) (lf 3391869)) (node (lf 99517145063587) (lf 55531042086981) (lf 925807) (lf 128655746220096)) (node (lf 7315267629) (lf 14027432133) (lf 3162371) (lf 7315267629))) (node (node (lf 5570256915) (lf 3825639449) (lf 1843423) (lf 3178833)) (node (lf 6375596059) (lf 9298010295745849426076) (lf 131407411765419) (lf 116558433779736)) (node (lf 1324083581899038754) (lf 1026937276964864197) (lf 131407344681134) (lf 131956428636256)) (node (lf 4228259887) (lf 13893198023) (lf 3260685) (lf 4228259887))) (node (node (lf 117110136283283) (lf 11584834534455804051498) (lf 140752589668560) (lf 3408231)) (node (lf 123708011454623) (lf 35738222010417) (lf 62129722662989) (lf 138549740404776)) (node (lf 128104984289445) (lf 128107132035271) (lf 9445818464107210014896) (lf 128104984289445)) (node (lf 16040583343) (lf 132505178579145) (lf 3244315) (lf 16040583343))) (node (node (lf 828746454143238280) (lf 33539064504349) (lf 1603340847750594628) (lf 3482023)) (node (lf 87650737709102135901454371) (lf 9445602264933595480224) (lf 139104127639725) (lf 1867876)) (node (lf 102815948431523) (lf 129206509461699) (lf 17181941948) (lf 102815948431523)) (node (lf 132504104607919) (lf 6241820693) (lf 3178801) (lf 132504104607919))))) (node (node (node (node (lf 141841429446674) (lf 864788446912544936) (lf 1827015) (lf 3195187)) (node (lf 10671595675) (lf 35738221977629) (lf 130307766132901) (lf 3252619)) (node (lf 1351717) (lf 5570601027) (lf 139104396091565) (lf 109963645616186)) (node (lf 129205167055019) (lf 6241755211) (lf 25636487262) (lf 129205167055019))) (node (node (lf 13691617436) (lf 103915996881045) (lf 14899822746) (lf 3522881)) (node (lf 10537361557) (lf 106115557138605) (lf 131957033566408) (lf 3383707)) (node (lf 99517413531813) (lf 117111747289283) (lf 909419) (lf 125357748158536)) (node (lf 11611234469) (lf 5436465227) (lf 3285391) (lf 11611234469))) (node (node (lf 1220629) (lf 106115288703145) (lf 1827023) (lf 3211615)) (node (lf 10671579287) (lf 4362592287) (lf 130857655943338) (lf 138548666662936)) (node (lf 1384489) (lf 113812943986883) (lf 141303419363565) (lf 131957099724906)) (node (lf 4228243495) (lf 16040845519) (lf 3244303) (lf 4228243495))) (node (node (lf 810733705035423890) (lf 103916399583387) (lf 140752589553824) (lf 3441003)) (node (lf 864779649745649816) (lf 11806208974138999439392) (lf 68726792429613) (lf 116560312827956)) (node (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 811059) (lf 8560118005452542083208)) (node (lf 62126769446957) (lf 1080987069898670284) (lf 3326245) (lf 62126769446957)))) (node (node (node (lf 13020446866) (lf 3959857203) (lf 14899789974) (lf 3473717)) (node (lf 12550660251) (lf 68723570810925) (lf 127558718357668) (lf 3449251)) (node (lf 29140078370853) (lf 13624713411) (lf 9298240007368016167084) (lf 128655343566906)) (node (lf 1053944578930204834) (lf 7315529805) (lf 141304224686273) (lf 1053944578930204834))) (node (node (lf 1433759) (lf 103366241058964) (lf 68725718556749) (lf 3211591)) (node (lf 12684861589) (lf 139101174472861) (lf 1925227) (lf 3539327)) (node (lf 810742502202319010) (lf 125907840344261) (lf 909391) (lf 123159530176596)) (node (lf 12685025453) (lf 5302214727) (lf 3482023) (lf 12685025453))) (node (node (lf 46732801187861) (lf 105565532881064) (lf 53332690051153) (lf 3490145)) (node (lf 14966579351) (lf 106115691405487) (lf 62129722712109) (lf 105564391079976)) (node (lf 31339370061861) (lf 113263121064130) (lf 141303419347177) (lf 31339370061861)) (node (lf 12819243183) (lf 62128917192777) (lf 3178773) (lf 12819243183))) (node (node (lf 10268893331) (lf 855787295844155546) (lf 6778806307) (lf 3309933)) (node (lf 2617548835) (lf 141300197744825) (lf 139104396091627) (lf 131953475846196)) (node (lf 58827831877675) (lf 1663051) (lf 2072701) (lf 58827831877675)) (node (lf 11216124835161333678124) (lf 1744981) (lf 3326247) (lf 11216124835161333678124)))) (node (node (node (lf 13423149193) (lf 3959840787) (lf 794697) (lf 3522875)) (node (lf 2214830107) (lf 106115557187757) (lf 196819964149830) (lf 3187075)) (node (lf 10773132750418941878306) (lf 55531042021443) (lf 1957999) (lf 116561118134336)) (node (lf 7315234859) (lf 14027432139) (lf 141304157569216) (lf 7315234859))) (node (node (lf 1204243) (lf 35737953542169) (lf 6510338127) (lf 3195211)) (node (lf 4228128799) (lf 9298023808194401697964) (lf 13355938164705535475754) (lf 102264782405656)) (node (lf 1368103) (lf 1026932878649893058) (lf 131957436268750) (lf 138552693194836)) (node (lf 15906349229) (lf 14027448523) (lf 3178765) (lf 15906349229))) (node (node (lf 117108257235091) (lf 34638710399019) (lf 141302345490641) (lf 3424613)) (node (lf 123705863954589) (lf 105565935485086) (lf 68726792478797) (lf 125355600674856)) (node (lf 128104447402149) (lf 5436416069) (lf 141303419314385) (lf 128104447402149)) (node (lf 16040452267) (lf 123709085573321) (lf 3293461) (lf 16040452267))) (node (node (lf 88520954912905) (lf 35738222026805) (lf 7181459523) (lf 3408241)) (node (lf 2886000675) (lf 7121298999747529801888) (lf 130307900350669) (lf 1638472)) (node (lf 10994736881380318609451) (lf 129206375243971) (lf 141304224653501) (lf 10994736881380318609451)) (node (lf 132503030849709) (lf 51132995624981) (lf 3244331) (lf 132503030849709)))) (node (node (node (lf 147339658756124) (lf 11363464596172608782356) (lf 1818826) (lf 3309887)) (node (lf 4093878293) (lf 103916399665309) (lf 132506789388489) (lf 3416479)) (node (lf 125905424130211) (lf 11953868503918762827842) (lf 7584211023) (lf 131954281152576)) (node (lf 4094009381) (lf 15906513101) (lf 3187075) (lf 4094009381))) (node (node (lf 10134659219) (lf 35737953443865) (lf 15101321423) (lf 3342673)) (node (lf 6375858207) (lf 9298023808193998979228) (lf 130857723322570) (lf 123155503644696)) (node (lf 96218610196643) (lf 1630279) (lf 1974385) (lf 138553498501216)) (node (lf 7449485359) (lf 14966972619) (lf 3293453) (lf 7449485359))) (node (node (lf 99516339658901) (lf 11584834534455804051482) (lf 123709957996704) (lf 3424615)) (node (lf 106113677893785) (lf 35738221944865) (lf 62129722662957) (lf 1474612)) (node (lf 128104447385737) (lf 128107132035269) (lf 9445818464107209818288) (lf 128104447385737)) (node (lf 8781505959783715651750) (lf 132506252353741) (lf 3277083) (lf 8781505959783715651750))) (node (node (lf 828750302635278472) (lf 68723570860085) (lf 1603340847750594596) (lf 3359091)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 139104396091621) (lf 1917034)) (node (lf 129204227498147) (lf 15772278987) (lf 140754468831420) (lf 129204227498147)) (node (lf 106114751766697) (lf 1745092) (lf 3211569) (lf 106114751766697))))))
set_option maxRecDepth 524288 in
private def p2425050 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188608887888417072c105401f8c42007a301c6210c05179e31085e68bdf18842f7402d8c9600b2314c64b0c71175e32585d68b7b19cc2de45a58ce61692003c687000d178e34385e28ba71a1c2e945b58d0e16d210cc6990431185e34c866c8c271a6431b45f58d3217d22e8c6990ba1170634b85c08be71a5c2f945e98d2e17a22b5c68f0ad5181e34f86808c0b1a7c30945cb8d4e172a07ec6a701f9178631486168ad71a0c2b545cb8cfe15aa2e4c6850ad50fb632083ec8433181c10c45c18c0a086207ec5e101f900b62e5802c8b7b1724016401f8b82007a2ddc5bb003d16962de801e800f169400347e388d21f8a421c46910851276238849c8f43091c3d0483d873220f2105c1a5041508de06a823705c522261bf841e910f0dfc442c447083d220e07284669103037c180487f878e0ee42b0486d8aba0eec2b1435386a6150233ec4f50b0119a633e86688ccb004c040460d897610922e2c68f0c1916e634f86648a5b21bc296802d0b8a1a642dc886d09b2135c00f487d865e124a34ec69d0d1521ee065826c90f30f7c231487789e213cc0134875830209aa2e1c5c3005921ce0d5818c90e3105c391486f885a0a442ba486d8ae615c4148828f0856007a435c4390b1501360268291043d21a6050821e8b4f169c01645bf803e192c2df4867899a15ca432c55d073e15822d0c5a1000d18ae34c862a8aff0a6c2bf486389961cca430c041014e01aa42fc10304d51a96352854290bb004c03f485b84ea1a7634f869d0ae521661ed845e90af149c2c34855831209aa429c3250915209e06080a501d1196e413865a86fb0df418948518b260f842b047a1852a1e823edc5430ae61e8c33b450f865e122a263c27304d602a426345038a061f6a286c50d004a143a316c6970c5916ce265846b0b662042427c589109b0b0c37a484b8046008428848498afa0b56210841f036e02a43bd802685a70b5401782d2908f008c01282b4908b0f3c28c84cd0a81210e2b6879509351a06340856a9083047c246483f841e1bca2e1c6970b8520f618783828fc7125c3f1847c907702bc3e14839815e100241bc20f043920d626885708caf1a3c32b482989b61f4441485709067145c2604831902e161a33dc67d0cf520be16185888ca3132c31345c78b8e00b2327c6510c9d20b613f8574905708e42b6468d8ada136c34648298f161a6a352c6a5104f1a9c33a48258a7612fa411c68d0ad920862ba881f8f761a8240ec51908e2125a409c33f1025206e127806304a52066264847c902f1aac32fc68f0cbd20560f485429027145c24b48118a36161a407c77908fd189e235847e8b6316c431345b38d4a16cc329847e901b149c24b480b8292150a3acc7590cad20262938498900f145c24c48058b1a15e2401c58d0b05200618a84048fff13242c047fd88d6134c18e847c8ff713442b9476f88d618ee265847c8b431a642d045fb8ede00b22d4c5fb06e216a431d47f98472083c13b821c8eb710d421045b78b6e007a346c75b0d19167e109859d8b3e16723fbc2890ae918d634b863485730c3c1cc833a856f0ae401082b68a0f163c28347d387be1f4a156c2af05591fd628485788fe7038c230450b8af2142428587f28a0f15e428385050fe7009c157857c8fe30934072807e8fdf0aac115460b827e059a2d5c60b0b561a2c2b647ed8a2e1f123f5c29b0af91fa63b285808fcf15c43cb869a8fcb018c20047e38f16194a30ec02d059a1724339861c875b0eac1d6479f848e1e7a3f0c29504511926123820505ed173601685a90b99169e2e485a70c9210ea3efc27f04bd1f7615085808fb7140401347d98a5e161a3ebc7970ca51f56198848a8fa714042b147c38a0a1f0a3e8c51d0f9f11a424b47cd88d2147424c47cb83b200d23e4c33f092d0eb61d685868f3b1e742b647c78d3e182a3e2c7bd0b0d195634f86548f87141c013479b8ada14743cd449d8a4e12723e0c32d07fd16b62d6868c8f7f1ef42c545d98d2e17623dec6a50b661a242b647bb8b5a1a342b647b981a20b5a3dbc58b076a16222edc6990bb51ed63d886088f671e642c547b18b661a942c547af840a0bfa2f8c2a104d916be2d785f08f5b15ac30486a70cfd1eae223837f084d1ea621e84208f4f142c01347a58d161e8e34f869c8f4304ac114479f840a0c02156c2ad004d1e76345869f0c1608822bdc58d09fe15ea3cdc5890f331a243cbc6a70d491e563c586888f271a3434786788f230d0c24b478f88d212022f5c6870bd518462d986108b4700b42e285a30bb60212318c6870c611e36107827f04391e2e353865a8f1311a423f478780ba10023c2c48f091a0e8428180268f0711ac26584b68f0311ac26884b48cc71a9c331477f88d612e23bec39b0356009a3bdc39b0af11de632a869f0d15198633e86608ebf1d7c00347778122108232cc5af0cb11dd625f83c7083d1dce1528764898f130426381b70ee30e6c013476f8b8a1db600f85a30b7116762ce80068ed70e042624769800e007c2ce86970b6d1d9e0d5826a8ecb13f427d80268ec70a541364761851215ca1a3c34706f60c4a3afc02d0b421a642e2475d8b8a00b23adc5710eb316b43504757861e12fa201c06308051d4e3a9874c8eab08e437a47538e9e04ac3a8c6f504821b2a3a7c23304521d3637a82390dbd) (ReplayFast.packedGroup 6 0x16223d3c5090f4d0c6e18d876e91f702ac23348f98ada1a2446ac7970d3d0b5616a88d50b661c0a46ac8d50e0123de21e846091eb0f4400f863e91e70c7426e848291ab08ec2b686890f2e2352478c3db08cd23a620a873485ab237c474823b11e60b542b686950b62213447886f485ab08ec107871f058609dc2b6868b0d121f1c3028797043e097c12e87b70b1202f605e82d491e708ec12a856d0d121e5c35348f184ee22ba477c51d0b1123b6450856c91d7147438f48e98b221c0a473c42d11cb0a0c2ba48e385022386271857290171f3426d880b0f11237e04b86de91bb0a042b948db88ea04e424c48d987fe1e361878399066d183e20b86e4879b0f341c985408a5b018420040fb81f614b2219c5bf0bf209fc107878d0866183a0f2c1e509c6150a468c52502ea16fc2fc460f84c604240ba44b1826e1f3223bc2c30b15043e041875a8133234420f4097812e043c36a823b01321cbc2b684b105960b2423b409987de08ec04c410f91361b2c04b860f0822043a46bc4910c6e131204bc0970d961aac2d688a6812f025c38148d18196109204bc8d1012e235628e8586812f025c468858b0586234a033c0a70082019a469c6f50b1e1c02468c8cf0e0610d41078255113616ac1ff84010842107c02380a70082024c1878399043e00c413a87e9070521a61078868919f207c37d486984fa21a2466c3950ed9207e20886f88f5b04241104645850215cc0cb825c8c87139c310461188321aca04bc0970dbd098612e8261042e02122dec39707c510ce05d88cc812f025c37d442b8b8a185213dc4330b4a190a04cc81f04fe083c41685730132071605085ab043d02661ca84330c8a007c2d5827a812f025c2de860f1136083c13f8099038a162c35586a90b8a1e8c3028837043e20b412f825d032603c401c842b0b7616fc2d285e30bf2177c08c80850ff600a40ba41c58132083c13f8439086e1eb4350869b0b8a18443cb821f04be09742c480390389232e082802f02850266107827f01311eb6226882c813321bc350869b0b8a184404c460f847615b4107827f0d161a243d187c70c0a1e5c416886f04be162c2158439119916f62de86ca8c13147438045bd812e232c11d810e8a5b12cc0ba410f903e1eec087449586560ffa087c6ab0c2a20b4215827f0ae621bc16482cb041e16f422685870a5a043c13181970eda16fc3ae85f90cde148c0ba84e901f61eb431c410f8b0e0b24165820f04fe233430786090b5e172c467810f033a12540a848cf8eda1f643ae48cd841e09ec10f85a50072177c04245bd8d561854416842b04fe15cc43782c90596083c22685870a5a16f413181970b7e16942fc817507db000400283ec8b7b0b24165803d010a177c3ec85bc9197025c465841109631b54107827f047615b434586890f4618143cb857304ba162426484b102da145c260873a9197025c45288bf88221b52452c2c9059608ec2b684778476083c13f868b0d121e8c3e38605105a15cc45d8837114a087c1ca810900960fdc2db85bb000e172c2ec85f308ee02140ba8262812f095404b86f1118e22fc37348c98a3a1bba463c4110dd1025e04b86fa8b4316cc2c543eb8e7a146c39d43e987d20fac2d040978822025a0e4c1bf03920542462c71d0a361c7a45ec17f09812296107827d009e087a04bc0970e05026610f809904bd0e2625b83890971142e01c8084812f142c04b484988d6134c25b40978da6025c2d9c435047d142e452823b0af216cc28584351091142e452857d04ea095445e88c30a16228c283874110221d0a461c1130b5620da45ec57d0af206dc41c82b48907044c24145b38afa09d410785b30d5522962be82750af2083c12a823f114a1aac2d988a1055e0ab43bd83a1084a22f420248a5847e10d42c582c30d9e228c28388a50db116ce2e285a3843e011c20042d5807202640e2c1c50b4508fe2be82d50af1025e107823f0e62142c38b82c304ee08d404b858a847f044c11f87170a0e1cd42d988a30e6523061df883c8bc3178412f48bf8afa15e40db8849080202bc013877b084a22f602086988bc3178435748bb847609ee107827a917308841fcc56507f2120245bc3e907d6167245ac2c304821efa459c4eb003e19c21e7c3cf0a3615023afc13b02721d7a458c5270f8922be0f482e084f709ec456c10f043922ae0f48544846f13d42bc40b586620ffa04bc6ab0d521abc2e286050b62087c12f823705c6025c01c80b5010a01442e985dc91530b2c16485fa914f08ec2b648a590221b6a451c5790afa1ed61578764847f0b0c3da823e9143228412082390d912286367823b0dc5227e35585ad113b15b444dc6cb04761b7a11fc277047d22661dc83c306d5131e0c484c6912f0194154822a912b1b2c12286b491271bfc26886fc91230314074488f8a06009c1998490911b075c0ed81049117062443b84c090130f0c1df83128e4b11c440446a78de621342c5469f8e02204437f45198a3212d234cc0cb01251a5e23484d108f91a3e235847c8d071a0c3a384d10e851a1e2a5854f097d1a16342841708361afa342c72508321aea341c4cd09b61d02340c73908321b0233fc209036219ce0d284c08cdb008c049464b898219062488637820218da31cc1130f1908fe10782350226087206ac0d5047e0b9a31bc1a7025d)) (q (ReplayFast.packedGroup 6 0x15ae08e822884b31aac35485b90ad6096425b49e7830a00d24f2c7a70b01278e2ab846093c3039c22f49df85320a5c01349dd8b02276e15289d98546009a4ebc57d0af20a943d3481b8452206c11749758b1a25620d1c1a312e927562b68799105d274e119822d1135274629989cf8a6a00d24e6c4bf098a075c29980349397015c20049c9822a1e240d1821c938f13bc261497188d625c232dc12b0cb6123c1d0895e938b1d94260454786ea107a231c54708c5270e20886fa90f7034443d418b898a12fc0eb818a92af255c2bc49a9818e26a22aac4610aaa117a4e0c107037126fe05580e6936f03444db49bd811609c24ddc181098126e629386ec934312944d049b7819210824dac471096926ce07284648b7b0edc2de406d80da003a4d8c0dd08c126be29a89ad86321bba22cc45901c621dc2af43c387861f2a4d5c70d02261b324d4c0430125269e234847c934b0ae420f49a386d20dac1ce833a9343004c0b4496783b600d21fcc21b07f10b560a382d4812f086c04b491f89aa247a29cc0a7004d14de29b80330a710fe60a383f891a3086c46849278476249a456c46b12cd08d611a88ac901b11c440640fb832e03ea188c3bd0621244e0218912879f19ec1e74049809208824c4c8fd1311267e125822c933b09fc2b9499b8256091c1144101820204c23e4c7c906c906f617182e7037a07b24ccc80508f9265e19183fe932b11bc077847e932714c42c481c71321066e0cd81ec932311a424c498f848215b24c6c4df0b6d0c46188834e931713bc2bc49898a4a15124c3c09d05c526161468983886215d24c0c125045d25fe13c857292fb01a4117497b87560ed42a049798702107a4bbc2a10ffd25d60ce82e092e70244138497189a211fa4b7c275044925b604884248f5b08443d6496b805a17b409e4969854209aa4b3c4cb096925960c484c492bf08b411480af12bd258e114829f853a0a7c0134961845a08a4246848f015e0e844afc1b7004d25760c3826b03ba130247ec1bd11f9256e2b8857509c20a0c2db49598afa15e415287c292af1d94159857c92ab0f8422e45638b1e08142b149538b121edc05b81bf0eb919c61f0859308cd13a600f867109d125462b687790edd248e4918420921f0e8419b41518152024a088c3ab121d042e2348111021607240a8410b8f12188408541518ebe1d740a8819d0ed9072609d81c90931228e2c888a282230444085c10b0ed1152608682110441118e2a48462929f0a1408a8224929b0bec17b85590b29252e293858892930b1c2fd40b9878e12fa05bc0b70172162a34ec69d0ad9251e1098606928b03e4077821c915b0a144564199850a08740cc82e0928710241b249418bc6046249fc3b3092d24f60ee82d692770a2417049398a361622494c9290b1524de2728483126b0e442b848e1851e238230cc42f0ae10ba611682e9045d0c1618283708527169430c8292926715041aa849692630a54135492f859621aa496c5910af924ae0c384c092531edc2d349278226203e407856c88db11b4237859c8fb714743ed4925863a0c5c3b44923877e1092490c0c501d5247e08a8626923b13e427b80269237018c11542b185620acc01349198af20a8c15283a1004d21ce0458424905309b40d482728f2715043c9856c8fc7030422f41c1838203dc0b9467584da09c40ea88728cb704ac246462b8caa19da227c47f06af159c10e4353851e139c2b9431f88de0844303431989b611a428e83530b0e0c6424b87e31052197432f83910caa1e8c33c87890ae61504051819f003e0eb4227863f06ae0f4218cc51d06a6161c23484db06320ecc32d86790cee195c3d1847d0ae20c0c18f862f06890c7e1c8862b07f60c7a32dc51d06a6161c1d983190b12196c05f846909b615042e185cd0c7a18cc33a847d0cb21a8c2b8880b871a113c1e84675876617fe181834486a7147423484db0d561aa435686570cbe1e8c33d878908fa1f3440585710ae6150c0cf80ef072206ec051876d0b7e17fc2f281eb0ec2045a18cc51d08d2136c18c85870d561ab432b867b06a611f218cc51d09b60c641aa85408633147423484db0cf219dc33a86570f461e5c3c4847d0ae215cc2c4819f0632028c32d89178eda244232dc51d09b6071c0de87cd0cb6150a48ac2490fc1244e063807292230ecc487c0bf0eb92436251890b80260da22d5c48709120e8a1fcc3f90b55229620986f687f322941fc48c38476230a2d5c3f90b561be247fc1fd00691c8e20d8722900b0c541ff45a389fe15e21fcc8d111be168c1fc8703047609d420a88c3058615ec2c6871b0d820ab407283df08cd15ee27f880487f31c0c2bd823b041e044c2b6868b0caa1f1c11083f908d2181a2bdc2c30af6141c38d45a391a2237c2d18737058624222d1c5a304ea23fc38145a38476083c2b6868b0f8e168a101c2030abd2426283871691ff16342be48d185aa1b2a219c89f0b15064e078819302e903d607a811885ab0b542198700905b136c2a0443384fe083c11d856d0d161a243d187c70c0a1e5c416857311c6087447f886909c21334084843304ba23442c4443390d210ca2d5c23b04fe083c2d1823b0b55241e0728460920b0d6418683368ca3044c32842d585aa1b2a481c63d07a11f5e3b787d71021240639384130e6123fe16488fd8a4a) (ReplayFast.packedGroup 6 0x23ec2004a798732131253bc0c904d2295416c83bd14f6034453b832514f929de53d80d1019229545388a788eaf0a7c11742698eae26dc16c8a7b14ee0ba406483bd04d20c8c0074a7d85d2003a134c78d084a09a42624a7b85b203241de8979148f1ddc007475785b203241de82b9148e25b420f875714f312fc1e380348eaf07743ab800e94cf29c4533833485b329dc4db82d8947f28fc2104a7794aa0322533c0250315284e50688178122003a169c817129503261de80c909120b4c5098a6705da29ae3bb8a63083d284e01981d5039e20f44b68425001e0994045832914d50ba601a83bf12d90b4e1698a1314ce294417449cb93961a1253ac57508521ccc433873488671b7c46886f285d3299c16c8033107a0b4c06484890582107c21284350cda0ba453a843d0866128c2c586ad0cf6211452e4a75886a12842194a73846219b42124a7187320c3c19a4a6f8a3a1c42536c2a9045d29ae0dc802694d31c4c46886f094cf00c441e8a4694cb083c13b825e85d7252c38e40c9877a26dc0648a0d0122298c20f82eb127b0b3c17642eb85d603241de8a0d0122298c20f82650b0226dc16b893d0066073c0078323087a0f8c2cc855f094d298e187800e80ef01dc20049ab93561b82530c4170e71294651f8a0c949f149c3a44a4d849608aa1f1c35f073a0f8a064c2eb141a032451fc66d08010bae17582b9148e2694176c44700690bae17582b90582077416781cf084a107c1328581147e0c54526843505d90bae1758a4e910b221401a4a4f8572291c16c4a4388221c2a175c2eb14260b4a51cc1510b011a0e05489a885d70ae4212841f05d610d4160831505db0bb450f466d8082290a176c43514421a0c21e8a310b161aac32b847d0f610bae017866d039e077451f855f094a28c45278a5105d60bb446f8a390dc118ee3a287490c761d2a52fc6830ae5297639b84110e7d296639484130e6519b619c833d001619b251fc35f073a0cf23d8c4110e710bb651882c1062a12ac1af82ed0452041c3d886fc946b0e742af49c18046009415d43bd877a26dc01a8a3f146a29544e04a35891207624fdc1210371270651f89fb141a09942c083bd107a107c21a808b136e00d416781cf03aa077400682c1062a1ecc3f28a5914ba0c5419684a5004e270451a4a5d866e0e7452647b38f66295a51fc3bd136e28fc01a4a5383d21c6a522c68314a61d1251fca55005e27ec0048a3f141927ee1de800d148a27ec24481d9006a023c0688423107a0de40c483350982127c29d41d983b2296e0c1810493f729141de800d062a0cec15c8339004a0e741b089fb083d296651886fd0b161aac32b847d0d06294e3a484cb0e9527ee0688035039e0b3c0c187cb13f61f740828135094a294a52bc9eb0ad9294e21e84250b3609942c149fb92ca28c421a82c113f6129450f858b0d5616b42b684110466058c21e81070f621ce24fdc9fb149d29261198228948b0ef4524835914a61224522883d14aa00d40688a55006a03342074a5583ba07542604a45948a295c0688a5494af108c0438a55806a1f2c0ea810494a7003419d82b900462912528c5930abd1ec621a87b10901293e2548a4d8abe292e21e85988f631ec43294a49801a0cd40118399148b2914523c0d10192108a522c0090126109251cc0970e261b343868a390e1d290e0538092948304740824a3f8126029c20047df841e1f7a51ec07d00fe02ac0354a3b88e2126251bc2ad0b010ef61de8a2b806600c416c4a25944a1cc2509c58105d615e21dec0331426248c13483bd091212845154a2989021a5c37681130db10ef622383bc85db0bbc176855e9237092448d43bd942628a44918269001a107c1b983bd06fe0cdc2528a36946b22845188a34947313444934a37862a00cc01880090582103c20080730286018c08281071462226c51ac56d0d161a2432a879709021624517c5270e8128a62238a2f145128ce10385990abd28c623484710e8128ae0a18104942700c451584891462248c198833304d209940458105004e284c0dc81ff095928c62238a2b145f1224019800d083e10841b98269066a041425181429457248c1348265110a0dcc0458a2b004d28b63a386db0e861bbc2358926945700cc01884a905ae046c0ff81b894530ae44424a278b0215e414d859a944b10a439c4a23845208bc125806894431d2c3a487d70e89287e39887330fae1cd2422c6f70e021bfc42286fa943b1c5c20a86b894371d2c39087490e8a08e44a84a19854a009a50bc08b0842112401a49bd853e26f250ac0cd018e09ca509c1d905ad0af60118025057926ce2c989b28f2b26443ca856c9423127c3ea452b827614ac24c4a0f873a119a506c923107a10922adc55f0ab6072c0d284a1040d0d9e1908367072e0c4a49dc027055224ea505c3e108c92826250865a940f085c2e54a05824e08c2501c4030df122be12088ae940307e40b146bb882a104c35d49ff88860f924fec1cf0abd27ee1e380d103ba00d24fcc5e30b7527de01389f586660ffa4f9c7270e5a1fec39449f1835a08224f7c12d12be12424f6c34b081d24ee02f822a85530aa41538026919b108420f808b06f2009a3fbc2890c4a1a84355893b05c61d843fb819d12a602744664875854621d24f5c6b504861bd24f4c11f091d20c629388310e49))) (q (q (ReplayFast.packedGroup 6 0x259c44e8a6911be0adc33f86910e0e1c2c26683ce92cf29c419d84350d3e1aac35485ad0f4629742b6823314b229cc13a88670e01221e5388845887a107a3bac4cd0a85108e1ce8a710912270434184230e9a15b4348867b108a1c0a211ca73046615b434487970d4e10d44e584228d07165c1dec43d08b90cee538841e866312242518a8506620cec1de87750d06016a3bac435088e1f1441e823314e6226a19dc35f06b210f422f840f01c626a421043318946165c521805b0b2e290c19884890d0610d422387750d4e20f411986a914e61e8c19d468386b21224210868313950cde07283368eeb10d447c467f8e22234437742b78e1e234437641d1808607420fac6090b0d0746018883d0131010e15b81d103ea010a15bc09303a20ccc02184a109120adc5568a9a856f00bc0a18099097a2a6c046842683eb03144e78401155e00d20e8c0930086127c5388a67097e1314299809913cd016e46f86f280870adc0498489008626bc19980c500b505864a6816105f9016e55e8a8d006a1004554805b155e009c25e81d10371010e02180c586fe1dd2021c0c90126122415b84a3110e259c2ca832f018a010c2058a8d006a2aa420e804503ea009c5298053015609444a641f582f607d40dc40c5806200bc566853b0cfe0bf4062842092cf10f455380438086024a443c88701260cbc2518aa5157a0adc2448043086a259c46f8a6f1565259e114822f04a6017c02a8027006a05ec4b34043865e2af41ac84890842103c0218a8c954b165c52140b986fe02e215bc09309120adc4d7833315a22a943428401157a111c02b8a8c95a32a9c1a78ac0935f29c419a8a67097e13145548023001226bc018853a856f0adc0498359077a2b0621e86828f0f009c15dc06508010ade4e0809309120aec19a82b713822af43c3815112462a3215dc9c1012612241ac84a3157a1a0c2238435056e2a3420580351552107402280af00aa0aec56081a910652b0644a87c48d071084341840e957b00c45668a9b88921082521c43d15350ef619884a3065e0aa41de88df14852aae5538441159a1082553c37f152b10fc20f4a8d92ce279c00749678982259c2134a6d84ba02ec042419d8a8a06742a0417584c6097c0e1817494a701645364a3f8112003a3f1c2f905fa0934413433b84ea1c0c53a86fa823727e408b40cb94a61b5a049c11b0196024c0188099107a0de43c68581055a0d7c2bc859b08821f8c21040938236032c5468a950126160451f8435087e100455080af06f21e340138361035e06cc0d484a9138a145c4b3816304661f12049ca8d06760ae40118025084a2a9c0494a95951a046c06584a715560cb42bc8a370b3500fe01f800e951b2a340658315086a1f5e37e86ff0fae1c024d7c09313ce0f1c211411b823626bc2208a9508420d7c3f149af823610f44d74aaf95520de455c84c102f62aba554c4bf03ae13124d7c41f147e0ae24d2c23d0d69046e4d2844901962b0455e84a7134a165408d48918e9a15b208dcaa9065a03242008447006a26bc010843502f6130428b81db0236003c02b88910f892b3e0bd8acf001d26be013806100ca02bc02d80ab008e00d441f800f1572074444682fd020e27ac52b868b0f8e088437889af0dd52aa619d82b9004600945544acf827e04124d2c0cb1582129c4d2832d1549046e08d8104959b00bc29d8aac954b107c1bf8401147e2a94565c02f0a752b260bd84c09583032c5458ac0958f049c1144ac586321c02561c3190e3d2246119889113d607e417f4ac1862a0ae420f843d143f10d450f8a2108222afe39c83190e792af606584a895172a8c5454ab18f7a213a4d5c8df0e1a1b344d586e104762ac255dc27f04c52ae64f384c0819f033c0224ab782fe1312065c0cb14ee12941cc8339156b2a842004a8981320de40178aad0842033c2208045151228ca556c087011a2ab2065c4ab06b2032c04c82b90802112421080a71352103a559c8a10f892ac62b687790f1d032e06584ab15561004550837f065a273c26089e7155e05ec01a4aaf804e016c0074aad9512009a550c41f15421092555c33b0572008c012841f1553109434c8aa78012062a552c4210a720104544c8bd001d272e336822e907f20fc36f4337849201fa065c9cb151a0cdc551833b004a0ae421280230d3200240c784a5019205040658447006a15e42a58a88954728342008aa1819619b219bca8d0f1a0cdc19c842500461a64020840093972a3421e89ca8f7f1efc119823111411efe3df856d15221a243cb8856953b2a742b649cb951a0c544e58361094a2a7c5508a9d0fca2272550c315153e0cec15c8023084a2a7434c89a90ada0104119807c93971e3419b8339004610944e58698953f2a7444a856c953b1a2c32a8a990e052a6e1af845c95331bf437f88930d1d2a5e38682c30e352a563c6841e95271c4c161872095231c3c161871c951f044c3784a8d934a2a2e20f8a3f006220f2544c55903bd2a1e39984110e752a1628e85270e8d2a0e0ea81cf03712a0639984150d8529fe37b8a7d882e1bea53dc65709021bf253bc4a1094a0cda523c913081d27f61bf853a936f1bfc2668700884f041400743bd8e12234437341dd83ba27f216cc2a9045509a620789a9084d03261de80c905b209a452a8a77065626dc53e8a4691f7) (ReplayFast.packedGroup 6 0xc3c2128099018a056c045843501920c540c18321094a009c174800d02660ce401a817903ee06e219cc335034a09aa0c1c43d00860c3c2128099018a056c21a83150956060c13a8447006a0f8c0fd855f0a2e161c35487a306720c9c52e8a590aea1d64512433993be0a8a0c1c15b0956022c21a80c90672009c1ce8447006a07ec2af85170fc6060a19cc201066a00d40bc826a866b0ee41e3855e85d3277c43042a38e9a01ae03587c483af05e40eb8a35004d060e3a687c482b7022c21a848909420ca40138447006a05e40fb81b9053e0a5c21e83e30abe145c55940c5813203145548034826b28c454285870d561aa432b87a314be18ea074c8570db101de2c3806b8a4e1bfa021c06b0086032403b815b01d20a8c03540e98192010c035807705d20cd40c180c9008601ac03b82e901d212ac1af813485d3259420e8824826b04d41cc89db026a10741398181030e12f40138299015e003c54482e8866b29dc1cc8a50830701dc03580430192060a074c07700d6010c06480c501d21284133815b826a0e64067c135083a20941398181030e009c057800f019e0ba2074c07700d6010c064815b01d2060e0c1809913990a8e062807700860324133c53b03071074136415b80ee01ac02180c901d2127c09a839914e204d420e8273030220e40134135884a099c26240e980ee01ac02180c9095a0cbc062853b083a03141398181030e285c013407780d6010c46681810842023c20f837f019209ac3bb81b3001e131c446803480d71a6c509804301920a8c4608425013201ac03b85811232099c2a5855905da04fc0ef407780d6010c151842702b6160421a8315053623b4345865514622acc51189b90902044c29386d880d7010c15188c10132284c06481830d3601ac53b8025084e129419c815b00860a8c46084250116026421a8a131462032418a8267057e08144228447006a04fc0ef85170a96161c3e286ab04660bfc0748a7b020e01dc0b1406b884e056c02182a31182026450980c9095601ac135885f0c6e0cd2035c435062a218446084250116002414b8135004e0cb403589d28547010c509842701920c5452d817d04d609d4151869c90c323b434586551462288c514896709011a7637e87030eb21bfa34dc0c90086056c2138a130d3a230404c869b087a289a34dc435062a288434d8a5f04ea060e135818305d91a6e46a869a8d3b0c5452d817d04d609d415182970dbe1d34522869d1435109e021815b0912284c00484270942127c00b88610a0e25d42c082a3054a223c52d892114e201ac2128267020a04dc1278081113a1a443308725150121862448a13084e1284021815b019228ec4608425013221840be826b052e211422383e30b32273a430c08b1182223c43089d3886a274c198c84506621f1251dc41f14b620f44e580330285109e0218a1302b603242448a531476296c4608426866b111c19a4a5b883e10841cc808b004d28ee0be89cb04d604dc14b874d0ada1a443308a8514761bfa529c489095a0cbc529843511821094045802702fa09ac14b8a851565294e20f8421107a022c01980270286272a509ca13008529464b6800e948728bc0134a33811e09ca352c8110a361a92517c2a30b01272e0be810482af055c0ef4967951e1b7248dc59308b9221e2dc84b6904b062413947a1852a246a0adc04302b603243f2840100ca017441287a1065a1a12412c15b008603242008825110e1e34422488788020174032832d0f41209602e806506661e8614f8027110e09aa0adc15b00861f7419c80c9104a25b418a8967139612940078965083e026421a8447006a060c1358275052a288c54387a10eb31a5c3ac87fa8f431b7439085270f41288e36b871b145e1e824e7c035066a22340e6855e9397056c02180c9104a25b4254800f023a107c213c099088e109a29ec9930bf5109e19a813f00690cd652d803482b7122402180c9104a25b43ee815b093e128419a8023004a0e74341896712fa107c22384270a7a223400744278b32156c519855f084e003a4bec96d1395259e02180c9104a21123d0c2410f891a0e14a891512f9109e0e6810482b7010c3ee8489019220944b68967095a0cd43d08023073a288c34189cb150a107c212840b086a248413387c5046627ac03f815b084d272e4b2800e8a7712fc554853a93831cdc4d7c4130e59259e244832f053e1d5c135826d0a72221e0be800e904b0e6415c829f091209ac1368757012214e40be8a62856f2a840e8ca0d107a00c433640939552031441240438126010c2bc858103a20adc19982b1055a166c02dc4a100b50ade15b842283a3074404980430af2160415b8a8b110d2346450867f0ada1a542d886f311a21b8c36482c3115d221642786f283a3024c02185790b020adc44284a1135e0ccc06282ad069e0742475c47711d6161a442c5790b020adc24484ad0a961a1c2608a71035220e444742b786b20cbc24f82ad03a32b042cd4043808607445288093056e127c5388871908a108e37d841110e10f3e21a8460867702fc2d342e7813a0b9a198c527150d0af62c5852715210ade0e88043012603245288331091229c419a802308460adc422859506760af40b080e9049a0be40fc8884867729c4123833b14e610d413a869f0d521e8c52e8a5914ea219c39e42b7910e)) (q (ReplayFast.packedGroup 6 0x121412884a305d2050c2898023073625b41ff868282870a540d5824f12e60b44167814313960cd401a42e989920ba4289839b0e062a1420f84350d3e1f14354885b0ea50ba601289ef053a06ac119826b058209962b68799041909460fb80cf00e6121c24284ad04a2144c1cd83ff10e10946012802113de0a740d58757049625cc1ff8068841b2a142c441f7819e01cc10681f709460ba412785130736107c21a889f0d3d093e14b876683ef093c039848503ed093e0678073049e144c1cd841e849f01cc24283ff00e606ac10680cf09920a5c542841f06de09ac16085890d5216e44da8a58841b01cc06784c9041a10d43a688f8841b107c1b7874d0ada1a2c2dc8a85136a1bfa0adc5ad1121033e039848709da128428085030a9e154c04580cf13be02e40ad876310f624f20adc9df0116056c06882cf124600d20adc2f905fa037c12840cf8172033c3ab896300be094a067c43503bd02e6045842080e7002c03980b909221f742bc80cf0672056c33e82a5004e0de44be415b836619f2067c4a10a9618dc26040b980e6002c24880cf0172047c0948579144e1604152802702b6003c21e877682b70cc41ba84570b5502e6039800b09221f740678a850a6e12b431b80b9024603fc2bc8a270b02164415288a1041a009c2b683db0d120e8c3cb837302b60b042c441df914201aa067c4a1001601cc24887dd0c6e141c24f8017019e002409180ff0af216042ab854b0ab20a9401383a306e6056c1608265084210d4205824f07fe28f43d9415b84e6077c097c08f0069033e2508073001602e624887dd025e06cc2c0407382b601cc19e80b9019e2954133c0d10069033e05c853b07020de40678266867b002c039815b09221ddc19e812311990cf6005800f06730e0418984bf078a14ea0c7c7e70b11056e0ad833900e6002c248812b095a0494096818f01220584113840b0089063e19e8161084a063c14f433d8016022c20e802707460d74189800e8673056c0058491024a04b419c430f86920c4a0adc15b0946002c0fb830e8663108420f808b06ea009a187c15b061e0cc408f83398eee108404580270a8e003a187c15b001604a424842f386de107a0adc07305d2002c17984910c6e28cc21a84910c6e1a7c356867b05d22a1429b8339025e03fc139826b011610740ad89df07460f241dc803503be07842a2870085e701cc174800b05e6023c248863704e50ba654282e885e70cc40058073067218dc13582730152056c01383ff04ea04bc07f8637095a14dc187803503be0bcc1788703113a1a2c3d18a7508c21bea187c00b061d0ce631b8a8503660ba41354335868e003a198c00b09210cae14b885f13950c3e1ea837307450ba6160889f0b1101ce174807308920afc15e803485d7092449d42e980e6002c1748491025a2332174c073093e12840058641057a1dac260834f081e28544e842bf8a6a24aa15ec37f0a6612fa062c2cf01890a8e2c381fb8a4e2962039c073093e002c0fbc43d03e70ffc21141a5825a1d5a039c0730213002c1ff40fd8212084409c80fc80e701cc24f8422831b228447686890b5a1e5c0d2416184da09c40ea818c80e7058424f81d70842023c42283110eee01cc20741d781ca02620d2c2eb0b1226e44a587f70e9105863bb800b108a10840458161092204b40928027031f0dd400741618842022c250800b092218dc0ad826b05821d342b686890f2e252c37f415b83660afa0acc729082e1cea0a8c72b08261cd2099c1330d1e1bb20a0c6fd158a1c0a099c68f09061b62064c26b03960be2062c1fd05f9010e4ef826a8017010c187800b083d02664f1845e8017010c187800b02660314212809914710316021830f084a04cc0058699014a031404c80c9062a05040ad81510b2e129c1af832308ce287a0a8c00b0d3202940a88315095205642ca816082b310fc01a81f902b1056e064804302660c3c0628141084a002c34c80a5004202640a88aa1086a003418a815b031e129409887be831f03240218133061e0314212800b0d3205040118a8b0679056e0c7894d02b612944d58249153d063e2c9843f11fe0bf20adc4ab040a056617b823315390506006800b061e109434c8021031e029404c815109120c940a084350a6e12b4223803502b22a143e2823314e61d320acc1f905ee05640ef414189120034005830f084a1a64010818f014a02640a88aa1086a1284223803502821efa0abc2bd0b0d050625081fd05fa152c0a081de826b160419389d88267010c18781330fba031409a8321064e055c14d84350e9a22c452c41578b0204ca09ac043061e10940458a43026704cc021830f018a10940458099086a032418a8157094e0c8409a802704ea056c135415780860c3c06281330a6e10940458099086a0324192832b065212b42238027006a07cc0ab829f13be1d34198413380860c3c0628099084a04cc04581d7034a0a5452541a583ee277c19081a483ef10d415141d7819209ac0eb8321064e292c2c9842283af056c01341a5864e060e45286f882af05e40ab81b882b705e4176413380860c3c2128099018a056c04580c90266060c1908027053e09ac0bc81a5066a00d20c1c43501920c542558447006a07ec0eb826b04ea0a7c1ce83270abe145c2c386a90f4627cc52c84130e621d6439b41338086) (q (ReplayFast.packedGroup 6 0x634120814b0a0e1bd20a5c2170a4e161c41886ab0296195c0e442178482149c518835105021974354880d1296085c32986590cc60862140c6550f461c0c34b8643106a1fec1c8844d07f6096e051827a84330ecc10c81c30efe0e24184834506e2184c3174219876602fc01685c70c3e18c416681ef068a1724184825b0971085e392814b039325c4381418d8a4e086c2b687950f8a1a2c34886890cc21e5c406894b017e0ecc2dc81390276149c48885c7039217d4318882f03de063430341c9817e0ecc2dc813b005a171c30f8631059a07bc0e48606831b063400e8173109107be1d9830b0689072610b825b0ebe0c243bf418d8c2617d40c6415380461bf2077c0e51415039e0118a310a7e03bc2b781530e821bb436c8927022608ec264856d00161a2c32a87c70902039c1c98733062e042c38e858f039222ec2bf870e839308ec275866b0cde16fc02787ad0b3e0882085c113047615b4345865509020c5c49383930d2219842d781c90d2a16c434487970f8e07bc297810b058e0862085c23b0b8619ac27580191392084c0854219834613ac335866f0b8616fc05b828705c507be089823b0ada1a2c32a8481062e1a4433085af039208ec2b686910cc2236c24b84990d121e5c34587c50b120ecc05f89110ebe0fa44a340e7880a1604023896e81830304052c0a501cd054e07785070a4e03bc0118ab3086a054c11f81d98a9e04220a9c8ed0d22198439286890f2e252c0e38527156620341d9868b0b721f1c32a88a114621bf40a986c90dc61b9c48888db05861ff42fa861307d2181c0c6c21900060dc425a84b909aa07020a9c1c7017e0ecc48f81530da6170c01687fd0b6e17b402785490279054e48f81c707660fe44938113031903be01180ef05b6054c3a287490dba293c378823b0ada1f143ca86910d1204ec3308797050220320a9c02303b21bfa008c5bf0b7618042da81ef02a61064008428192960ecc05f83f90c3909462c983e10779077e1f089b283b32274345889b0a4e1f1421a818b0df90636488848109a617d4309830303820dc43bf418b8b720bcc3c040ef804623b434487970d22198434585b90f4619540c68a310dfa077c42686ff0e0628a44c989710b0a1344392880d106a1fec1818391033e03bc3c084b7076616a40b941438692003a094c6bb0e461af2039c7250e8d016e12082430d61008e0a1802303b213d4248805b00e6094408f812903160de433e8579146e166c1bc802701521ea2128c1430046076427a849100b601cc1288281055619f2140c4f50c6e13141bc8a3684a313d42c0827511a206cc27a812505620de40c541d980b601cc011814303b20944251812b054a1e9c15983c50afa0a042c88422854b04ac248425183b2016c0398023028609443d3848705660f142be82810b22233a140ca85110a1aac2d6856d14ae08cc19c4251950a160413a82ab0de6221442686af0b621c0436588af0de9076602d807302860a04542889d0de61a243cb82fc80e7016c011807309ea1e9c284848701160a942be825112c617c433a82ef03b2166c16b82e988821082128c14304a20a06251834284a3008c03987a70116016c27a825084b319a4356425191362a143ad87c480b7008c0a184ff00e6016c1288491025a04940c5867d06f20ac2128c02309fe01cc02d8507093e12840a186f30dfe149c1748ab080b7008c2bd84ff00e6016a0f2c431085e16da067c43d081d008e1f18023019e050c12884a304b21bcc0f2856d0466225436582410dea0a0424384f712bd0a062488281025a04941bf818a8673017c1184281892214ec09683791275079612c87030c121a243cb86910cc219ec34587a30b12161c36587010592079446d82810ae615c42a0897b05060e3445442818e0213242708339092204b4092818b001e0de401b8027012a16ec48b800708e6125a12cca850e061bcc140856d112a100c20e86a90f4626dc2b985710dfe1be423883f104b1107634f820d05920b2c37f8701136e1be420584110b4d102e4bd83b30cf2197c4064281950a1a2c34886890f4616e433d87970d3e083437f8701136e11c4433897b050109461f1814304a10cf638384130e11094637b825106790f8e01180cf07c6128c21943e382860d0a1a7c53908090d0e37b841307fe1be20d5c4150d65033e0a181ab019e13b4248812d0046049424f84a103160de401383c506861b4c20986d08687062c1bc834304662254120893b0de90d0e0c5837907021bcc1a1834e878b0194202435f811210821a7c18b06f2009c1c087bb0d56162c21a8347947e10821a1c027109a0aa437b800f00b208ac124833d88361ad219ac6150d5609742c4816d106506ae01180cf09da12840a181aa866309fc107825c8357227434487970de606ac17ec5890d960fe436f41ab8a2e192a067c0cf0046127c250814303550a06140828304ae0e2445441ab835615b4174c89504a31bdc2098a0283571a4434486610f2e1bcc36586ff0a4e11c4406894b0dee161c29583430596173432684170875050e242800a819f008c250889d0d121e5c37986df0dfe252c1fc86ca804701cc01184f7123a033c045829f0355033e0398023123a13e427b80cf0116050c0fbc9df0357109425d827082871d342b686890f2e07d421a88cc804707dc0678073090e) (ReplayFast.packedGroup 6 0x107a0acc08d02b2000a0c5c27704720b820acc4ef0016129417e81f2813b02740de408d83ae023400184a50046062c134815914c21c9a0acc02304d228c411a85870a4e05620c5c90113820a8c354842314b210f4293818a83af08040118003094a075c393826914c1075e10081d70d56195c234828083af075c53e821683af090404681d7042d09a646c884483af106c21e86b503ae1a9a120c2010046000c25283ff00161e344398876846b1aac32b8280842f000c25286f68403000c252818281ab26a4188840e812313cc048408d81aa0234011820107fe002c1d085148403008c21a8003094a009401083ff0016243c482878d001a29ac13441f781b619b20f7c29d158d035e27388dc81ab10d400184a501ae153c2a880d481af000c252800b0685023604688770aa2153c21a80230006129406b8421083e029c3c6840481af10d406ac45d08450236046800b086a0354210841f06f20d3a06ac003094a0234211800b086a0354013835f086a25e400580d5004e003c0f782bd1572035c04c41098b261e7a046c10900061294211843512f2023400788bd03df152c2a6845c811b1084553808d006a274456441e3849a039418041a7801e01544cf4153858209ca073c9bd004d03561ef838c81230a741008181024e06e2008c6a10fee0b1410b4003804612ac073800307ba004436b8091099213bc43b874505761bac11d856d0d161e8c3b0899d0e360354386414982fe27ea085c381061d00460738003002213bc0844011804612ac073800307ba14fc1f180910a9e154443b88fb004612ac15d88df099211a408580d5002223b43bc821882171b8449386cc81ab022c0fb401180221b7436a86cf08321ac420188ed11422acc364868b0b5a14bc29887f70f460dc4163815310de17ea008c3ef06a2042c46f88ed11422acc34586910d121a4c34a852f0a6219543d185af0f2e193c2d880d50e321b8c390811310de24dc1a9801081ab162c16087c70caa11a425782c70eba170c2e886170c7a069c39f87130de2259c493878f046a0e4c109814909d609d400c81e3129e035402841a78f8e1e8c32a83710c861db40d3828d0dd215d408980a10449042e20181ef131e042c38c41ef8d161a2432a87a30f2e1f642c582c1078a07bc1b8864304821c6419c8704848322d4120870a87c7008c25580e700060f8c1eec4f106f20f7419683a287c710d404884f3084214e4200424188321ada085c4190d71024600583ff0007000c01180e709560244085873105fa1ec2085c2fd083a0bf4277800b021508d623489270482263c34586550f8e087411a878f050e0e4c45943d38752125a085c3e3021624244c788b50d121c243cb858b05820f4a085c3e9131e1a243cb810a87c713bc1f8410b8b1611a4277856f095e14fc08583e287e30de41ee83a287a7052443a8a18877b0ac42c0409180461bf436580910df10ce647388a8812302444e1420393be061c13541c98862239206ec4110e31024601180e709560244120843d07c20ce406e86f4812310f401180e709560f8419c80030122072438b87ed040507262b683e106721f1428b82030e421a243cb858b05821f641f0833906a2072435386e303df0a7c0a4c26d04d6022c0a440918ada1a243cb84770d2219841e9868b0caa0f8419c81ef0e6e1c241b886430f8a1f642c5851705820b1c3ae876d012a21dc01388bd1052060404883bc83df0b6c234856d0d1619541f08339095e14fc1f88643084e07ba1f8c56d07c20ce429f82db0d2219841e984690d161a243cb84af0fb2162c1f88427878a042c37843f18f460dc410b400381ce0fc4001441d917e1b4a1f8c3f10df10fa620883e887c710441f186e887e30bf44e143e98a0e1c621f1c2c30fba1c2a19cc4f100160e32001c0030d95054e273828b0ae5000e4678435004612ac1f08003131e246c37a40dd87c2164c10184650a6614d406e80348007008c255815308d2039c345865504320ce410d80030e050f4e09d853113210f161608a93053e09ac42a826d030204c429c822e83df1a542d8868b0caa07ba159c39508f9001620a86c680070f841c686f90d160dc434487970d2219844c9844b086a0acc2c487b70a2e169c05b82030006090437a4003886a1a2c34886610d2a16c4001800484070f842c983c509e6080a1e2c7f3004d05260c08026800b094437a40038caa190c23487a306a2261417282e30eda16dc13c862f000a22dc30385c1006e000c1a2849b029211fc26486f3119a060445e83bd8ed6003a1c6c4f105dd0e2634a85b10d161e8c14689870ae90dc63d1865509ca24d44d3433988d212bc29f83390de21cdc08582510e410ce622582b304a2228419c41c988d21a2c32a81c90c861a4433087a302260a94240876d0b6e16ec18b862f000a22dc4a38006867316b412886f50fee1b7a159c4690d121e5c34886611326161405f82b3092d0bf62c6898a85df0de41d142b38766169a152c2911305039e07386fe85030ffc10cc3151032002a0d3c76d07a610b406984548203069c0804217930a25220f7c1a30c4100160028139068a126a0e4c31d09ca11f20a5c3b10609039e07380230956054c0a586ca831b149c2b687950d161a4434486610f2e20344a583b3058a02fc01685c70bda18c409e81ef01f2181a0a5ca3106a2))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac096805f004d0c3e561871a839b05ac0b381cd02890c1626f81150f110bf6471895a85df112c04b42d98b2224b43fa82ac81930b3c06442d584360b520acc45b02b10ae6238852a81fb11d407e42b7841e2aea0a5c38502950ace1c28304850313d42464241807205d211ac57710fa0ac210cc39b0a2103b6061812b02d6059c0fc8144818704944b040b18162030c0764217957e1cfa053c2170e6101a602080a700d1074e37584cb0dd906ae0d586c8838f14743a541af80622b2a0d6c1ad035e08ba0d5c8150dc5069e1c882b2831b04fc520412781c2117a087c4710a31002e00581ea8217091c16c410383fe0bda075c3a107fd033e11d8638811301bc00740238cc219ec29089910376150a001c02300061bf202cc0bf038e169a00fc2ab1259006e05f82c50b4d002e314860080131dcc2be40038012016400f800301260292001c0030046129c11a800900b212a41a8800b003e2a1406784c9028e112c07581030d161a4404486550cf6198400d87890a8615043e887cd021a06ec1d483d10c7a17a409e40eb88d20d440c682410b2210041ff87eb056d033e067809388020ffc0338a0c803f008c00184a706a208d40048059001613243b28095012603ac00f8103934a15b200fc51d0d161a4404486550cf619843c489a70a820f343e881150796007c1818633068903ae075800300b20a02075c0030046129c11a800900b2002c2648765012a024c1a8844b01d602242b6882b047a228c35c40898a3a1a2c34886550cf619843c489a70a821f4408a838b011103ae23486c5047a15b4345865504320ffc47440938dde1acc07584150dce0ffc45183610dc60c3c121856c81130ea447a400b80b2002411a8023000612a40a384a700160224518809307fe0292049c35107fe033c04985910af1024e049856d105608f435c40cf83561b9a052c0cf014a1af2067c41508221afa049c6890f2e024c11e84150e2e0bf439940a58832105439740938d721b0c11c82fc811308d40018089146e0de404940898046000c253823500b202242cd85788113002c08580cf087a2aac21080a508be0d7404440eb8c221ba206ec1d30206051202cc023000612a4253823500b203ac087812708d2037412680130df6104437c83ff065a0864288865303fe06d43c584b102c5049e11a80590016037437d83ff103d043e0118003094e08d402c81270046000c25484a7046a016406e824d0026043c27d876501be020403f8061014e1eac1f3842508420ae44a140eb8006008c25484a7046a0164075874708d203740d3873508020ffc030832d056e086432987971296002c01382c1049d03ae0758127855a1ed41bc800b07460f5429d40eb81ba1cf412680130b021d9406f808100c2039a06ec59101ca23da02cc00305de0ce401184a9028e129c1a8800900b228c40758013024e13240db884b004e0e8419a83ff01b9049e00182ef024d0cd61ff834e85df008c00184a7067212a40a383510012016451880eb150a004c11a833509961c74376882b0d161a4434486550cc21e5c177882f07b6276c38740dd86b2037438b4359861e20aa1a7c8c70dcd0ce608784c90046000c25384a9028e0d44004805914620cd4075ca850e3e1bbc3a3823901d5043e2c0823480b3016419c8003021e049e2cd85790469043e02c83390046000c2538059021e002411a800b019e276c448851d0d121e5c4424059821e002411a80230006129c38f86ef08d208e42b6868b0d1216b432a8797043201642cd85790eca02bc202812680b301642bb87650ee603843888461086a23aa02cc71f019e276c02c8710821f08d4001810f0687166c2be410f801208d4001810f0b020ce626483358046000c25384a900260024448830f8a3a1a2c34886550cf619842a083c905df11a428e82190f91043e38f86ef047215b434586890c0a1e5c3f482ef0e220b0c13b820f11d6043c12f42ef8042057e21e88cc824f1cf4073c4110e6901661618277041e0cd2004c2350046000c25384a900120aac02c85811096091c114815f024e009c1cf83a107360d94203841e80b308d40048023000612a41238059055608a202cc247023a1fbc155858109f61d9427e80e700b22a841c0800e81cf022c30680e68547092c02f80e10cc9033e1ed82ee801308d40118003094e12a400482350006166c0678957150a08fc21a89eb0f890636542871f0d8a1d1c12180eb831a1f12067c2350006166c01184a70952092c0098957047e15e42be844910960a8415880eb0ef62a840404009887a108400487e507fe0d64044c913019d002621e8421108a0ae40048241054610f4210884502160de415883bd09fa1d9429c8089045e0474007424184821cd217ec18d10ad002621e8421108a00241518700857b049c01342a3950a0dbc37f88ad0cd21ab42c48885058225a43ee808b0ef90026125843d084221141bc82b1001214e452642818e7a10643624273827e2802120c4150d8908d600180230281069e208873c8013049c08581a712be002455b88bd159e27f210bc73506321cda100c83b0af107f601d805083e722dc503859c83af060413841d583aa09b20acc1fd0a6a1162046c6550f8e22e43034003811a0564100800303ae2a8c1ff40038402000c2528023037907662f981c083af07644ac41bd91b2) (ReplayFast.packedGroup 6 0x9fc2ba83950076068430287c7041e0fbc4d2821f10d216942df85d50bf20904026c7a3133a09fc2ba8395007606843e3820f047a013420c827a8593112c3e387a304fe15d406789a5044721a407dc20f00761e8c13f8575133a0e5428986070342112c3e38515043d033e01d87a3133a068413f8575072a03ec3e3820f019e08ec10f886909d2145418f419787b221b42b0887f08c500ee3e3820f04fe088c07d86050f4626742ba839501420b2423c803b032e169427485df0c0e12cc285431f8f462674302820f0c0e0fe42598330832f1f1c107827f04461e8c2ba83fd032d098e10d831f1135065e3e3820f04fe088c30287a3133a065c13180390c8a02ec2ba80a1086620da18fc6fb0dea13944d2403b8f8e083c13f82230f4615d4050899d106e18141fb803b063e065c3228263017610ce04285dd0ba610ca18fc03b07ee02841ca85a50baa10ca164c7c7041e09fc11187a30aea028441b82c907ee00ec18f8433847a014218fc7a304fe15d44ce83950c0a083c2e785d50bb216940cb86450597098c165808485931f1c13f8837047a083c3d1899d112612bc3e3827f04461bf43d1827f0aea02844ce83950c0a083c1a9831f0b4a16fc2ef85d50bf209041648174856f1c0407dc7a30a7e267426d88e104fe219c2ba860501f60b54219809b056e146407889410bed10ce3d1899d09b609fc2ba839511c2219c302820f0b4a16fc28985df0bca17e430381190a3200f40788a6c85931e8c152827f0aea2674302820f07ee012c3038085017611ea07dc7a304fe15d44ce839511c2219c30287c7041e20dc111823d014216942df85df0baa17e412083f70096181c23d82c9059603ec219447b86621f7c23d80fa8327064c198451984fe083c12f82b70386064a28ac3f704f5144e0d089f901e9142e12e82630176142a23dc029010903d623d80f48a1f09e44104215842a172a0d9c1b3015e009a197c3db065e0db209ac40107fe01843b281348a131c0440e86fe8a03146c45642ab855613e60e7822884830144000824081b70b1c435407f851a10b4410406f86920d2c009806f00fa01fc02a80db023a182c01a4385858e0e12279c3490646242a222c443088a00d2176c44905d913ae3ec852f127d139607285930819138e05a8706811b0434046831e89bf15b43458655133113761da81bf0b85134629884d0889f0dc429e428589be0a1408a844e89a71494268c2c50b111256109804b044102362b2856901190b5e200849500ad017623482d6801f0174007405380a6003a02bc057001d015602a800e808301040074037806e003a0e7c301039e0bea267c0e508bd0fd62b2857107ea11f20e7c1cf13e1089e05781b3044e0ad2263c3ff0802018419987a713b912f618787208977138c14587da89631ce439d84cb0e790c6e377831b0dd508062be820108010116022800e86371b9418d86e6895b05cc2fc8629029512ae072859306010ce624f8338895316442c1420985f60c040e7820887a7253c1108549044a084c143892485af147c1e98540806300c416b449b89820f04262448f8e561cb418c87268913277c1364487831209c2242c53105921622168c2d1006905760ae830081db091c44b82a901d910161d084048907164415682fa85e3004c178406f869201ba1eec4a307b9103612687ae87e3128c3ea42d780660b5a1b4c3ff08020e8429c436790c61cc2147c4d9051e15ca1afc5670422084c003875f0b8e14c424c432189ea235a17ac2390fed0bc61f084a506d50af610284a510a107be27c89ba81870aec3e1406f8026092c038806f0186003a0edc2470cb5073612381ee82872134379410b93b609b2076cac7004d037e26e898c81b3110c4f6403f807e0934009807d07e2015406c80df01da07340a1840e81db037c01f89ec81bf004c06f80031131037e01f83f101b2004c126807d00aa07340a18013049a037c08580ec839b0474139803481db004c126803f00fa018c00180ed1345042e0068003039a0d9c15e403f800600fa06fc24d00be037c332403f80e2042c126801300c6017c03a80c3007e076c1a483688187003408e80c30c1600d41a589a283b700fc19082a9004e07fc0ed814502d1076e019802f03f205a43e582f682ab0aa4502802682170934009822b021605a4178866482170934332824d045a055408e822b0216004c07282f500fa004c0a2803303b62194206835e809308f41098048879b195448f87a308d620d43fd81a70799116e19783e2822f0f4408b85e70c7d116627986730ab9115e36782450d7111562708618889b0f4417ec1eb0c0618fa0f2c8e303ca0bf2219c08504c5109e0f384cf0a851076328871a880f128c4f443f3934a1b7a1f8c24d10b90fa627e8a2e87cf048c24643e38f4e009c2c081b3091908c6031823087bb092c32d43d58e8a1bc449386dc879b0a4413d40d381a60b8a1e5c62b0a8106060c084f309810f260be827084b312d412c8588878b0e3436343a988e212da1d1c70d0e220c64389439183022474262436f86de1dc4245438d8d8a0c643604385816e0b8a1b7c48f036a122a1b0c6f1135a1baa0eac1d504e10d7e1b58369073a0f9a1acc3f3043d0b4e169880c83a7074c377434f8dfa1bfc2658700801300242bc43398a02143a19ac021025a1e12196c29f12c6)) (q (ReplayFast.packedGroup 6 0x162a07fc6fb0113000c040c4170ded01f6222846080070fcc00186fb103e201403e83f300061bec380874d0a3a02040a086fd011208ec37f834f0fae1dbc22883ca81130fcc00188ce810302d440f407d8e9a226c1f982330006129404d8013040a05ac07f86fb0026104437c84f300f9014e00086f28007014c1eb826302ba226c009874d0fe20394119800300e200d40fc81b28007226c3a6823304c6057402983db00060f5c00987f1010201c401a4081827e050408f808880a70fcc131815d1136004c3a687f101ca08cc029808103f204fc17f80890b22050408fc3490609020622284ce80a7004c0728081036607fc139814109460cbc1b5816706da009c08f830d00a509ce2c88466836705a417f84a30b2205020aec2331136004c3a680e501021fc4066827303660dac1b284cf0946110c22281410f9607e42c88a0f02b906ce44d874d04660f6c1eb803503f21f2c0aec16902c6128c0d981410b220572139c89b002608cc3a680e50fe203341a4834b0812022401a87cb03f209cc0b4811f06ba05042c8846484c70fcc44d874d04c6077c17880d101350bbe2c782050ac614143e182ad05dd0d8e10d889a842b08540f940858b260212129c593088226c20e1c22b045e04ac1294173838605ca1aac40103a32a840e883fe829b1c7c0a6871c869b0d9c39a428588e214a43c8426387e6139444d41f18a860e3c2a2403d807a07c205dc4cd01750086010839080df092c037423984720a12100c58d0401068611c826282ab091c0aa40f5834203d2182c32512190be620b871885bf183c37442c990861c320e7ca310ada1a2c2dc84b70db21d0449386ec82bb05740e74173859205ca0ecc1d909390986367841d0e3908761e383bb08bd04d609a8400813f044c49381eb043a027c06f42138b0227d44ed41918586254c16f85db0eda064413040078426001a098c295045e08ac1238130856713ac16385a68077265c01d4135826a015a005c56d0d16195418286910cc219ec2dc86510996254425a854300ba008c00582b2831f164c43c818e810b081404240038b220ab424182f901c6000a168c2cf05a10cc6102824705f1088e012822314f20ffa18fc46909d6113a18dc20509550c260d3825a817b09dc10786250c461714302821f04ba02f4532430184721ef217dc6f9082a1ad202dc05b08ad0b9e14682e685ef00b430042ef849a2202175c1e70975054e0c3815285bb00d41ec844313650b4e18d86ec859711b424042c98bea1d72025c04b009e1da2118c24904610ade45185070d0a08ee03688a3144e08ea12cc34d06f901f602b808900f908ee2968ab50fd20de415641eb847607aa11ec5bf0c0107ae089879c808f0a241128357008e200424041bb8a461d720cac4dd0b6d063e15684a88187030c40140d181a20f0a0a6c4cb0e3501b62968764808b01b4022410f80c6092c095822c80f7022403d40f78b86240a05dc10f08e2147405d814d102203dc33385b90cbe19dc499414d8d561ab432f867b1265043e238851d0816161c35586a90cbe16e424b83af021d02ee28e80bb03d6204407b86690b721a8c33b85711016150207bc1bb031e02fc2e385eb0eba147408783a9032a1a84351865f0b5a19ec392856d0a8603dc0a6813c832b15cc2b880a3032a0e1c3b641eb8d521ab43d185b90cf615c40878541070e114c1e840bb831e06ec28e863d0c7e02ec2e186030b0e1f1441886a5058e1aa40a687a30b7207ac2b981950751063e0dd84710a3a16240c782d30f36096435586a90d5a0e1c1d7865f0f4616e433d87250ae60ea42a1854108a6065416e814d06aa113205dc4710c5a170c05f82d301760d120ddc4710a3a06ec356893911fa070c11e87748377147433d86610a8606ec392411d8a3a1a44344867b0f2e23f42a14029823a00a213fc29f03a9097e44985708483136426b85b6847b221c33b4125824a2452114c0b50e29034e14380d2844703ac01342098dae0c6436d419389fa0da20bac3e9004d03ee252836281df09ac0e582f6819f1f94467843d01de164c07288590552033c0a080e5049208a4096885905d503be07280ef0ce21c02077c53f01de0924072803f01f623c415440fb81f6073c10482fb1506034401a83b908cd03be072803f0492119407783db055213e207dc30103620822067c0e5007e09242c88671055502ee29382d30612096204dc205049a268204bc40100c227da042c4a10fa501363e080ec807b23f40f5403b801e1002014c2470fc1000e0ff8026800300043d1827f000615d43e3821b05de228404b80cf044500063d1827f000615d43e3814700021d5443440018f46267413f8575072a00ec0d08605041e169428985df0001000e16d86050f8e1e8c13f820f0aea0adc001842d013621a412f82c104c5000e3d1899d04fe15d41ca803b0342181410785a50bbe000c04b81470a2600063038029000203c4165825c805300ec3d1899d034209fc2ba83950b7e17e42dd85e30b4a177c302820f02321fec0ba803d010a00a405d8192800700ec3d1899d04fe15d41ca81a10b6e0adc0018605041e086c225859301ca033c28980fb0c0e226c20682c1066203c445b827a80071e8c4ce84c90076041c001848d0f4609fc1648575047a013421484150d7d013602686bc847b1e8c4ce8893095e) (ReplayFast.packedGroup 6 0x1a243cb86910cc21a2c5428a310e86013c0398589011a13440a384eb058e25aa005c00900c201f412a835100161c02011c21112d5002e0258147150a28c4019800b0e3a1d04376874d1056203c3ca868b0d22043432a867b0cc2008c23e87d100ba0c5c1a2813d0bde18ca005ca851462002c38d86eb0e9a20ac3c987c50f361a2c348811d022216e433d86610bea12dc21381c10931002e542800b0107112c041815b0d55020e542858909a60b1c001879312a20eb418e80f6809f1f1c32a87470e861b6c26a846b0226023424a8481124a013c1e9404b945a23b445080330d161a4434486550f8e19ec3cb80830e3a1d0437686d9026608e4493811311e60c5c2b3846f00960882041c5b90caa146c0d5854304c2079c065808d001901f64bb8a850e0228c437f86fd054201f449c86ab0cae16b423f856d020e292203ec2a1058225a40b683a90cce195c2d687890ada041c3a7400b8e9a002c371403380661cca035c4f500af015c42240618012060a02bc3790779014627a8aa70b0202241bc89da807310f4422842106f2022c0ba403386ce1cc4373846b0e9a15b4407868b0d221a2408a810d0b7219ec3cb800d902224e428d897b017e01f2004c009001a08a4006805705f10036004803309fe2844006874d0ada003401c8009006613fc2c088470d121e5c028843508920bb40ab89d1098205ec05740518842107c05480d4800f08440034039801200cc27f82128067002405a800d00ae1d34004847907de166c11b89d700c20b0c035820f04ee0b5401981930d561aa435785c50c0a16c43fc821f03321064532825d01a603c408c80390bca175c02840338f7a00ca035c00d00ae0b7a030c70f0e22146c2d987c480830a1c06f4009808200343a680090f7a10d4353404180d60ffc191840100120d543e0800d00ae1d3421080830cda010429c8087018e05fc061840f107e050c4e28275044e0cfc28b8105026e0b242f0884e8013015c004806b00ae003404987c10802276c03080c28013002406c859a80d707e402b81bd08920bb40358009030e166c0f184ef06f22772035c00d0e9a06f421a806a81b313bc2c089db00db0de42128067831e023c4e8405780ce036402b858d07c2119c07087c30af1015e06c806708021f041ff80610646015c09a840107fe0c8c02b80610f82009c036876502fe130421e8421035e19b209ac355004e276c0be826b087a00c41c1841e80db1f0403689dc81b30804033800d0802018406c87e90eca04d442382b50352126c1f2843d08be07dc21041358fd2276c09a81890445036603380d901d7131c1aa40d9801a000c2b686890f2e0ffc3c68167083d019e52b86890f2e03ac006840100ce1094210837f086a110401a86a701b20752075c00d012503660d989da80fb05cc3c1400d80fa098c006407d83de003610e87e508020034032807d03a10036032800d00760ffc3e08027087a07441e4841f1226036441e40c386861f0c2c0407d83ba1f72006c21d001900ce38583eb105d00be1bd8a94801b099c3f2826f07fe100403280c3002a06ec2c080eb121e067400681b50362206c2538165028a23e4019802f086a01f44f0426f880201944f242678fca1a12131c2a105620de455a421d85761fa20fcc40107fe1e3455041ef85420d520f1c9d1138d07762be87c30b3506ee3f289ea8367100403381b30849067628880af804e10040578580832706740c982ad0b1610d420f81b387320ffa0c9c1930b150686212877d04dd042e2c087e909f6022c43983bf05a2042a0c9c4350b0210840c9820c833b166c2d0400f8ad6003a0cbc3790989063e045813f1116205a0b5c0e50b2623da09fc381097d047e1bc853a82071644254888307b60ab207fc37f05a1022655480350882107a015c02b0875021629281ba804303942868591004214441cf827280fb0e7c1f2402183fe06dc0f1400380061bdc20b80890e06226c03e80210e021d3410286df07e608cc37d81a101ca164c25580850582277c08f408980fa0084380874d05b6234c2d1402180061bdc53e80ff11de04fc38183f30e9a039400186f700fa1b7c44d82330d52000420986f30df2022404b810305a202ec37f8021078207ba09fc3f30e9a039400186f70a7e01f42c884130df20ffc4838467066627fa07fc07d0e9a04fc16c80fe827f000c37b8a7d0e060b0429f813f07e61d34072807d00061bdc36f889b0466104c37c8097004a040c4ef86f300021aa40fa413f87e61d3407287030582000c37b853f00fa226c119843508261be404b8025020606dc0d480bb0dfe117c1f283b7043a130a044c297053227da03ec3f30e9a03fc0728089113604fc2c881e303f201f209fc13f028100f621c84370b0a15140ce88fd05ee00f20aec379083d04fe00186f707e608cc044874d113608142558a7c81131b7c1f9874d027e057438080890df60684072816b0e06164c07286df031e10d404c418f8582162c03e86a9059e014a0b5c593055a0abc14d87c307be28ac0ee8267031d059e21a869e82bb04fc001853f094d04fe09f81410e9a0ab400186f707e61d3420984170df21bec1ff80e50b22283a09fc0030dee0fcc3a6889b027e0bbc15683df14f904fe44d874d040a1b7c1f9870301121bec0d080e50b26065c16082d1023f1bcc00086a9079e))) (q (q (ReplayFast.packedGroup 6 0x107c0c382cf06f2010a023c019003a0014010856d0d121e5c345853f028e112c1f7802d0dc600041e687050e3a00c40308421086a10fc2c58153006900b62b686890f2e1a4433089930d160dc423486550f4600cc34a85b1005a02dc1638389047a012a016c46909d6264c18f802d051a180404e88208043164c010403389ce15cc0cf847e80470f8415e881301f5008621e890712aa00e200cc00908d21bc400e8147089600142b686910d1219843cb899309d6011c010872100321d2c0e3879b0f9a1f1405f80230065006600486f10a7e10f403380188043002422584690ada1a243cb86910cc2264c02384eb00421d2c0e3879b06761f12023c0090ada1a243cb86910cc213ac044401d800a007404686df0ada1a2c023831901261b6a023c56d0d161e8c1a986950b621a243cb86910cc200040028021008e1b34367807305120e1418f40478f8e195408980470de900862c9802104d1024e32a8113100a1e3a047c5930041023600e844b000a0fbc0468893146215b4493868b079a1b62046c8930dda1b244dc856d0f2a1f140e7868b0d1204ec09c86550f4616e43cb89a70c4215cc3c0858904ae12b200ec00908d2259c36e86f1089615b41ea868b0d221a2432a87c70cc21e5c3c7899309d6023400e874b05aa071c3e7879b0f9a1f1418180bf06be00cc30e401d801212bc36e89670f1e0e4c26486f10a7e00740278712803b007445d88b2811b002423484eb1326022652787c50676162200ec27d1185006600487210e262a4c1078277060220bc23b87b7017a062c1c282e3037e13742fe81ed003200740cc842b0321021e26084590aba072c103407580ea0262042c44100a1020e05080a3044901f63ae8085075a20b2002c00500f700240a04005800a233a039c09510ee013e21e804e800b001437c406b85220714410406788420186045887700cd001600286fc802710f41f0895508be10842c980c0800b00144524011801226ba002c6df000a015c008856d0d161a4434487a3011a19843cb8353054a004c1b889930b7e17b409e8843067e0bc4365405780121c0a008c74d06c6077c178809b01a21392002c6df000600142b6868b0d221a242d687a3011a19843cb8353054a004c20a86b108d213ac1b889930b7e00442f686b9027a201c15e400580120012010c3e112aa119c0ac8444803f0fec23e40138226229c34586550f461f1c0468353054a24dc24a85b7124a0b2a006c0130149002600685070011004e0678422801b015c0048013001a007c467400d801a0084075805680430024010867d055a0ccc1bc8320804313d400483f1056d004e067801f0fca108a006c00d003e1bec0098355103d004e00f86fb103e015c11d8008801b015c004800d0026033c3d0815080270034010801f0e7a002414d80570006039c00987ff1459004e00f873d0e860024126858107fe0e8420b85110e5607fc0da801302c604dc5428794801b1bf402b801f0012003406787a1084500360108003003e09542b6868b0caa16e4348867b0d121e5c006881f00120a6c00f81930b020b0442581a1049e0da2006c73b07d612c4374891f0f06189c078800c80bb0bb40284057803e1bec20c86b480a3222409784208073107c2108311148d0086004829b021602e43f4401f80120b6402b80090b222a14028801f00060bec07283cf0f89007e00f80510012164403082fa803f01445188009003e000c2b6868b0caa01ac010805d020609d414d82d3107e00e437c406b80a20bea030c24901ca0aaa02ec009004212a202bc8a30011007e00f800880a300242c887eb114615e416c857d036e08641568aa10809013e03384208017015411640098016002446740398f8e0d64303400b8016163421e823e8063023c174400b8062050c027800b0cfe000c3cd400b809e00c4030800b007213d400484a310821604140848b108e089c19283e3015a0bec009807a809f002c03580398062050c027803900060992027c1430ea2099201cc061001604ac1ee84a3001210f4210823f00d208d40e1403180160144030800b0072000c0188750807300e4030835108961c0437a8a850ada1a44344867b0cc21e5c03b86ff0d96142415c8939115607a41d982c703e203da01cc00b00c2128c21e88450842022c22d836e80630a8400484a307ba04ac0e180690be209c40ea80310f72082c06e803502ca0334207835b080e19d4249400b80c2002c01c874d13d61d44151876500ad00e601c870102861e6a01cc0390015012e172819b05c5010607c813c806715b434587c70caa170c04f896b132a01044a2400b80c20024005803300961d0c54b874d0f35012e1a8844b00961c5c462871d0e3e05343a686e30e0a11ac40787930ada1f144a8810d07561a241c5831707a207cc31e404b8df22a14027804b0e1d013e02783510996020a027c711150a012e3a689d480671bf41a8844b00661c5c462871d0e3e053438288850d561aa435686570b5a16e433d87fd0c4e15b428087830a82150c1d3817102de0f440a782fc80670d4422586f90e021bfc10d851b099600cc35586a90d5a195c2d685b90cf61ff4313898f0a021e0c2a08427074e03c408b40338a362212005c44b001201f45188a85001605341a681d30e9a00cc2b686890f2e1a4433087c50b12134c15940338ada) (ReplayFast.packedGroup 6 0xf403d4025807a0024119807b000204ac116806513ee00940764067882a019a006c03d001a01ec34280818002128c0ed400d80020204087800c8103000401e803f0096105c036404181da000200cc019048a010201ec03d001202044f5802b010727ac3a8818300df000417884a500dd020646780010376002203ac0cf000100f6010803c80b3127c429403d8002002401e8895009b033c53f403d8002003401e802b0d0900f60268000806f15b43d28a5e803b2824000400980ae00f401b81430dea002423c879b003a1c4201ec03d0896016401e80370286002427687bd087a112c44286a70f6e145c298813f098212fc2d3837906fe02cc01a89e702f60d1c0134059806e002423c856d0d221a24330879702ae01d42388725129613ac02c407595221c3c00e871c807b00f4467406b898212fc043855b093e16f201bc03700ad013e00082a9133500ee19b8000806f000401e856d0d121e5c34886610cf61a2c3d1803b0012013c21e806b03ea1c0437c84850a3a02ec3cd88e308aa07940e486ff0eda22a408883a509d625ec2a2847308ea13240f0859d0a760e041bc8037055226040a48539084101ae027803d0131013e000800d007b002401cc02b016a00e4342403b80d6002400082bb13ee04b415382310d6e106c271401d8f3615b4287868b0d121a5400e87a30f2e16c44bf894b03460e54274401d85860e22004c00900ae00740a1803b0e3600f4386403b80ae0074379814300121be401d86f4803b1bf4027800906320204380844b0ada1a2c1b8801d00ea0252040c00900d501d6047889280d70004384833d082a033c35b404f80020024006403d8e621e6c2b6850f0d161a2434a8389085e01d201dc2790ada143c34586890d2a0e2421787a30f2e16c406b8477105e0e140ca82e0803b15b4345865508d21e8c0198689104615cc4d3828304b60c5c2db83f50429002602b80090ada00f4000868b0caa10f420083ff062a2a6420f815d0f1a10843c3803b0cda04840bf88ca8013015c0a3803d001215b434586890d2a19543cb85b107fe0c542258a99003a09e423b8385105e0b0c17083b5037e169a00ec00107fe1f9421e841f02ba1e340768013061d002601e8009003a0084382403d80ae1bcc2b6868b0d121e5c34886610dfa1e8c06b80830df500ae3f28000803b0024386853f0059001e10d80018056022402b86df000e112c14480010e9a147441582eb0f3600743e288210d161a44162842f08621e8c3e3867b0cc216ec3b689170ec2178c0888497115603d41ab402b80021bd200ec28900021d3441582eb10421a2c34886890d2a1e8c33087970b6200742708760803b0a241c284d30a3a007413d81e905cd007613d806b0ace084424c84eb12d5001e37d881f00021d34040400383aa0212000c05700060004044804f119200743cd82c101761bb43e28435000d000601e801d0002022412a844b05b61e6c160802b0df2024c046402b8f3614743e2856d0d161e8c0154093812e0b5c091832a805700ac4708455054a1db2015c0bf0c36191c01582cc811b02d401c403d807a0b6c46f86fb0112226c2b6851d0f361a4434487c50cf61e5c21b843908a2262430e4089809e1c0201ec6fb000600040a382db009e104420b86f9016a1cac2b6851d0f361a4434487c50cf61e5c228803c809f000c02740838f46239c497831e80eb1e8c3cb85b1012625fa029c5b90111013e36f80570ada020c03a8053011a013c37c825508961a2c3d182a50d2a16c434487970d2219842dc80770dea0a243b084d1070a24a42d386ff0b0a0ec41d98471051e09040ec84b8809f020c000805309da013a042caa7010a00d204cc251012b05ac09440938346252c274405380ae007636f856d00a61a2a008c011003901d60418001016a100421e80390126107c04a809706220f9c03a840e807310f401c40958a0602ac2aa4093887a0b5c01c408d8042020a044c2f30969020e37d881f01031bec00080b50101002600483a280ff00241e24073801212f2036c009091d019e00480a68097002410b40498012165a021c0090b31010600486c6803b002439b401980121b72003c41f00a20de4101400580c2012407f842480031bf403d8001003200242b686890f2e1a44330868b0f46195423480050de21ba4371803301b601fc18f400580ae14fc002856d0d161f1c3d1886f05221c64410802d0226020a002c56d0d161e8c234865500661a243cb86910cc216b418f80050e320b1c17a40058ada1a2c3d184690caa00cc34487970d22198418f80db0de9000602b86df0ada1a2c00084690caa1e8c01986890f2e1a4433087c7003200141f7837109d6264c37d886f063e16ec2df85a50b6e10e42e985eb0c6217e442b8177000e00741f6813d10860c2c20b8344803b15a40f5801d03f9001e00c856d0d16195423487a300660dc434487970d22198427589930df621bc18f84390b160b042dd86310bd6181c0038043028e010442183410bfe269c4498049107d010e2c582c1107e010c024c0610912011e278806c8087224c49380e8803b044c07e878f00920c1c2ce40198012112c00283ef003a051c00c804706c2012c0168043061d012e234856d0d161e8c1a9865509b61a341848572808700241f7844b0ada1a2c1e6800107460c643a3843d00ba)) (q (ReplayFast.packedGroup 5 0x111c1684015808213c400a4011802214fc03d401d80b2019200bc24300590056004804d0006007c00d8205005201040328001057e0c9c1bb8313028a09641a482d1002a01b434381688023224c2648147000600240088743002e0064016871e802f007c00d8029008201640328001023e25740288327101100460048003007a01340238061007e0104013826d005e02c2007c04700c200fc0ea805c8007000c02b400b81761cca001c0090006005c007806f001600443a8856d0d161e8c2b98275087a014c4228421009211841cd808b00be009c03c801d00550046004800f002201ac0c1406f8012002c0018017001e1324029c049087a2114210803108c211740458397076e00fc02f8027006a01e400e817900a606e2007c00300f50006007800080db0cc4000406b87ba0002032c131000100a6014800080c724c4000405f865a000202cc1cd000101560aa8000800f001c08d4053835a0002027c007052501360488000808b042400040439036000201fc29f000100ee3248000805f0194000402b845e0002012c29d0001007e14a8000803b04b4000401b848e0002008c00100c6100c04b83330349000e00480110006007400587510ada1a243cb801f0056006c2c4851703f606040af401b88961d442b686890f2e1a4433080090582009437f80770dea1bdc142801a804b0184414815e803f0044012401d8002092c00e40118006004400083e1093e10f40938339066a009a008c00300160024000804307ba007c276801100c201640358055008a274200fc001093e0ce419a829f004e022c02f898102c1000e02b8017005e002c0158751001215b434586550f46007c2ba825f04ea0184001401f800200ec37e88931462007c37c402f80ae005c0178001001200f444987e5001628c421e808314b215b429380530d1500f6000803b80c21094042837904fd00be00b80010fca01ba012c02b0845004600080610021005e00087e5119d00460c48487053e13c40cb400b800209240048295001608ac0928055002e0394018802f05a203bc01a400b800200243d086f90002002c0678010802f01340004011882601b2005c00b00ea005c00080090f420a5421180e50b2600ec062807105b9002e00080090f42092414a803f0636108a004c00900161d44004800b002227aa00cc073048601fa008c001007a01ec08783dd0305002e004801100162252008c0010022033c0c14011801600240158894801b00641c682450411002e0128087010200440948009001a009404380810466002c01e815101762962005c0010256039402784f709220e74194845f001611140c2818c810f) (q (ReplayFast.packedGroup 4 0x69c3b6804f0b6e18d4542869f041a052c16382c50f0201f43a3400b80060032003c007000602940098128800f001451888930002000c005805b000e004c134400b800a28c444980010006225401080078006137c34040058006001403f8067000a0074024800300fe002420c804b087a10042308031137d00160048061000a057c01281d6800b000c0528009000200140238061007e09c40808042800b001400440018002051c0018011002a224c51880170a7e002c00c800f00e615b401b8823101e0a34145868b0d1210bc00386550f4603cc1fa85ca802f00440008147000627ac00b40158006005403f800100cd005e00b8003143a105401686c0802f000c35e8717002e1cc200ac0090002000c01e80a48023000437c80150006004451888930002000c37e801b0ae21a8432b865f08fa0c5405280230251006e00486f90036007c00184290df6164c022843d108a094c06480e3084200d4034837300a90076004805d059e061c03140158012000437c8003000a004620a807e801f1d0c05d8740800301ec0078a31000200441f781470006295c4f5868b10461bf43d185730146195423f8033034e001c2d283ed01e6181a007c00f00110006004801f003600a400e8001002a002402c80410052007c001802106ea0584413841f0076) (ReplayFast.packedGroup 1 0x841500061ad2000c6f90072015c000800904aa00144498a31000e003c0058037104615b4051868b0d221a2432a87a30b7219ec3cb803308fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425050 : (runProg 6 (evenMask 217) (s2425050,get4 s2425050 0) p2425050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h44 h45 h52 h58 h59 h61 h64 h107 h110 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have u51 := (R (R (R Z4071 u27 27) u91 91) u115 115)
  have u60 := (R (R (R Z4074 u27 27) u91 91) u124 124)
  have u63 := (R (R (R Z4076 u27 27) u91 91) u127 127)
  have good : Claims4 f s2425050 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1202,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),Z3550⟩,⟨(R Z579 u108 108),Z1490,(R (R Z2565 u52 52) u58 58),Z3835⟩,⟨(R u65 Z824 65),Z1639,Z2791,(R (R Z4073 u27 27) u91 91)⟩,⟨Z1039,(R u109 Z1895 109),(R (R (R Z3209 u110 110) u122 122) u125 125),Z1039⟩⟩,⟨⟨(R u70 Z277 70),(R Z1293 u58 58),(R (R (R u109 (R Z2325 u105 105) 109) u110 110) u125 125),Z3613⟩,⟨(R u6 Z651 6),Z1514,Z2686,Z3876⟩,⟨Z876,Z1720,(R u51 Z2813 51),Z4100⟩,⟨(R u6 Z1076 6),(R u70 Z1950 70),Z3319,(R u6 Z1076 6)⟩⟩,⟨⟨(R u65 Z399 65),(R u60 Z1393 60),(R u109 Z2412 109),Z3703⟩,⟨(R u71 Z714 71),Z1534,(R (R Z2748 u113 113) u125 125),Z4025⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),(R u51 Z1749 51),(R (R Z2880 u52 52) u64 64),Z4148⟩,⟨(R u7 Z1122 7),(R u71 Z2000 71),Z3380,(R u7 Z1122 7)⟩⟩,⟨⟨Z460,(R Z1452 u61 61),(R (R Z2484 u108 108) u110 110),Z3789⟩,⟨Z778,(R Z1609 u64 64),Z2767,Z4049⟩,⟨Z995,Z1841,Z2910,Z995⟩,⟨Z1163,Z2054,Z3477,Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1212 u72 72),(R u107 Z2214 107),Z3563⟩,⟨(R u109 Z613 109),Z1494,Z2583,Z3858⟩,⟨Z847,(R u1 Z1653 1),Z2796,Z4079⟩,⟨Z1048,(R u6 Z1915 6),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z1048⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1317 u89 89) u122 122),Z2341,Z3620⟩,⟨(R u70 Z667 70),Z1519,(R (R Z2695 u115 115) u124 124),Z3882⟩,⟨Z884,Z1725,(R u51 Z2818 51),Z4108⟩,⟨(R u70 Z1091 70),(R u7 Z1965 7),Z3328,(R u70 Z1091 70)⟩⟩,⟨⟨Z424,Z1413,(R u109 (R u107 Z2421 107) 109),Z3754⟩,⟨(R u71 Z726 71),(R u63 Z1549 63),Z2753,Z4032⟩,⟨Z952,(R u107 Z1774 107),Z2888,Z4160⟩,⟨(R u7 Z1129 7),Z2011,Z3386,(R u7 Z1129 7)⟩⟩,⟨⟨(R Z469 u66 66),Z1468,(R u57 (R u51 Z2490 51) 57),Z3806⟩,⟨(R Z787 u72 72),Z1614,Z2776,Z4055⟩,⟨Z1002,(R Z1849 u108 108),(R u57 Z2928 57),Z1002⟩,⟨Z1181,(R u57 Z2072 57),Z3498,Z1181⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z1225 57),(R u60 (R u44 Z2235 44) 60),Z3589⟩,⟨(R u109 Z625 109),Z1500,(R (R Z2592 u113 113) u122 122),Z3862⟩,⟨Z858,(R u65 Z1679 65),Z2802,Z4086⟩,⟨(R u6 Z1060 6),(R u6 Z1923 6),Z3306,(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1321 u122 122),Z2348,Z3645⟩,⟨(R Z682 u110 110),Z1525,Z2704,Z4015⟩,⟨(R Z894 u66 66),Z1733,(R u63 (R u51 Z2824 51) 63),Z4116⟩,⟨(R u70 Z1099 70),(R u7 Z1973 7),Z3339,(R u70 Z1099 70)⟩⟩,⟨⟨(R Z443 u2 2),(R (R Z1425 u91 91) u124 124),(R u44 Z2440 44),Z3763⟩,⟨(R u71 Z732 71),Z1563,Z2758,Z4036⟩,⟨(R Z973 u52 52),Z1799,Z2897,(R Z973 u52 52)⟩,⟨(R u71 Z1146 71),(R Z2033 u8 8),Z3413,(R u71 Z1146 71)⟩⟩,⟨⟨(R u107 Z507 107),(R (R Z1479 u89 89) u125 125),(R u57 (R u51 Z2499 51) 57),Z3817⟩,⟨(R u1 Z798 1),Z1627,Z2782,Z4061⟩,⟨Z1019,(R (R Z1874 u5 5) u45 45),(R (R (R Z3179 u58 58) u61 61) u64 64),Z1019⟩,⟨(R Z1189 u8 8),(R u44 Z2118 44),Z3512,(R Z1189 u8 8)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z1237 u27 27),(R u60 (R u44 Z2242 44) 60),Z3602⟩,⟨(R u6 Z638 6),Z1510,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3868⟩,⟨(R Z868 u2 2),Z1705,(R u51 Z2807 51),Z4094⟩,⟨(R u6 Z1069 6),(R u70 Z1938 70),(R (R Z3313 u124 124) u127 127),(R u6 Z1069 6)⟩⟩,⟨⟨(R u1 Z373 1),(R u60 Z1388 60),(R u63 Z2392 63),Z3668⟩,⟨(R u7 Z695 7),Z1530,(R Z2726 u61 61),Z4019⟩,⟨(R u51 Z902 51),(R Z1743 u66 66),(R (R Z2854 u115 115) u127 127),Z4140⟩,⟨Z1105,(R u71 Z1993 71),Z3373,Z1105⟩⟩,⟨⟨Z453,Z1433,Z2470,Z3780⟩,⟨Z771,(R (R Z1586 u91 91) u127 127),Z2762,Z4043⟩,⟨Z986,Z1828,Z2903,Z986⟩,⟨(R u71 Z1153 71),Z2045,Z3441,(R u71 Z1153 71)⟩⟩,⟨⟨Z565,Z1485,Z2541,Z3828⟩,⟨(R u1 Z806 1),Z1635,Z2786,(R (R Z4066 u27 27) u91 91)⟩,⟨Z1032,(R u109 Z1886 109),(R (R (R Z3205 u110 110) u122 122) u125 125),Z1032⟩,⟨Z1194,Z2126,Z3524,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1204,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3551⟩,⟨Z580,Z1491,(R (R Z2567 u52 52) u58 58),Z3837⟩,⟨(R u65 Z830 65),(R u1 Z1644 1),Z2792,(R (R Z4075 u27 27) u91 91)⟩,⟨Z1041,(R Z1901 u69 69),(R (R Z3210 u110 110) u122 122),Z1041⟩⟩,⟨⟨(R u70 Z278 70),(R Z1294 u58 58),(R (R (R u109 Z2326 109) u110 110) u125 125),Z3615⟩,⟨(R u6 Z653 6),Z1516,Z2689,Z3877⟩,⟨Z878,Z1721,(R u63 Z2814 63),Z4102⟩,⟨(R u6 Z1077 6),(R Z1952 u110 110),Z3320,(R u6 Z1077 6)⟩⟩,⟨⟨(R u65 Z405 65),(R u60 Z1394 60),(R u107 Z2413 107),Z3746⟩,⟨(R u71 Z720 71),(R u63 Z1538 63),(R Z2750 u125 125),Z4027⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),(R u51 Z1752 51),(R (R Z2881 u52 52) u64 64),Z4149⟩,⟨(R u7 Z1124 7),(R u71 Z2002 71),Z3382,(R u7 Z1124 7)⟩⟩,⟨⟨Z463,(R Z1453 u61 61),(R Z2485 u110 110),Z3801⟩,⟨Z781,(R Z1610 u64 64),Z2768,Z4050⟩,⟨Z998,(R Z1846 u108 108),Z2911,Z998⟩,⟨Z1174,(R Z2059 u72 72),Z3491,Z1174⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1213 u72 72),(R u123 (R u107 Z2215 107) 123),Z3564⟩,⟨(R u109 Z616 109),Z1496,(R (R Z2588 u113 113) u122 122),Z3859⟩,⟨Z849,(R u1 Z1655 1),Z2797,Z4082⟩,⟨(R Z1051 u69 69),(R u6 Z1918 6),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z1051 u69 69)⟩⟩,⟨⟨(R u7 Z297 7),(R (R Z1318 u89 89) u122 122),Z2343,Z3633⟩,⟨(R u70 Z670 70),Z1520,(R (R Z2697 u115 115) u124 124),Z3883⟩,⟨Z886,Z1727,(R u51 Z2819 51),Z4109⟩,⟨(R u70 Z1093 70),(R u7 Z1967 7),Z3331,(R u70 Z1093 70)⟩⟩,⟨⟨Z431,Z1415,Z2435,Z3756⟩,⟨(R u71 Z727 71),(R u63 Z1550 63),Z2754,(R (R Z4033 u27 27) u91 91)⟩,⟨Z953,(R u107 Z1777 107),Z2890,Z4163⟩,⟨(R u71 Z1139 71),Z2019,Z3388,(R u71 Z1139 71)⟩⟩,⟨⟨(R Z472 u66 66),(R (R Z1476 u89 89) u125 125),(R u57 Z2493 57),Z3810⟩,⟨(R Z789 u72 72),Z1617,Z2777,Z4056⟩,⟨Z1003,(R Z1850 u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z1003⟩,⟨(R Z1184 u8 8),(R u57 Z2074 57),Z3501,(R Z1184 u8 8)⟩⟩⟩,⟨⟨⟨Z187,(R u57 Z1226 57),(R u60 (R u44 Z2237 44) 60),Z3591⟩,⟨(R Z627 u69 69),Z1502,(R Z2593 u122 122),Z3863⟩,⟨Z860,(R (R Z1687 u105 105) u113 113),Z2803,Z4088⟩,⟨(R u6 Z1063 6),(R u6 Z1924 6),Z3310,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 Z313 71),Z1375,(R Z2351 u45 45),Z3651⟩,⟨Z686,Z1526,Z2707,Z4016⟩,⟨(R Z895 u66 66),Z1736,Z2835,Z4118⟩,⟨(R u70 Z1100 70),(R u7 Z1976 7),Z3341,(R u70 Z1100 70)⟩⟩,⟨⟨Z448,(R (R Z1426 u91 91) u124 124),(R u44 Z2446 44),Z3775⟩,⟨Z755,(R (R Z1582 u91 91) u127 127),Z2759,Z4037⟩,⟨(R Z977 u52 52),Z1800,Z2898,(R Z977 u52 52)⟩,⟨(R u71 Z1148 71),(R Z2034 u8 8),Z3415,(R u71 Z1148 71)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z1480 u89 89) u125 125),(R u57 (R u51 Z2502 51) 57),Z3823⟩,⟨(R u1 Z800 1),Z1628,Z2783,(R (R Z4063 u27 27) u91 91)⟩,⟨(R Z1025 u5 5),(R u109 Z1880 109),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z1025 u5 5)⟩,⟨Z1190,(R u44 Z2121 44),Z3517,Z1190⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1269,(R u60 (R u44 Z2243 44) 60),Z3608⟩,⟨(R u6 Z642 6),Z1511,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3873⟩,⟨Z872,Z1707,(R u63 Z2808 63),Z4095⟩,⟨(R u6 Z1071 6),(R u70 Z1941 70),(R (R Z3315 u124 124) u127 127),(R u6 Z1071 6)⟩⟩,⟨⟨(R u1 Z377 1),(R u60 Z1390 60),(R (R Z2404 u43 43) u45 45),Z3670⟩,⟨(R u7 Z700 7),Z1531,Z2736,Z4020⟩,⟨(R u51 Z905 51),(R Z1744 u66 66),(R (R Z2857 u115 115) u127 127),Z4142⟩,⟨(R u7 Z1116 7),(R u71 Z1994 71),Z3375,(R u7 Z1116 7)⟩⟩,⟨⟨Z454,Z1439,Z2471,Z3784⟩,⟨Z772,Z1587,Z2764,Z4044⟩,⟨Z987,Z1829,Z2906,Z987⟩,⟨(R u71 Z1155 71),Z2048,Z3443,(R u71 Z1155 71)⟩⟩,⟨⟨(R Z575 u108 108),Z1486,Z2548,Z3829⟩,⟨(R u1 Z811 1),Z1636,Z2787,(R (R Z4069 u27 27) u91 91)⟩,⟨Z1034,(R u109 Z1889 109),(R (R Z3206 u122 122) u125 125),Z1034⟩,⟨Z1196,(R u44 Z2128 44),Z3525,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1207,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3553⟩,⟨(R (R Z602 u5 5) u45 45),Z1492,Z2579,Z3839⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1647 1),Z2793,Z4077⟩,⟨Z1043,(R u6 Z1912 6),(R u63 Z3231 63),Z1043⟩⟩,⟨⟨(R u70 Z279 70),(R Z1295 u58 58),(R (R (R u109 (R Z2327 u105 105) 109) u110 110) u125 125),Z3616⟩,⟨(R u70 Z661 70),Z1517,Z2692,Z3880⟩,⟨Z880,Z1722,(R u63 Z2815 63),Z4105⟩,⟨(R u70 Z1086 70),Z1958,Z3321,(R u70 Z1086 70)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u60 Z1395 60),(R u107 Z2415 107),Z3749⟩,⟨(R u71 Z721 71),(R u63 Z1543 63),(R (R Z2751 u113 113) u125 125),Z4028⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R (R Z1768 u3 3) u43 43),(R (R Z2884 u52 52) u64 64),Z4151⟩,⟨(R u7 Z1126 7),(R u71 Z2003 71),Z3384,(R u7 Z1126 7)⟩⟩,⟨⟨Z466,Z1457,(R Z2486 u108 108),Z3803⟩,⟨Z784,(R Z1612 u64 64),Z2770,Z4051⟩,⟨Z1000,(R Z1847 u108 108),(R u57 Z2926 57),Z1000⟩,⟨Z1176,(R Z2060 u72 72),Z3495,Z1176⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1215 u72 72),(R u123 (R u107 Z2216 107) 123),Z3566⟩,⟨(R u109 Z619 109),Z1497,(R (R Z2589 u113 113) u122 122),Z3860⟩,⟨Z854,(R u65 Z1670 65),Z2800,Z4083⟩,⟨(R Z1053 u69 69),(R u6 Z1920 6),Z3304,(R Z1053 u69 69)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1319 u89 89) u122 122),Z2345,Z3642⟩,⟨(R u70 Z673 70),Z1522,(R (R Z2698 u115 115) u124 124),Z3884⟩,⟨Z889,Z1730,(R u63 Z2820 63),Z4111⟩,⟨(R u70 Z1095 70),(R u7 Z1968 7),Z3333,(R u70 Z1095 70)⟩⟩,⟨⟨Z433,Z1418,(R u44 Z2436 44),Z3757⟩,⟨(R u71 Z729 71),(R Z1555 u27 27),Z2755,Z4034⟩,⟨Z956,(R u107 Z1783 107),Z2891,Z956⟩,⟨(R u71 Z1142 71),Z2025,Z3390,(R u71 Z1142 71)⟩⟩,⟨⟨Z501,(R (R Z1477 u89 89) u125 125),(R u57 Z2496 57),Z3811⟩,⟨(R Z790 u72 72),Z1618,Z2780,Z4058⟩,⟨Z1004,(R Z1851 u108 108),(R (R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60) u64 64),Z1004⟩,⟨(R Z1186 u8 8),(R (R Z2086 u43 43) u45 45),Z3505,(R Z1186 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z1234 57),(R u60 (R u44 Z2239 44) 60),Z3593⟩,⟨Z633,Z1508,(R u51 Z2607 51),Z3864⟩,⟨Z863,Z1693,Z2804,Z4090⟩,⟨(R u6 Z1065 6),(R u6 Z1925 6),(R (R Z3311 u124 124) u127 127),(R u6 Z1065 6)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1386,Z2382,Z3661⟩,⟨(R u7 Z688 7),Z1528,(R Z2721 u61 61),(R (R Z4017 u27 27) u91 91)⟩,⟨(R Z897 u66 66),(R Z1741 u66 66),Z2836,Z4119⟩,⟨(R u70 Z1102 70),(R u7 Z1978 7),Z3353,(R u70 Z1102 70)⟩⟩,⟨⟨Z450,Z1428,(R Z2459 u64 64),Z3776⟩,⟨Z758,(R (R Z1583 u91 91) u127 127),Z2760,Z4040⟩,⟨Z978,(R u44 Z1804 44),Z2899,Z978⟩,⟨(R u71 Z1150 71),Z2038,Z3417,(R u71 Z1150 71)⟩⟩,⟨⟨Z554,Z1481,(R u57 (R u51 Z2503 51) 57),Z3826⟩,⟨(R u1 Z802 1),Z1629,Z2784,(R (R Z4064 u27 27) u91 91)⟩,⟨(R Z1027 u5 5),(R u109 Z1883 109),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z1027 u5 5)⟩,⟨Z1191,Z2122,Z3519,Z1191⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z1291 u58 58),(R u109 Z2317 109),Z3610⟩,⟨(R u6 Z648 6),Z1512,(R (R u51 Z2620 51) u59 59),Z3874⟩,⟨Z873,Z1710,(R u63 (R u51 Z2811 51) 63),Z4097⟩,⟨(R u6 Z1073 6),(R u70 Z1944 70),Z3317,(R u6 Z1073 6)⟩⟩,⟨⟨(R u1 Z386 1),(R u60 Z1391 60),(R u109 (R u107 Z2409 107) 109),Z3689⟩,⟨(R u7 Z701 7),Z1532,Z2742,Z4021⟩,⟨(R (R Z919 u3 3) u27 27),(R Z1745 u66 66),(R (R Z2858 u115 115) u127 127),Z4143⟩,⟨(R u7 Z1118 7),(R u71 Z1997 71),Z3376,(R u7 Z1118 7)⟩⟩,⟨⟨Z457,(R Z1450 u61 61),(R (R Z2482 u108 108) u110 110),Z3786⟩,⟨Z775,Z1598,Z2765,Z4046⟩,⟨Z990,Z1831,Z2907,Z990⟩,⟨(R u71 Z1156 71),Z2049,Z3445,(R u71 Z1156 71)⟩⟩,⟨⟨(R Z577 u108 108),Z1487,(R (R Z2562 u52 52) u58 58),Z3830⟩,⟨Z814,Z1637,Z2788,(R (R Z4070 u27 27) u91 91)⟩,⟨Z1035,Z1890,(R (R (R Z3207 u110 110) u122 122) u125 125),Z1035⟩,⟨Z1198,(R u44 Z2130 44),Z3545,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1210 u72 72),(R u123 (R u107 Z2213 107) 123),Z3555⟩,⟨(R u109 Z610 109),Z1493,Z2580,Z3854⟩,⟨Z845,(R u1 Z1649 1),Z2794,Z4078⟩,⟨Z1045,(R u6 Z1914 6),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z1045⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1312,(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3619⟩,⟨(R u70 Z664 70),Z1518,(R (R Z2694 u115 115) u124 124),Z3881⟩,⟨Z882,Z1724,(R u63 (R u51 Z2817 51) 63),Z4106⟩,⟨(R u70 Z1089 70),(R u7 Z1962 7),Z3324,(R u70 Z1089 70)⟩⟩,⟨⟨Z421,Z1412,(R u109 (R u107 Z2419 107) 109),Z3752⟩,⟨(R u71 Z723 71),(R u63 Z1544 63),(R (R Z2752 u113 113) u125 125),Z4030⟩,⟨Z951,Z1773,Z2887,Z4158⟩,⟨(R u7 Z1127 7),(R u71 Z2004 71),Z3385,(R u7 Z1127 7)⟩⟩,⟨⟨(R Z468 u66 66),Z1462,(R (R Z2487 u108 108) u110 110),Z3805⟩,⟨(R Z786 u72 72),(R Z1613 u64 64),Z2771,Z4052⟩,⟨Z1001,Z1848,(R u57 Z2927 57),Z1001⟩,⟨Z1178,(R Z2061 u72 72),Z3496,Z1178⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z1223 57),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3568⟩,⟨(R u109 Z622 109),Z1499,(R (R Z2591 u113 113) u122 122),Z3861⟩,⟨Z856,(R u65 Z1673 65),Z2801,Z4085⟩,⟨(R Z1055 u69 69),(R u6 Z1921 6),Z3305,(R Z1055 u69 69)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1320 u89 89) u122 122),Z2346,Z3644⟩,⟨(R u70 Z676 70),Z1523,Z2700,Z3886⟩,⟨(R Z892 u66 66),Z1731,(R u63 (R u51 Z2823 51) 63),Z4115⟩,⟨(R u70 Z1097 70),(R u7 Z1971 7),Z3335,(R u70 Z1097 70)⟩⟩,⟨⟨Z440,(R (R Z1423 u91 91) u124 124),Z2437,Z3762⟩,⟨(R u71 Z730 71),Z1562,Z2757,Z4035⟩,⟨Z962,(R (R Z1795 u67 67) u115 115),Z2896,Z962⟩,⟨(R u71 Z1144 71),Z2028,Z3412,(R u71 Z1144 71)⟩⟩,⟨⟨(R u107 Z504 107),(R Z1478 u125 125),(R u57 Z2497 57),Z3816⟩,⟨(R u1 Z795 1),Z1620,Z2781,Z4059⟩,⟨Z1013,Z1852,Z3158,Z1013⟩,⟨(R Z1187 u8 8),Z2117,Z3506,(R Z1187 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z1235 57),(R u60 (R u44 Z2240 44) 60),Z3596⟩,⟨(R u6 Z635 6),Z1509,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3866⟩,⟨(R Z866 u2 2),Z1701,Z2806,Z4091⟩,⟨(R u6 Z1067 6),(R u70 Z1935 70),(R (R Z3312 u124 124) u127 127),(R u6 Z1067 6)⟩⟩,⟨⟨Z368,Z1387,(R u63 Z2390 63),Z3663⟩,⟨(R u7 Z694 7),Z1529,(R Z2722 u61 61),Z4018⟩,⟨Z898,(R Z1742 u66 66),(R (R Z2853 u115 115) u127 127),Z4121⟩,⟨(R u70 Z1103 70),(R u71 Z1988 71),Z3372,(R u70 Z1103 70)⟩⟩,⟨⟨Z451,Z1430,Z2469,Z3778⟩,⟨Z769,(R (R Z1585 u91 91) u127 127),Z2761,Z4041⟩,⟨Z981,(R u44 Z1810 44),Z2902,Z981⟩,⟨(R u71 Z1152 71),Z2042,Z3418,(R u71 Z1152 71)⟩⟩,⟨⟨Z564,Z1482,(R u57 Z2505 57),Z3827⟩,⟨(R u1 Z804 1),Z1634,Z2785,(R (R Z4065 u27 27) u91 91)⟩,⟨(R Z1028 u5 5),Z1884,Z3199,(R Z1028 u5 5)⟩,⟨Z1193,Z2124,Z3521,Z1193⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1292 u58 58),(R (R (R u109 (R Z2323 u105 105) 109) u110 110) u125 125),Z3611⟩,⟨(R u6 Z650 6),Z1513,Z2685,Z3875⟩,⟨Z875,(R Z1715 u2 2),(R u51 Z2812 51),Z4098⟩,⟨(R u6 Z1074 6),(R u70 Z1947 70),Z3318,(R u6 Z1074 6)⟩⟩,⟨⟨(R u65 Z396 65),Z1392,(R u109 Z2410 109),Z3696⟩,⟨(R u7 Z706 7),Z1533,(R (R Z2747 u113 113) u125 125),Z4024⟩,⟨Z925,Z1746,Z2859,Z4145⟩,⟨(R u7 Z1120 7),(R u71 Z1999 71),Z3378,(R u7 Z1120 7)⟩⟩,⟨⟨Z459,(R Z1451 u61 61),(R (R Z2483 u108 108) u110 110),Z3787⟩,⟨Z777,Z1601,Z2766,(R (R Z4048 u27 27) u91 91)⟩,⟨Z993,Z1837,Z2909,Z993⟩,⟨Z1158,Z2051,Z3446,Z1158⟩⟩,⟨⟨(R Z578 u108 108),Z1488,(R (R Z2563 u52 52) u58 58),Z3833⟩,⟨(R u65 Z821 65),Z1638,Z2790,(R (R Z4072 u27 27) u91 91)⟩,⟨Z1037,(R u109 Z1892 109),(R (R Z3208 u110 110) u125 125),Z1037⟩,⟨Z1200,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3546,Z1200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425050 ok2425050)
