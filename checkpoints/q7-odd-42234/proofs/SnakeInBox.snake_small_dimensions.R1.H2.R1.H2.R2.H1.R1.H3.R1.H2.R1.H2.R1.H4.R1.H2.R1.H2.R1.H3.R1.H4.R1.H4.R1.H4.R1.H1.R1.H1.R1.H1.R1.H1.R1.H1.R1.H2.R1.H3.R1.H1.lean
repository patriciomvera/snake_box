import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2474100 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3326223) (lf 155655) (lf 155655)) (lf 3837174995301750308872) (lf 69823216705583) (lf 15772442819)) (node (node (lf 139273) (lf 12080021511) (lf 139273) (lf 139273)) (lf 11745452199) (lf 55531042054213) (lf 130307900137643)) (node (node (lf 119307280507029) (lf 105563317338136) (lf 119307280507029) (lf 119307280507029)) (lf 4353710855362368127014) (lf 16040845519) (lf 62129856716849)) (node (node (lf 106113677910173) (lf 12885721152) (lf 106113677910173) (lf 106113677910173)) (lf 4501284810151336165402) (lf 999920078253801626) (lf 8255266907))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (lf 8560081976655523119240) (lf 140200551866543) (lf 131407277777123)) (node (node (lf 12013756563) (lf 15435874311) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 15503843527) (lf 59930565189677)) (node (node (lf 120407194837147) (lf 116559507521576) (lf 120407194837147) (lf 120407194837147)) (lf 855784546461073558) (lf 1744981) (lf 1007715)) (node (node (lf 15235113123) (lf 119860995244116) (lf 15235113123) (lf 15235113123)) (lf 846779546229620890) (lf 121510733455517) (lf 140754468700348))) (node (node (node (lf 79791760533807327459983364) (lf 12080685108) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 837765199746654370) (lf 292766964886405152) (lf 62129454243941)) (node (node (lf 99516339658901) (lf 12080021521) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 129207314800843) (lf 138554371571884)) (node (node (lf 6241394717) (lf 126455917625396) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 14564253847) (lf 7852564565)) (node (node (lf 810740302977712260) (lf 15704342628) (lf 810740302977712260) (lf 810740302977712260)) (lf 68723570810909) (lf 69825364451407) (lf 140754603065566))) (node (node (node (lf 1679533) (lf 15436128358) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 9445602263833815416992) (lf 66528037642313)) (node (node (lf 100615985504407) (lf 15435874321) (lf 100615985504407) (lf 100615985504407)) (lf 4279914871868140847124) (lf 8707854109071898132676) (lf 140203773485287)) (node (node (lf 12819112095) (lf 138550679928886) (lf 12819112095) (lf 12819112095)) (lf 106115288703145) (lf 8120901657) (lf 141303956185305)) (node (node (lf 127005338427555) (lf 17046683760) (lf 127005338427555) (lf 127005338427555)) (lf 139100905971885) (lf 423388948413939744) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (lf 128104447402149) (lf 106115691405495) (lf 4280131071041755430980)) (node (node (lf 1187977) (lf 12482723847) (lf 1187977) (lf 1187977)) (lf 16040452263) (lf 116561454579844) (lf 129207851638955)) (node (node (lf 88520954912905) (lf 10201366552) (lf 88520954912905) (lf 88520954912905)) (lf 4353710854812276670486) (lf 5436448841) (lf 508967238280806448)) (node (node (lf 864779649745649808) (lf 136352327729216) (lf 864779649745649808) (lf 864779649745649808)) (lf 105016045559979) (lf 6241869909) (lf 563017031416119388))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (lf 58827831877675) (lf 7084410014100092207262) (lf 131407277777063)) (node (node (lf 46730922074131) (lf 917511) (lf 46730922074131) (lf 46730922074131)) (lf 864788446912544912) (lf 3837319128084159971396) (lf 62129722662989)) (node (node (lf 102815008776339) (lf 128654135607336) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 4280040988602572242964) (lf 811059)) (node (node (lf 55528088969251) (lf 14227996756) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026797) (lf 139103053717661) (lf 69826975227999))) (node (node (node (lf 237585) (lf 12483338298) (lf 237585) (lf 237585)) (lf 1053944579064422562) (lf 141300197744817) (lf 66528037642343)) (node (node (lf 6641530511650192507012) (lf 12482723857) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388643) (lf 1053962173398221003) (lf 62129856929871)) (node (node (lf 12684861595) (lf 138550545711156) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 14497136790) (lf 8121147495)) (node (node (lf 30239321546787) (lf 17046683748) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187741) (lf 14967070879) (lf 140203706269886))) (node (node (node (lf 647185) (lf 1089648) (lf 647185) (lf 647185)) (lf 15906349229) (lf 15235326147) (lf 136904835915945)) (node (node (lf 10671546515) (lf 917521) (lf 10671546515) (lf 10671546515)) (lf 103915996995733) (lf 7449747535) (lf 140203773485231)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (lf 136901614280873) (lf 16711884953) (lf 140754200363224)) (node (lf 8486285992611741450374) (lf 9298010295745849426076) (lf 50583441113120) (lf 3178761)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (lf 97318121808009) (lf 106115691372719) (lf 4280131069392286416932)) (node (node (lf 1204243) (lf 589831) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 43435608825923) (lf 1062978719843958954)) (node (node (lf 7969714099905612644488) (lf 136349643374616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 114912791199888) (lf 1007733)) (node (node (lf 11208532131) (lf 14630469704) (lf 11208532131) (lf 11208532131)) (lf 103916399583387) (lf 68725718605909) (lf 4612235521360850026556))) (node (node (node (lf 581639) (lf 1106053) (lf 581639) (lf 581639)) (lf 129204361732267) (lf 9371810785588483047582) (lf 127008828350631)) (node (node (lf 46732801187861) (lf 16912449543) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 3837319128084159954952) (lf 68726792429645)) (node (node (lf 837756402579759250) (lf 139649252048936) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023607) (lf 119311307415701) (lf 1851570)) (node (node (lf 55528894308389) (lf 14630551642) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 1135028616763637916) (lf 572024230804963390))) (node (node (node (lf 1286289) (lf 1089608) (lf 1286289) (lf 1286289)) (lf 7315234853) (lf 141300197728417) (lf 66527500754985)) (node (node (lf 7822230220957885309060) (lf 589841) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 6863008549520194945170) (lf 14027432139) (lf 62129856897071)) (node (node (lf 14832378013) (lf 12214403126) (lf 14832378013) (lf 14832378013)) (lf 101717107974297) (lf 5973385289) (lf 7986798647)) (node (node (lf 88858040197222780681601030) (lf 138553901154406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100906021045) (lf 17114587295) (lf 141304224751809))) (node (node (node (lf 1695889) (lf 16912523388) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 1017924579749298371) (lf 136355080093864)) (node (node (lf 1253401) (lf 16912449553) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 14027448523) (lf 1144045712696983726)) (node (node (lf 8191210140627843104918) (lf 128655343566906) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184537) (lf 52233044189211) (lf 1153058409375531192)) (node (lf 57727649128487) (lf 35738356244527) (lf 6778806339) (lf 3195149)))) (node (node (node (node (lf 873787397950718084) (lf 3211569) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 140200686117023) (lf 4353927054535982596166)) (node (node (lf 10403094675) (lf 14630469639) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 12027736546106338197510) (lf 68727060930667)) (node (node (lf 7969822190145161560200) (lf 100066832859176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530086) (lf 5704933443) (lf 1007735)) (node (node (lf 11476983971) (lf 917576) (lf 11476983971) (lf 11476983971)) (lf 102816351084699) (lf 8389369933) (lf 141304224522429))) (node (node (node (lf 1630343) (lf 10201636888) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 292768064666533936) (lf 1044962122311188646)) (node (node (lf 117108257235091) (lf 10200743953) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 129206375243971) (lf 139104127639725)) (node (node (lf 981886983952621714) (lf 12080185396) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953542185) (lf 118761551593620) (lf 8121131061)) (node (node (lf 99517145063587) (lf 136354072559706) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977645) (lf 8523604059) (lf 141304358887647))) (node (node (node (lf 1417349) (lf 14630821978) (lf 1417349) (lf 1417349)) (lf 11611234469) (lf 9445602264933595545776) (lf 62129454227497)) (node (node (lf 10256524826167014998022) (lf 14630469649) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4279914871868140961828) (lf 14832771277) (lf 69826438324303)) (node (node (lf 8117414157133615939732) (lf 126456051843126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184567) (lf 48933972287513) (lf 545000433883217976)) (node (node (lf 100617059377319) (lf 138554169589866) (lf 100617059377319) (lf 100617059377319)) (lf 106115557138589) (lf 6376103969) (lf 141304291852480))) (node (node (node (lf 1433759) (lf 10200743943) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 46734412128323) (lf 131407546245347)) (node (node (lf 3246879176145877778440) (lf 92369177608216) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 846776247694688404) (lf 14966972619) (lf 62129856946257)) (node (node (lf 2214830105) (lf 139650460008506) (lf 2214830105) (lf 2214830105)) (lf 9150449853405299277976) (lf 121510733373595) (lf 8389615675)) (node (lf 3837174995301750325284) (lf 35738356211743) (lf 106993846205060452603936802) (lf 3162383))))) (node (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (lf 97318121824421) (lf 69823216705567) (lf 15772442787)) (node (node (lf 270353) (lf 12080701492) (lf 270353) (lf 270353)) (lf 12819226795) (lf 55531042086981) (lf 131407411962059)) (node (node (lf 119307817394327) (lf 10201137176) (lf 119307817394327) (lf 119307817394327)) (lf 4353710855362368126998) (lf 8781650092566125297862) (lf 508967238281003088)) (node (node (lf 106113677910169) (lf 126456722931776) (lf 106113677910169) (lf 106113677910169)) (lf 4501275802401721630746) (lf 120960977551514) (lf 8255266875))) (node (node (node (lf 1122437) (lf 3309923) (lf 1122437) (lf 1122437)) (lf 8560118005452542083208) (lf 140200551866527) (lf 128108608643271)) (node (node (lf 801725406134829203) (lf 15436144742) (lf 801725406134829203) (lf 801725406134829203)) (lf 106114751783081) (lf 1035941177349128326) (lf 68726792478797)) (node (node (lf 102814874558611) (lf 119858042454056) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 4280059004650550607940) (lf 1007699)) (node (node (lf 8338730055520019054755) (lf 14227898452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855786745484361882) (lf 139103053766861) (lf 139104060407996))) (node (node (node (lf 79791760605864921497911300) (lf 12214255621) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053937981860438178) (lf 106115691421881) (lf 66527500755045)) (node (node (lf 117108525703317) (lf 12080783412) (lf 117108525703317) (lf 117108525703317)) (lf 12148170915) (lf 129207314768067) (lf 1957999)) (node (node (lf 6241624093) (lf 128654940913716) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 14966907031) (lf 7852564533)) (node (node (lf 810742502000967812) (lf 917604) (lf 810742502000967812) (lf 810742502000967812)) (lf 95509714830349899919622172) (lf 69825364451359) (lf 140754603065534))) (node (node (node (lf 918828892453732484) (lf 15704342533) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906250925) (lf 4765294659) (lf 66528037642281)) (node (node (lf 10671562903) (lf 15436226662) (lf 10671562903) (lf 10671562903)) (lf 103916265447603) (lf 1695823) (lf 131407411994831)) (node (node (lf 14966595743) (lf 139650191573046) (lf 14966595743) (lf 14966595743)) (lf 106115288703129) (lf 66526426767385) (lf 141303956185273)) (node (node (lf 127005875298467) (lf 138555109113976) (lf 127005875298467) (lf 127005875298467)) (lf 139100905971869) (lf 51683221241888) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (lf 128104984289447) (lf 106115691405487) (lf 4280131071041755430948)) (node (node (lf 1319057) (lf 12483354682) (lf 1319057) (lf 1319057)) (lf 16040583343) (lf 954875284410613892) (lf 1071986469458690250)) (node (node (lf 119307817394325) (lf 126454038577176) (lf 119307817394325) (lf 119307817394325)) (lf 101717107957911) (lf 62127843418185) (lf 508967238012370992)) (node (node (lf 864779649611399312) (lf 138551351017536) (lf 864779649611399312) (lf 864779649611399312)) (lf 105016045559963) (lf 6241869901) (lf 563017031416119356))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (lf 58827831894059) (lf 9371810785588751548590) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 1106032) (lf 46732801122323) (lf 46732801122323)) (lf 864788446912512144) (lf 3246987285079943315464) (lf 62129722662957)) (node (node (lf 120407194820755) (lf 11275206696) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136309) (lf 4280059004650550493204) (lf 679987)) (node (node (lf 55528894275619) (lf 136353669906516) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026781) (lf 1135028616763703500) (lf 69826438225983))) (node (node (node (lf 368657) (lf 12885426181) (lf 368657) (lf 368657)) (lf 1417261) (lf 141300197744801) (lf 62129454243913)) (node (node (lf 7822122132367603810436) (lf 12483436602) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282388627) (lf 1679437) (lf 62129856929839)) (node (node (lf 14832345243) (lf 139650057355316) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 122060287819926) (lf 8121147447)) (node (node (lf 56628540153895) (lf 128658296356966) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472891) (lf 140202699612367) (lf 141304359002361))) (node (node (node (lf 9961593105864873607174) (lf 16643981317) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486564) (lf 13624729795) (lf 16644907238)) (node (node (lf 12282159251) (lf 1187952) (lf 12282159251) (lf 12282159251)) (lf 99517816152213) (lf 6375989319) (lf 140203773452495)) (node (node (lf 12819095703) (lf 119859250413626) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 136903762026649) (lf 140754200363192)) (node (lf 8486322024707295297670) (lf 9298023808193998979228) (lf 1859683) (lf 3211529)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 106115691372703) (lf 4280131071041755185188)) (node (node (lf 1812111379) (lf 1105992) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 56629748359235) (lf 1071985919098699946)) (node (node (lf 7969822190145161576596) (lf 138548666662936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642841239) (lf 14027440272) (lf 958563)) (node (node (lf 11476967587) (lf 819272) (lf 11476967587) (lf 11476967587)) (lf 105015911276715) (lf 6241820749) (lf 563013732344234044))) (node (node (node (lf 1122439) (lf 1089553) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 9371806279240076607646) (lf 131407143297191)) (node (node (lf 83418980732527781374738436) (lf 16912539772) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 120410416455883) (lf 68726792429613)) (node (node (lf 981871590655615122) (lf 100067638165556) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772715033) (lf 121510330671253) (lf 8389599349)) (node (node (lf 55528894341157) (lf 126458467762266) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 1135028616360984732) (lf 572024230268092478))) (node (node (node (lf 1417361) (lf 14227767301) (lf 1417361) (lf 1417361)) (lf 7315365933) (lf 141300197695649) (lf 57731273269289)) (node (node (lf 1237015) (lf 1187912) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 13758980293) (lf 69826572574799)) (node (node (lf 12684861589) (lf 116560447045686) (lf 12684861589) (lf 12684861589)) (lf 136901614297269) (lf 8120901717) (lf 2039929)) (node (node (lf 88859811084653856798556166) (lf 139653412798566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021037) (lf 1144036915530023070) (lf 141304291885304))) (node (node (node (lf 1302663) (lf 17046683653) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 1613893) (lf 16644907176)) (node (node (lf 48930482233367) (lf 16912621692) (lf 48930482233367) (lf 48930482233367)) (lf 846777897163571364) (lf 14966989007) (lf 1076488969238724782)) (node (node (lf 1318945) (lf 12483166266) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 4501428942933745877018) (lf 8523849851)) (node (lf 31339370061861) (lf 35738356244511) (lf 6778806307) (lf 3244301)))) (node (node (node (node (lf 1089541) (lf 3309885) (lf 1089541) (lf 1089541)) (lf 128104984289417) (lf 105015911309487) (lf 4353927054535982596134)) (node (node (lf 12013707411) (lf 14630838362) (lf 12013707411) (lf 12013707411)) (lf 62126769446953) (lf 13893165251) (lf 62129722712141)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 855785096552530070) (lf 5704933395) (lf 974947)) (node (node (lf 12013854883) (lf 16643981384) (lf 12013854883) (lf 12013854883)) (lf 855787295844221098) (lf 8389369885) (lf 139104127525053))) (node (node (node (lf 1122313) (lf 11274616837) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 292768064666533920) (lf 1071984270166769830)) (node (node (lf 99516339626131) (lf 10201735192) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 129207314784459) (lf 138554371817676)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 120960574849172) (lf 8389566565)) (node (node (lf 99517413499043) (lf 138553095848026) (lf 99517413499043) (lf 99517413499043)) (lf 35738221977629) (lf 6376087583) (lf 141304358887615))) (node (node (node (lf 1679493) (lf 819205) (lf 1679493) (lf 1679493)) (lf 12684992683) (lf 9445602264933595545760) (lf 66527500738633)) (node (node (lf 87421443301523) (lf 14630920282) (lf 87421443301523) (lf 87421443301523)) (lf 4279914871868140961812) (lf 14832738501) (lf 69826438324271)) (node (node (lf 6375858207) (lf 128655075131446) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 66526426865689) (lf 4464643554372395663416)) (node (node (lf 127005338443943) (lf 139653681234026) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472885) (lf 6376071201) (lf 141304157634752))) (node (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 55531042021443) (lf 131407546245323)) (node (node (lf 3246879176145877762056) (lf 98966247473176) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 846777897163456660) (lf 16040714443) (lf 62129856946225)) (node (node (lf 4362346525) (lf 12885491776) (lf 4362346525) (lf 4362346525)) (lf 1531963) (lf 122610245001371) (lf 8523833451)) (node (lf 3837138962656239321096) (lf 69823350956087) (lf 15772475619) (lf 3211535))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335525) (lf 69823216672815) (lf 1053968771877191842)) (node (node (lf 401425) (lf 12214255623) (lf 401425) (lf 401425)) (lf 16040452267) (lf 117111747289283) (lf 131407411962027)) (node (node (lf 119307280507017) (lf 116558433779736) (lf 119307280507017) (lf 119307280507017)) (lf 4353683833214512447510) (lf 5436465225) (lf 508967238281003056)) (node (node (lf 106113677893785) (lf 128655746220096) (lf 106113677893785) (lf 106113677893785)) (lf 4501284809600976371738) (lf 122060489179290) (lf 8255135803))) (node (node (node (lf 1220741) (lf 3309933) (lf 1220741) (lf 1220741)) (lf 8560118009301034123400) (lf 140200551833775) (lf 128108608643239)) (node (node (lf 1220629) (lf 15704342535) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 44535120453701) (lf 68726792478765)) (node (node (lf 120407060603027) (lf 11275108392) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558581) (lf 3394597273064513765396) (lf 1007667)) (node (node (lf 1351717) (lf 126458065109076) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 139103053766813) (lf 1153060608667254972))) (node (node (node (lf 684626317392527492) (lf 12214902838) (lf 684626317392527492) (lf 684626317392527492)) (lf 1053944579064430763) (lf 141300197744829) (lf 57731273498697)) (node (node (lf 117110136316053) (lf 12214255633) (lf 117110136316053) (lf 117110136316053)) (lf 12148170899) (lf 981897982156300482) (lf 62129856929895)) (node (node (lf 10805813403) (lf 12080513076) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 14899937478) (lf 7852433461)) (node (node (lf 810742502202318980) (lf 16643981412) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115557187765) (lf 14967070927) (lf 140754602934462))) (node (node (node (lf 253969) (lf 15704563818) (lf 253969) (lf 253969)) (lf 12684992677) (lf 13356277955) (lf 62129453998121)) (node (node (lf 12282175639) (lf 15704342545) (lf 12282175639) (lf 12282175639)) (lf 101716973740197) (lf 5436465223) (lf 131407411994799)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (lf 136902151184565) (lf 16711885013) (lf 141303956054201)) (node (node (lf 127005875364007) (lf 139654620758136) (lf 127005875364007) (lf 127005875364007)) (lf 7084401006900703232156) (lf 51683221176352) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 1204359) (lf 1204359)) (lf 128105521160359) (lf 106115691405471) (lf 3984965149814424109092)) (node (node (lf 1450129) (lf 12885426183) (lf 1450129) (lf 1450129)) (lf 8781505959783715651750) (lf 116561924366468) (lf 1071986469458690218)) (node (node (lf 119307280490633) (lf 128653061865496) (lf 119307280490633) (lf 119307280490633)) (lf 105015777091751) (lf 7583965261) (lf 508966138500743216)) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (lf 103916399648939) (lf 8389369947) (lf 563017031415988284))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 9371810785588751548574) (lf 131407143526599)) (node (node (lf 29139004497941) (lf 16643981319) (lf 29139004497941) (lf 29139004497941)) (lf 864788446778294416) (lf 3837319124235667931144) (lf 68727060930637)) (node (node (lf 120409073901723) (lf 136350717116456) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558569) (lf 121510599237829) (lf 4501537042519412064306)) (node (node (lf 29140078370853) (lf 138552693194836) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 995415378645057692) (lf 572024230805094494))) (node (node (node (lf 630801) (lf 12885991488) (lf 630801) (lf 630801)) (lf 4094009387) (lf 141300197728441) (lf 62129454243881)) (node (node (lf 7822230218758660702340) (lf 12885426193) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550824099) (lf 7315497029) (lf 69826572574823)) (node (node (lf 10805813397) (lf 102266795671606) (lf 10805813397) (lf 10805813397)) (lf 106115288719541) (lf 14899789974) (lf 8523800679)) (node (node (lf 56628540137507) (lf 15435956326) (lf 56628540137507) (lf 56628540137507)) (lf 103916399665325) (lf 140202699612319) (lf 141304359002305))) (node (node (node (lf 1302673) (lf 16644087928) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 15235342531) (lf 136355080093864)) (node (node (lf 12282224791) (lf 16643981329) (lf 12282224791) (lf 12282224791)) (lf 103916265447573) (lf 7449731143) (lf 140203773452463)) (node (node (lf 14966579351) (lf 12483067962) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 136354006204568) (lf 140754200232120)) (node (lf 1384489) (lf 1564735) (lf 6913040483) (lf 3227913)))) (node (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 140200686117047) (lf 1892455)) (node (node (lf 5570207763) (lf 14227767303) (lf 5570207763) (lf 5570207763)) (lf 35737416605737) (lf 56630151028807) (lf 1941613)) (node (node (lf 7969822186296669536392) (lf 139648178307096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 100617327796375) (lf 14027423888) (lf 958547)) (node (node (lf 12013838499) (lf 15435874376) (lf 12013838499) (lf 12013838499)) (lf 105015911276699) (lf 8389369941) (lf 141304224653533))) (node (node (node (lf 1237127) (lf 1187973) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 1581121) (lf 1071984270166999238)) (node (node (lf 86321931657363) (lf 17046683655) (lf 86321931657363) (lf 86321931657363)) (lf 3557187619) (lf 129206509478091) (lf 110016824868412175078228012)) (node (node (lf 981886983952629915) (lf 102266661453876) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136297) (lf 120960776315076) (lf 8121131109)) (node (node (lf 88253503491431971867082756) (lf 128657491050586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860077) (lf 1826911) (lf 572022031244836926))) (node (node (node (lf 1679505) (lf 14228168788) (lf 1679505) (lf 1679505)) (lf 3984766962290204688420) (lf 141300197630113) (lf 66528037642341)) (node (node (lf 30238247673875) (lf 14227767313) (lf 30238247673875) (lf 30238247673875)) (lf 33538661720085) (lf 14832738507) (lf 69826572574767)) (node (node (lf 14832345237) (lf 119858981978166) (lf 14832345237) (lf 14832345237)) (lf 106115288719529) (lf 5973385241) (lf 545000433883349080)) (node (node (lf 100616656707747) (lf 15704391786) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021021) (lf 6376104025) (lf 1157564759124410560))) (node (node (node (lf 1433735) (lf 17046741118) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 42336097181763) (lf 1925227)) (node (node (lf 3246879176145877778452) (lf 17046683665) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 846777897163571348) (lf 16040730831) (lf 1144045712696787118)) (node (node (lf 2214846489) (lf 136351925076026) (lf 2214846489) (lf 2214846489)) (lf 7084382990303170461848) (lf 122610379350219) (lf 8389615723)) (node (lf 31338833158153) (lf 69823350956091) (lf 7181492323) (lf 3260685)))) (node (node (node (node (lf 73733) (lf 3227975) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 105015911309471) (lf 4353900032388126785574)) (node (node (lf 10403111059) (lf 819207) (lf 10403111059) (lf 10403111059)) (lf 91880723694654925561987088) (lf 127007486173379) (lf 62129722712109)) (node (node (lf 10404368998033204142098) (lf 105564391079976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 828762948696850582) (lf 6107586627) (lf 974931)) (node (node (lf 15235080355) (lf 16912449608) (lf 15235080355) (lf 15235080355)) (lf 855787295844221082) (lf 121510733455565) (lf 140754468831452))) (node (node (node (lf 40134926082057) (lf 11275378728) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 292768064666468384) (lf 1071983720075411622)) (node (node (lf 117108525670547) (lf 11274616849) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 120410416439491) (lf 138554371817644)) (node (node (lf 2214830107) (lf 119858847760436) (lf 2214830107) (lf 2214830107)) (lf 66524816023605) (lf 14967054535) (lf 8389566549)) (node (node (lf 99517413531813) (lf 139652607492186) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311925) (lf 8523604047) (lf 141304358756543))) (node (node (node (lf 1417373) (lf 1089636) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 9445602264933595480224) (lf 66527500738601)) (node (node (lf 100615582834835) (lf 819217) (lf 100615582834835) (lf 100615582834835)) (lf 4279896855820162596884) (lf 15906480325) (lf 69826438291535)) (node (node (lf 10805829787) (lf 12214730806) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 8120901705) (lf 545000433077911608)) (node (node (lf 127005875314855) (lf 16643981424) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472877) (lf 6241853473) (lf 3162371))) (node (node (node (lf 1695919) (lf 11274616839) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 46734412161093) (lf 131407546245291)) (node (node (lf 88520954929301) (lf 100065759117336) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 14966972615) (lf 62129856913489)) (node (node (lf 4362346521) (lf 116561118134336) (lf 4362346521) (lf 4362346521)) (lf 4501284810151336230954) (lf 122060556427466) (lf 8523833435)) (node (lf 3837174991453258285064) (lf 69823350956063) (lf 15504007363) (lf 3244303))))) (node (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 69823216672799) (lf 59930162274341)) (node (node (lf 663569) (lf 12214919222) (lf 663569) (lf 663569)) (lf 12819226791) (lf 112163408068740) (lf 131407411765419)) (node (node (lf 119309428007063) (lf 119856968712216) (lf 119309428007063) (lf 119309428007063)) (lf 4353710855362368028694) (lf 7583965263) (lf 4169459615997977296944)) (node (node (lf 725166411895472272) (lf 12885819456) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559987) (lf 1810525) (lf 2072701))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (lf 8560118009301034107016) (lf 140200551833759) (lf 131407277777095)) (node (node (lf 29138736029715) (lf 15704580202) (lf 29138736029715) (lf 29138736029715)) (lf 797232803100295312) (lf 40136939708425) (lf 68727060930661)) (node (node (lf 120409073885339) (lf 126455112319016) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 4280059004650550607892) (lf 811091)) (node (node (lf 29139809902627) (lf 128657088397396) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026805) (lf 139103053717709) (lf 2089087))) (node (node (node (lf 756683911430455428) (lf 12482723845) (lf 756683911430455428) (lf 756683911430455428)) (lf 1053944578930204834) (lf 141300197744825) (lf 57731273498665)) (node (node (lf 117110136348821) (lf 12215001142) (lf 117110136348821) (lf 117110136348821)) (lf 12550856883) (lf 1053955576194228418) (lf 69826572574827)) (node (node (lf 10537361557) (lf 136351522422836) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 14899937430) (lf 8523817079)) (node (node (lf 1368103) (lf 16912449636) (lf 1368103) (lf 1368103)) (lf 106115557187757) (lf 17114587355) (lf 1153061708313116862))) (node (node (node (lf 385041) (lf 917509) (lf 385041) (lf 385041)) (lf 15906218149) (lf 13624713411) (lf 66527500509225)) (node (node (lf 100615985488019) (lf 15704662122) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740181) (lf 6376005711) (lf 140203773485263)) (node (node (lf 12819095707) (lf 12482838586) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 14564368537) (lf 136904835801273)) (node (node (lf 6715398561535624495238) (lf 139654889193596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808194401632412) (lf 51682952740896) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (lf 128104447402121) (lf 140200686117051) (lf 4280113054993776934948)) (node (node (lf 1712273) (lf 12886007872) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 1630279) (lf 1071986469458493610)) (node (node (lf 6789122479188201341064) (lf 10201464856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 7583965257) (lf 974965)) (node (node (lf 2617548835) (lf 14227767368) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 6241869853) (lf 563017030879117372))) (node (node (node (lf 319495) (lf 1089543) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 9371810785588751483038) (lf 131407143526567)) (node (node (lf 46732801155093) (lf 16644104312) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 3837319128084159971336) (lf 68727060930605)) (node (node (lf 120409073868947) (lf 138549740404776) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558553) (lf 121510599237781) (lf 1859763)) (node (node (lf 55528357437477) (lf 139652204838996) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 1135028616763703452) (lf 572024230805094462))) (node (node (node (lf 9887797121271134814212) (lf 589829) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315267629) (lf 141300197728433) (lf 66527500755017)) (node (node (lf 7822230220957683957892) (lf 12886089792) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824083) (lf 7315628109) (lf 62129856897103)) (node (node (lf 12684894365) (lf 105565330604086) (lf 12684894365) (lf 12684894365)) (lf 101717107974313) (lf 1777753) (lf 8523800631)) (node (node (lf 56628540203047) (lf 136354877866086) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665309) (lf 17114587343) (lf 141304358969537))) (node (node (node (lf 1433745) (lf 16912449541) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 15235375299) (lf 15638249640)) (node (node (lf 6715326495144419672198) (lf 16644186232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973625493) (lf 7449862223) (lf 1144045712696983758)) (node (node (lf 14966841503) (lf 126456320278586) (lf 14966841503) (lf 14966841503)) (lf 136902151184553) (lf 1794139) (lf 136904768684216)) (node (lf 26940786663461) (lf 35738356244535) (lf 7181475939) (lf 3178765)))) (node (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (lf 128104447385737) (lf 140200686117039) (lf 61029808136231)) (node (node (lf 10134659219) (lf 14228185172) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 12027628456416746422278) (lf 62129722712165)) (node (node (lf 7969822190145161576584) (lf 98967321215016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 6107603027) (lf 958515)) (node (node (lf 15235063971) (lf 15704342600) (lf 15235063971) (lf 15235063971)) (lf 105015911211163) (lf 6241820701) (lf 141304224653501))) (node (node (node (lf 1368199) (lf 10200743941) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 2398355985748246003744) (lf 1071984270166999206)) (node (node (lf 99516071190675) (lf 17046757502) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 120410282221763) (lf 139104127639757)) (node (node (lf 981886983818403986) (lf 105565196386356) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136281) (lf 120960776315028) (lf 8121131093)) (node (node (lf 95119098552483) (lf 14630649946) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860061) (lf 6376087631) (lf 4686022498755334094910))) (node (node (node (lf 1286277) (lf 14630469637) (lf 1286277) (lf 1286277)) (lf 11879686315) (lf 7121298999747529801888) (lf 62129454227529)) (node (node (lf 30238650343447) (lf 14228267092) (lf 30238650343447) (lf 30238650343447)) (lf 2213861519564692815892) (lf 15906480331) (lf 69826438324327)) (node (node (lf 14832607389) (lf 12214632502) (lf 14832607389) (lf 14832607389)) (lf 106115288719513) (lf 66526426865737) (lf 545000433883349048)) (node (node (lf 127004935774371) (lf 136355146301546) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138605) (lf 6376104017) (lf 141304291885248))) (node (node (node (lf 1695879) (lf 1187975) (lf 1695879) (lf 1695879)) (lf 7449600047) (lf 46734143692867) (lf 59930565173291)) (node (node (lf 3246879172297385738248) (lf 17046839422) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 828761849185206420) (lf 13893198023) (lf 1144045712428351662)) (node (node (lf 4362346527) (lf 138550948364346) (lf 4362346527) (lf 4362346527)) (lf 9150449853405433495704) (lf 122610379350171) (lf 8389615707)) (node (lf 57728185999397) (lf 35738356211759) (lf 6913024035) (lf 3293453)))) (node (node (node (node (lf 172037) (lf 3342663) (lf 172037) (lf 172037)) (lf 8560118009301034123428) (lf 140200551866551) (lf 4353927054535982366758)) (node (node (lf 12013723795) (lf 1106020) (lf 12013723795) (lf 12013723795)) (lf 97318524526761) (lf 15503777987) (lf 68726792478821)) (node (node (lf 102815008792731) (lf 11274879016) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 6107586579) (lf 974899)) (node (node (lf 12013887651) (lf 17046683720) (lf 12013887651) (lf 12013887651)) (lf 855787295844155546) (lf 139103053766869) (lf 140754468831420))) (node (node (node (lf 79790579942186610048679940) (lf 12080021509) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167022243) (lf 292768064398032928) (lf 1908841)) (node (node (lf 117110136283283) (lf 11275477032) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 129206509461699) (lf 130307833036972)) (node (node (lf 4093911069) (lf 12080414772) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 14967054487) (lf 8389566517)) (node (node (lf 774711505958748292) (lf 15435874404) (lf 774711505958748292) (lf 774711505958748292)) (lf 68723570810925) (lf 8523603999) (lf 140203773386943))) (node (node (node (lf 1679517) (lf 15435874309) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 9445602264933327044768) (lf 57731139051561)) (node (node (lf 10268893331) (lf 1187940) (lf 10268893331) (lf 10268893331)) (lf 4279914870218672078868) (lf 15906611405) (lf 69826438291503)) (node (node (lf 10805829783) (lf 136351656640566) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 5973286937) (lf 544999333566283832)) (node (node (lf 100617059360931) (lf 16912449648) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472861) (lf 51683221241936) (lf 3187075))) (node (node (node (lf 927837191354318982) (lf 11275395112) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 55530505183301) (lf 130307900334251)) (node (node (lf 101715094462613) (lf 102264782405656) (lf 101715094462613) (lf 101715094462613)) (lf 2287648496959042666518) (lf 16040714439) (lf 62129856913457)) (node (node (lf 87045020344130017658339344) (lf 119859653066816) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4501284810151336230938) (lf 122060556427418) (lf 8523833403)) (node (lf 3837174995301750325256) (lf 69823216705591) (lf 15504007331) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p2474100 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d725f5c74b118e1d244718323068e2fa645f8be7811a02240ee821c97cb0fb41ff845d0796232a5f0c6d70c352f6e0d28be1117e06c432e8bdb11861d1c3a588f7118e2bfc07288bb17c70d2c3ae4be1811a02245f087490e96238c46381dd06aa08725f0c735011a02243aa863f17bf089c5eec3230eb12f6e39a865d0ea92f4e3ba8bd297b311fc3044bd787de0c0a5eac58708e614ea5e9c69f0f152f460e5861c979f146428d8a34979b0b0c162801897971a5c4754bc98f961e725e3c56511a6120446b4bc58e6a17bc34b86550c111f8641687e0948329040354bc38b6a178a5e0c50f0e052efe158830297470234045833d06562e8c4674bbd815a0b6a5ddc17d0bcd2ee61d3843a976f1d243ad4a27867a0acc1d38a26976b162429147ef8fde013a5d9c3a50f192ec61d9878c975f103c22e4bad844a07744634bab815e149a5d4c65b172d2e9e1a48758974b0fb41cd47df86861d623eec7df0fb92e8e5cf88c6974319544754b9f882a117a5cec3bd0f192e6e05782da97331a643c44a5194a2234a5cbc4810c112e561fa87b297271c7c3878b91815e06c419f82dc971f17bc5c6c69f0c112e2e23384d309152e260c8831105ed2e1e04f80ee970b07741124aab87be2aaa5c1c35506312e064e2865713352dfe53084c496fb1f043e2841914d52dee26d848a96db2db45bc891f0cb2264a5bcc6650cae24925bbc99f0cbe27225b6cb6d13852dd61ef87a096e71e743cf83dd14912dc619f803d01f52dbe2b289ae96db266432f892a96d716142be854d013a16940984a498b4a29225b4c4150f892d9e1ed82f496cb199c5b1c3470eb92d862b3854896bf071c0fe4b5d87de10ea5adc77d0f612d663be8b2c96af0a941134b5583aa0c725a9c7490c9e1d525a8c77f0f612d3e39c8800969b153c3ae4b4b838e18f25a4c1e306392d1e3a58756968b199c3ae4b438a9a2d063188730967f153c3ac4b3d8cba1d5a59dc3fb0f5d2ce63318756966f0dac3b54b358bf618d2599c1c706392cc62b4876e965b1d3c5964b2f86d61db2596c3fb0f612cae1fa87b096530f843cf4b2786862b52274c7470ea9139e27384e8964b0a8c22b4b2385820f141794b218cc21d72400c74b0eb11f9e03587e710012c7e28785e6950b1cfc5424b1d8e5e1a3258dc3ed0f612c663958528962f119425146dd8e9a1b7258ac3530edd2c4e0be80fa96231d343d84b0f87a21e8a586c12f07452c2e1ed87a096131d1c3d846dd8dba1eb2583c74d160b1b343d64b03850e10ba580c5bd0f692bfe20a8aae95fb1b3457dc5ed0c31184e2f6861c8c1b18343898612959310245644af983ba18da57bc2c7083e0e7257ac29b04012bce2e78af18dd61f02577c28700fd2bb6247861895d71d1453d4ae986a61db2274c4e90f592b9e1b2876c95cb16d43d64ae386ca2ada570c5950a492b7e36687ae95bb0e9421d4adb85720c0256cc01f003a03ea56bc74b15a113be3d884ef0f5d14ae2e3857e8a4b149438a852a900f20b44034ad58e721d62569c2c707960e72568c7330eb12b3e36987ac959b0f6c1a6845a95970f441ce4ac9858e0c6a563c2bf06a60c6a562c3ad0f192b0e2e28ac18982161255fc4850a692af6334836f0ed52aee24f854c957315943b74ab78aca1db255ac3650ed52ace2dc87b0956316d42a34aaf857e0d3418d4aad8b921532555c3dd00c52aa615f834f06392a9e3e8876c954b143c2584aa38042007c16e4aa186d21dba54fc5c70a992a762c6878c95370b2c54cc2c90031204e4148812952f1f4454ac3590ed50b863a282dc85af0b5c38b82e095271f343ce4a918fa22a3e1ac876c903b20a440e4a8d87b61182545c2bf06a60c72544c7cd150f0f6c3cf4a8585660ecc16c4a8385620c9c16e4a818e8212043074a7f8bda182a53ec1570b62135426f869094f71e0453cc5170e59298626a8a6094ef15942a34a6b89fe29aa53ac6ed09fe01fa539c23f0d2529c639b875494df1d1c3d74a6d8d3e287a535c28b00fd29a62ff8018943f1cfc50f4a6789ae09740314a6589ae160a531c1cb0c35298626b879c94bf0e3c2bf4a5d845e0e7a52dc5ff0e61286e50d800494b3108c2e887c894af029416e4a55873a05bc2bf4a53825e15fa528c4810cae1822527c1cb0601293633f8730949717ec3984a498b46018a523c3d5145d291616682cf0031290e346869304d2135c0314a418ff628fe02787e38fc61fc251ec6c50c351f763ee800494771804261869094731a4c51bc6010c06006251ac005009e1f7441587ee94671f2c3e04a318662282a517c6b90d6e018a516c4c11457172c2be4a2985820f141ce4a278e720b62512c6490ea9283e3978a0e94471d3c1ff87ae94431a9c50fc3bd0f15287625e8470943701ac3f0882d0ff528663fd806a942b046c50a4a1786621d5a50ac0a501451d7e23484670d151d763af870f0eb9284e0728548942319243a48756941f077431c4a0d8c620c82505c7350caa1d5a504c0bf0a71281e0dc82f6940b031429c4a038c9e2662500c33d129d27fe4a789fd868e24624fdc649135127e619182f313ef27d44a7833d126527d61958331126d27ce4f889c5139e19044ee49f193e226fc32489c293e3190c32a89cc93df1d544f6c7350e6e268a4f5c131000e018a4f4c0250132051c098806d00c5) (ReplayFast.packedGroup 6 0x230c45d8ca58ace328e0628118994310244654c9f871a1cc264ec3bd19371cfc3c64c998ed21dbc1ac87d6992f022c04480e5192b0d7c08b4c6798ce01c4036859f0ba52a6654c8730990b19a445f4c2b91d6014402a85c70b62319c2da8587190a30ac4778c939916234a5cfc08d01161f345cf4c8f8d8a17d430c4c8b8a1e15742ef4c2b80e221dc02888350f9615943b68769185622fc1b9836906ba19a46448549162e128c29c801501913226036887700aa20d40778015012e121c29c4c2b8f9615943b4863f0eda23ac2da8051106a30ac4718c8911a6143c64588cf06e222ec2af803d191d322e469850f0c7e322a648c2b105b130ee2478c2098571f2c2b2876d064623ac46f8c2b119e0d6457388c7118606c41588c3a991f12c42578473091e14e42a48097019130ee046808b00aa014c41a82d905ba0e94052879f08ba14e435f87bf090e119c5258017187530ae469850f11be1f2c3b4863f05361f2c386870b0d2a1a5c3618c2a990b23ac02880550b8e16c46338587190a23bc3e5856511be1d0c4618b2f15ce22ec467817d11a6143c646c55f0bd1322e14d87cb0e1a1c2c34a86c30d8a30ae61588e69913234c5978ae71176233c643c17d0abe178a642c73511bd320e24f8470990302fc17c4c7f8116022419183310692231c45d80e50ace045a63ec0e516c131ee2ae88d2974f15845d34c7998721cc263bc743036229fa63ac46d0945319e63388ea98e706c43074c718d0a0e8a637c569165d31b62a98a7098cf235c2da858718cd30763bd8c1c98d71dec3d64c698d2a1822633cc5f11a5319639b85531449318e2aa8c3698c302bc16e4c5f8aa2143c2ef4c5d815e316e2ac8c598902149262bc2b10e5931563a08c5383620b62628c29b0871313e59688c6989b12043064c4b83621832624c0e506ae045a620c08b01120c8c1a18c40988f1b3436388e311ce31162fd868a98870234045832306622a344674c419176039408b4c3f8e6e156c5d34c3d80aa01442d94c3b8e5e01bc02987c30d260e4c1204c39802600543024c3782fa178a534c877106a17f45344c35811602241918349022e22ea619c1b105b930c601e81b115e930be14d81fe985701bc02987c30f821e7c3ce8c2b071209040cf8c2d83421cc2615c07100aa1a3c346857508de1312614c29b0e09309e2408522984b0e9416c4c238d3e182a610c6c30c31307e046808906ba2e1260ec6c70f59306e2cf857c983317bc60bc6970c15303e1ac88c697db0d7418e41f383e622ec2b488ef11ce07bc0f988bb0ace235c2f788d30cb62a025e5c5950f1107ce5e581f317da303a60ac3690ed5304e32b88ea98231cec3c44c0f91ce17bc0f788f30e76182a5d6c08d01120c8c19b8bac980f19543ae4bc383c618f2308c1e30c7107ce47385ef03de07cc5e58bc30f4214bc46b8741180e23bc5e38610981b1d0428b8526981705f458f4c098a2e2f6e2c48526978707cc02a805300a22f0c35f8bdb0f452f0e0f980f10a9e01c402a805300a220d460388ef0fa21afc46787a302fa161c29780cb002a02642638bc30b09301e39a8bcb03de239c2f78ba10c152ff6263857c97ef131c2c24beb87ea2aca5edc52f0b5907ce473854f03e623bc5f5869f11e62fdc17882ed17a62f6a5fbc1f311de0e9405281ef17ed2fae0f988ef074a02940f78beb17ef230c1a182d697d71cd447385ef05e20bb45e9860a97b71cd41ed88cf06922fac3ad4bd3811a022431f865d044e22fa5d4c73517512f2e5e588e683e7239c5e581f2886f181439841f3874a07cc0528bd30e861d0446188d705e20bb41ed852f119e05f4469854f17b610dc45f4bdb811a022402a8053044e1d8435f879c97a707bc47385ef17da182a575c6d70c3107ce47388f30e762f4a0f7c8e70bde06945ed88ef17ee07cc4678aeb17fa22fc0d888c303de0b0460382f683df17bc0d28bfd117e06c446188cf119607bc603c0a50a9e15a446988bb02fa10de01e834501f507be0d2808b01120bdc17d82af057e0e94463832d07de0c0c18080d303de043c21b817d117530160be80f495d7239c5ed88ef17ee07cc4678aeb11860dac45d8369117e153c5e388d30cbe300e01e84b10a1e23aa575c7670eca0c8c0d285ef011a02240d888bf06ba088446381c705620c041f683fb11ee159446b87c50b8e2bac46d41f397b623bc0f9836f06ca22fc0d888c283e72fdc5ed88ef034a239c2f78bfd117e07cc5ffc65911d507ce4738bdb11de07cc3b587cf11ee23ac34b86c7154b1c0c28788d283e7239c0d285ef17b623bc5fb8bfd117e06c44618b2311961e0c046808b0ec2118422f83db07da23cc34f88eb11a607cc36388f7082a231c15c8aa5060207bc5f84aa58a9e07d419988bb0ad6235c2408aa483e70fb45ff81f3118e10543d788f683e70ae418081f30e09300615c830297ff07bc3824bfd811a022410e8227038e18fc33488eb147a238a5fbcbed17b623bc47385ef11d61a5c5fb4bfb917e2fcc4694bf986a60afc1794bf78e1e2f1c3044bf58d8a2f025f9c29b17e3143c3864bef811a02241ae822697db23ac5f4c65711a52f7e39a874917d12f6e2a78bdb119e1cd40d28beb17be238c5f4c6430ea92f7e39a8bdf0eb60c8c198834717d2231a5efc735011a022431f865d17be22fa5f5cbeb1742)) (q (ReplayFast.packedGroup 6 0x23cc3b987af11d61b3469488e3093e2f3269ac773193934c65a188ef1856014402a85b30aca29dc2a280eb1a6134ce51b846d17ed34c62b28c9700a220d443b80711a62127c5348a9b0e6134c62518b1708da14e467080c89a4f01bc029883510ee349a68bc0bf05e934565ef88e296872d0c4754d09802a02745fb4d039176310607288c696872a642c38b430b3e23cc3998d0315322d0c62088d30cc2167c47987330a9e345c68488e3153231045a188d30cc2167c47987330a9e1d4c61586e11a221f243ed84151a29342654c8b431882234c330859f11e61ccc6844d2f9a5234b63bd87ae9a571cbc41a88771a521ebc3bf877b1196239c51b812f0b0a1a241d14d298d9a1b1c47185fb11cd34963978a9900de014c41a887707da349447b83ff07f6232c46783cb073a0e6c0978d27834228dc1214d2587da30ac3e28cc10f9a232c1f788ce998330ac6604b439686231c3a588d719ea234a691c06d00a2347605081309687235c5a188e318cb1d246324b439532235c615807100aa3474072854d093e2a6c5a187310b0a17ec2634a9b906a21dc54d4b4381ca347c3988b4314d20c7409788df06460d5c1a8835b1196233c46188bf056634861d38c549a3f01b402882c7059604c268ecc410ea615b268dc54d01d60b1c1648b6b0986006268cc06f00e21cc418a83130c7a1f1437a4d1789d223da68ac8c70e961d52689c015093e03bc2a64d118dc21f02684c54f195f1d243aa4ca78bda31fe3538b96988330ac6578c7f11e6329c2a380e51176310447187490e6615843aa4c41994e30ac2a380e5117603ac2a28caf106a21dc24f88d30032158c3ae832318820d2c46188bf03722f9a5e6c83510ee2f343984ca7918e1d2c63f88f30e6632bc3ab805100aa329c2d94ce386da115a63fccaf153230ac2cf8c7f11ad3366036887701de2e1c649c09d073931fe2a98c6d0eba1d1c3a5854711ee231c66c80e519c52a6602880550b5a34242c38c2b11b6237c54c88ef11d6324c47b865518fe343e4698d0d8aba1d72649c5b91925335e2ae8754989f0b443984b1187a210a254ccd0919ae30ac54c8b1111ee1f043e2876d11d61b0c1f68d0d0d2a313a686c76911d6342e31f8aa4989f1e7c1d284431a1a233a588cd091532335c58888ea981f1d343d64be5811a022c1f68be5181e117a588c8db0b721df458888cf0eda0d64463874f0f622f96046808b17c92c4646d85b90efa2c441d28d0b189d3436191843b087205f414d88bb06e622fa685c76d06460d7c1ae88bb117e33ee0be8bfb85361102588c8db0b721df402980550f3e1a5435f8b1107da0fec1fa88c711960b1c526839a96232fec58888e297f71da431f866917f52a6668488df19ae30ac028883500aa1e643e587d111ee23ac4678a77153215142478afd11c6127c2438539012e03fc633835301912bf6320874d15f9311e3618c46953320d443b8a7719f615143b78d0b0e9a1d3c47188c7093e188c0758a989a17236c5adc5b916b5342602880550b61341e65f88c29a0b329c62088c69a072e644734d018d861eba67fc3ed063133f62b1875c99f70fb4036805107f60fd446388cb058e0e74099809d0a8d33e63a68cec99ef0b043984cf58cc2155c5384cf38efa33b2678c2c50e6133be3be87ac99db16e43d64ceb87ea1eba674c741184d2a36046808b06ca2a32673c2b305b533962f7860a98870c8c5d18c4311851ff63fe806a99c722ec1a488ce99af236c02880550b5a335c2d84cd98e96334c4634cd799b223dc2dc85870aca234c66b88ee99c30afc3984cdf8dae1eb266ec3ff0f6133662a78c2b0aca234c4778c7f19b1336e39a860a99b333543ae4c7f994e31fc4638cd3119d335e64588ea975b0d2c5d688be99ab19844754cd38f9a2da2660ccc10f89333e5df88c2998b01b443b80c5017e03ba661c05500a216c44798cc1081e233c615858710ee20d46628731148a0b041ca88c30b0a0ef439f84c31985331639788f31856161c43b883511d6331451b812f11be161439d86a70d120e841d28792998b161c6624cc7802a04bc5fb4cc591be239c34c877518213306615805500a2331c66087cb0f9e23cc47587c9119e16c46678cd30e5e33141ce4cd391ce1a642c38731058233444614ccf91e630ac2c38877106a333c1cd8a450582332c461869519a30ef439f8792999f21dc41a86850cfa1cc46658a449993067c3984b998eea2e62660ccc7185601bc036805300a21f24664839b073a3314099801319821cc2662c12f198a1cc2664ccc911dd33362a987589997130c51d83990b09332616088c3058e231c195874b199223aa663c05300a21e6466382c70582231c46183eb0f9e23ac477874b0656332650588de998f1e64615807100aa01442d887c90e62331400a812f0b0a0e8c34384c6998b01c40378877106a29a451b86f29987239c3ba878c99831a141214cbf811602241b5856b194532f63bb878c99771a9c3c94cb98eee1e221c6c38d0d2132de3e7808d011610541ac845e996b22ec062836302312ec63bc8bb099670cc456b4ac58ef22b12658c1b103f932be33088d2995b1a9c3c44c6780da21dc07f809701dd30ae6158c6711e6161c656873b11bd32b647b88f30ee61e2447586a711bd32ae37b868a99530b041ce4ca781160224191832b066e) (ReplayFast.packedGroup 6 0x1aa522c25d048527ee52289ab148627ea6e5c59b07821e326e4c78b0f120f041df8599009d371e13b82750601371620388218b7e1ec2056c0ad07820b6a3fbc04f10421fda4fdc9fb12a61d2c6e1ccd7131d36fe3ba86990f1536ee2c689a0948b26a446b8855131e29146df836f1b760f2c3cf87a108b2116c13184df02a2018a6e0c5690ed936fe522898f0fa226a46ddcdbb135936f62dc8c1c9b77143c4d186a70e05291652289a90d861f0c4d786cd157a2692522c6c3112e21543e789af13521b3436389a5134e19a42fd8635093e29143984db98ee61e2a6dbc5ed13451f863f08004903316d42a647e38b1a2e6214ec29d009e1f8c40c4b1d963a0e6a6dac0a505b536ce34a86a7135a36c61e5879e9b5f1a5c4d34dad8132051c0674dab8326070a6d4c19b03320e6a6d3c7771b4b16343c44da3874a1e2a6d0c2590735367e36187c89b3b1b0c3638b35134d17de3a881cd0bee186a6cdc23f07353666160839a9b2f0f1422d4c93859e324a6cac5b50a89364e239860e9b230cac5054d8d8b8e1f220aec15d028a061a4fdc355058e0c640ee89a5131e27ec32589a893f7225c46b835515920b1c18c81c703ba26944fd89ab03b236344d789a31b1626a26c6c7cf1b1927ee1aa8ac913f603942b089049b1f12fc2384d8d8f861f14280816d00fd27ee1aa8a43058e0c640ee89a513f632ba521c73513451af61d1839b0292290a35dc6bb00c21af26c5c5ed0e9a1b3430d4d8983ba0c626c3c6591851361615c83ff06fd360e51187af1b030fd44a74d7f83c60c826bec05f00ba1afa6bdc59f0f4235e62bf857d04d205245308062885b05ac0b78a76885710b403c842a8c2317fc3084d7785360fd421c4d758b52169c0314c3f8e8e30fa6b9c44d088a0c626b8c05f00c20f926b7c16f085d35b628786c50c961a643814d6b85ee0bcc0a980ca9ad3104c070831a9acf1d442fa872c9acb25c41d689849ac717b45cb4b1187b62c426b0c5f50c35357e15c83ef0601357624085891ab71d042914d598ea2293a577c03715dd355e01280290a7135562a88d538a2e309a6a8c0af01f5353e15982b1129935363a287431345352e2b285369a93109c6a3c5d10f893516457807e9a8705ac2a64d41802a005c6274d3f8bda17bc4e54d3d8292160a69cc1b10c151fe641587f89a67119c2634d31804a00a429d4d2f8f921f0420787da9a571cd43aa4d27974223ba621c2b305b12e7e3e6832318862e7c4634d25883e0c82660c6411981347e3ba8d329a371dcc3c44d1985361c32684c6410c11336639e8cac99130e643984c7591ae2f363a08b9696870b1c3984a99875a1e3a541c73d0f1129a63328bf2946f2a64615806d106a21dc5a188ef179a2a0c2b48c750a9a28dc3988b87062a346c53488e30c721d8468c4a6995322f342cf88d7168623bc5418569146e1cc443b8c2b18ea15340368b87057e230c3a288351a36239c2fa88df03de234c5e386450c1d28de6158b4311de2a6463a8a83179a167c6448c2b15322f345a188ef18ea153453488e30e5e17ac0698a8311a615a445d859f11ae20d443b8a3701d6025c46f88c70c8a34943a88a81034a336446182b106520c0a66ccb4311de2a0c2b488bb179a0be417b83a507b60c8c4678cc382fa10ea644c54d14d2238c2f588d311ae237c3a08bc70c8a07bc3074a6980e2015453485fb1a1131d65a188ef091e2a0c469854f11d6143c46f8bc70cae12a261ec77f14452a0e5a188ef179a2a64615806f00da20d443b807100aa151c2a28a830f961f143e0876d187a0c3c2148c750e620e546988a4498eb2f345a188ef15061f2c615807110ee1f042a287690c4e31d2541ca9918562d0c4778545091e151c41a887711ee2a0c0758cc30e6217ac51b88e714d2322447187690e9a1b5c31f8618991320d443b8c2b168623bc54c8547150603ac5e6854519861cc451b88e711ee1e644758c8907da0c3c3b7862311c61d346974cc39a3e34c454d4c8980da014441a887700e201543978d2719860e6c0984a8391ee30ac54c8b4311de2f342a285470b3e235c045808900de01b40298051106a21dc02a88c70e9e2a0c467843107f632243cc88eb19b234e469587309a73027c5c38119019e0b0416189e9003234c6235858499b323dc463874f01a60c8c18188c705620ae446188cb06d63362644c8c718562a645a188ef179a167c46b85471506233c1fd8c890ed9333e2878551198312042544c898646231c3a780d300da21dc64480ef06d6333a644c74f01a601c402a809f013a34e460088ca9507231c3e88a8d0eda230c1b8836f0e8a22ec45f80af11be06c45414c3d861e0dc422180ef170e1e7c68486790e612f365e68b4311de014402a85650b652f3669888f30b0e30f45e688c30e7e32246608bb1119534ee3e7876c9983161c54c8c2b0a8e1514046808b106a21dc522846b08ca161429c838f072a319c660845711ee34d44674c899a6230ac2a38c3d0a8a21dc0388c8901be1cc45348c749a671a7c3c44cc39a661cc2644cc890a8d2f3654c8c3d168623bc61585471a6201bc036887700e2015465f80ef170e02745e688f70e6234242c286830f921f043e78cc308512f362a3809d118e01c402a8bcd07da0ffc69c88ca979b15145e688c69a73331c1d187311a6f1a242c24bcd8e9e))) (q (q (ReplayFast.packedGroup 6 0x1ec466e8d809c87390c725c9db0d3e2722724ccdd12ba391e60e895a9c8b05a40984e4393b638f44e44b8d9a7e2e32720c965165a253271fc87b104e38f62f786089c37386c4ea869f138533763a78cdc9c77157c71cc50f007a12ba5e8c9c91262274c4b185ed0ea22f4271bc5010ba601e40b686f70c4e152271ac027004a0bda719c6031c630b0c3984e2f8ef21dcc4bc4e2d8c021cc2715ce2b0aba15844814e2b9222157c4cd4e298bfa18d2713c6590cc62712712c2c30e62065c1794e2385ea0bec16181be808f02240234e218a7214dc26d85b102a2387e02381189c3b387448c832f11f138761a2832d11f9386e34c86a71381386643688ef00c5385e06185369c2b001c00482d09c2715844844e118b1a26c2706c6010c060062457ce0b115e38343c44df18a72055429a4c2b985616746f84e0f81d60c6a706c78b0766163449e4e0b8eee1de44b54e098b1a2052703c467090a37e26f7c013058a37ba702c77917621e24353893e9c070b4401a8037063d38062c18df91bff017c0984dfd804e009417d4dfb807200dc31e4df98d1629ec3604df786460dac1a9890f12ba05f45ae4df591f60d7c4994df383622a126f8c5750b4229ec0314def817e37b617b82f504ca06fa6d5c4c3097615d465cc4870a6922be4578cb912d5358e159833918a5329e1f7832d0871325e4a882c9059621da569c4c308e129ee345825d0d25293e3a888b2916f05f41a2844091670ae41f7832d149d22be2c6896a91571d0453d48a78e82358a451c73d194d227e3998d8a803321a400c489390aa224a447c84d111d221e4228886911721c4445488390da220a43fc87510fd21ee432887a90ef214443b482d908220b2415c839105520a64308828904f21744134823907a208a40bc849102d205642c881491371024569407f906a01fa408c835102100ce0118032912f009c6d5483184f2325a023c023008d01160118044803b020400e403f810200fa021c08100850076015801c807f00ac01f40438056010a03fc83100fd0046008807e801f003c03f400d801a01fa00cc8ab0031224e44b8018911f223c00c4887910e0062445c8b30031220e457801890ff22dc00c487b914e006243bc893003120b64418018905721ec00c482991460062413c89f0031208e43f8018902f222c00c481591360062408c877003101d603a801880e701cc00c40398072006201bc037003100ce019801880ef01dc00c4035806a0062035c82700d51f9641387e4800b20a40024805905220423ffc82910091fb641487ec8feb20b440b47f3905620522fcc8230bf101ae3ff806a809f1fcc02747e58fea013a002c7e50009280e3248a0294e7180c5394a7b8bde29ea608c6a71821358e3228d6298f3028463c4ca78c96329a689c0111a252df601c8b7c94431cec5104a6d8eea29b2056c73f015937163a78dc49bd71cfc6e54b8985922e225cac77f1729362e3a387569aff19046c54d69859235fa63bc3571ad12ec639f8bb095970b045654ba38c8e31da53ac323174512661958b4e82ff00e453a40d9805a0362059c08302fd007e00f80b2836b00840da41d3805e074a0e8c02f03a1125e0188496808300c424c401d803a010201fc01d007d010e00e80429b5709646d54de98fa236c26f2c3651645325e0468de4951b1f445464c1f8ad2325a58bc039162d2e1e3348c1e96f700a45bd4513806a2e1a047c08f0a25128e01c84a2891300a424440478066011a28ac08f0a29144604785108193009406440cd804a0332065c0250195033e01280ce854f023415342ab811a0aaa156c08d0559062e045818a808b00cc02241878116061a535c03914d503be01a80ee83cf00dc0f340d1804a0342154c08d0551071601381c48313022c0c441eb806e07aa0f4c03703d1122e014848a890f00a4243448d805212320e1c027038506fe01381be8383009c0e0415d811605726d6c0251b5934ce2698d32971700a45c54de7837206f41214de584ae0aa26f1c2c71b1137860be833b087537760ab85b31bb701841f54db38caa1d5266bc3ed0f5d28e6250863c8fe3335c4d48db30fe210244a9840f135e1d3c44b88d70816103403f8ddb135a28e41f688d710aa1ebc696877d134e26842fd86e31bb9377e0de806294731d3c46b88550d861b1c4d385fb1bba26843be8a389bbb13043458693145e0e5c2d285829bb726ac3f8840f135e0fb43b98a6f0fe2103c4d787730812254c3a7889711ae102c206807f0d861b1c6ed4cd79b66335c55e4ddb934e28e61f6889710aa1ec42dc8a389baf15843ae4db3934a26a44c78cd713461fc46d98641081e26bc6e1c6cd1781335e4d18cd7135626a432a87f1148610244a9840f135e1d3c6e14d9d898217ec371868a99af1fc420789af0fa226b420489530e9e1dcc66b8669112e235c205840d00fe0fb43d789a90942367266bccd7134528e64d084c115860e5c0978a3899af26946eb89ab0fe2290c2048953081e26bc4c786430e9e335a6ecc77314dd375e4d287f10812254c20789af0e9e0fb43e889a9135a1b346eac7730f5d3726232863893f71a042c147fb8ac22c9a3f8c9fb1352263c32b89a28d4b051422d46a38ee6372c36c806b0ff620b43f88dc90d4a1a8c0274dd38ac21d626e8c1690739373e34a87049b9b08dc1cd47f98ff2) (ReplayFast.packedGroup 6 0x3cce27c8d329d53167c3d0879d04d234c46bd8ea902a6018c53085831e5b02647224ea984d2167c698853b09ba121c03184671a792e461d285651a961db4052832305b5216675188591722252c49d89171d52251c75bcc6d0cce24e2754c93d0b7224ec75b893b127a3aa449f4eb78a9e15543b688fb1bea0dc459689369d53162428b8ea89d1f1b1c61e4b9190b22e4449889af137a3a3c79789e49d1f26bc2c48517126227245d589150ad21db41b88eb6972321647518e8f1e5a2e42798c5970b2628fa796ce8f068233347964f2f86823332796ce8f1e570d043ab8667131d395e165873097233a8c5c889ad1376278c2dc87b119ba0fd477889611316244c1ac8dc09723395c2dc89a113722e444d84f298d9a30f2793c0d301e93c8e1598f22972316e42da82b31722241c2b4876d0a8e0c8c1af837101a6255472683029e470cfc6304f21891e2bf272bc2b31d461ec466e83f51cae26844dc895512fe0d643b68569120e2e444d84e95815e30ca72bcea30f620fd4200840307da0dec72b89ab10da22b44768e6513123bc448880e506ae0c6c18f82c9059600dc749854f02793a4e2a48547093e126c2e9807903d1395e75187b107ea10042018e931de2395c2a785691d293bc62c4851717553a4e3d883f519ba235c42a897d12a60d643b6854f0ad2241419f8ef1134e3a842c389a30f620fb40d88e929e03146428d87dc9dcb164c7824e9b8ad23a6a771c65f1501395e3b68ecd1dc60dc472b4ee399ba253a770cc5f121d3b762a8897a9d6b143c2af85de9d1f248475a892d124a154c7474eb5924624842c4851717d6247475a876d06e223e45d5c55517553ad62a785690a4e02bc47c4a578b6a034c53b48599d46295c42c88411186252449e85b91d6a250c7588ec7965624da761c55d1271147e28f80049d6b16e4763485994ae3a8c7618f2310b23ad44e388df10ba26c44e085b91d623b4e59589809d6b0d0459e48599d4621644e389b10b723b7242cc8591ac63ad431f865f1dca3c8242cc5b910b2236c4dd8ed313693ad67518d631dc23ad44f18ecf9d9e262a75acd631e023a8c6b185650eda3b94771850f0f621eb420184011d6a1b4c1ac8ecd119a223440ec55f007a1ff425784b1103a118c0204ee19ac6337477089e313162584792c565151d3c8e7618a571d4624bc45f883d124624a42dc8eb11dcf2cac48e4ec394ae3b9c49185b91d853c5674587569dcf295c7518ee71376271c2dc8f150c7e1974790cf1d13c53c566b1898b1e2a278c767c5650eda0d647674ee79e363b9c2dc89b113723c7431f8991136e1a5c78fc50f0d8e1c0a773cf1b1dce18fc78e89c50cbe266a78ec5650ed13b9e78d8ea31dba06c460c8d630cea3b9a470c8e111422902773cea313ba1594773876c9e373c5432e8f198cce264a75cc03d1cd705f407c4a579296279c49889c91cd6279452b8eb89e2f22dc653891506be258a52bc5650ed218fc3b6832303620acc2f7860f08e6295c29c4e6b926239ac78ac3410ead3c4e2b38f1181ca151a787c0b30bd13c361a0899f0cce1d5a785c5670a69289e0d28a269e131fbc783c58b1e093b8630a8ee09e0b14242ef4f038aba2662780ced113113bfe072831a9dfb16e45824efb853622da77cc1cb17c13bde4b18a4f13193bd64bd835912a13bce4ea850f132d3b863d887ad07ea3b8460e86d713993bc660e89a89ddf055c2d64eed8b12317a775c29b067210e2774c3ff06053b9e7248359130d3b964bd899710a2234c7584ee19dc21b34771c9d5130e23ac4348eb09dc3218447189831d62272a76fc2910e153b7642e88df0f620fd44c08edb9d623b664e08c1d13853b5e201840114813b56397831a9da73ac46b1897e9da321b44778eb113ad3b3e66e89609d9b1db41ac835f12013b2e2b58ec986be1db2763cc1d12893b163d883f5123a3ac44948ec3983a24aa760c56b1d353afe0b9845e9d7b21d447b89db1d62263275dc50f095d3ad61ff8e4d1d6a256a75cc87511ee276c7588eb79ac6263275ac845118e3ac2759c0870106179a758cea10b52169c757ca2f15561e7a756c8db0022003400788149d573a244d54ea98a46120449c4ea78902267a752c35f0ed53a8e3bf878513793a863ce87a107be28ba3ffc7ff0ff93a7e0e381fe9d3b0b240f44e9b86e21db274cca6108e2137426d879c9d2f164c24185229d2b21e445c8907027b145c2c485df0bc6139c035880d016604f42b94e938bc605cc22d8e91874a310a747c7470eaa19544954e8d9d1a0d1c19e89169d1b24741a089369d173a2c19a834112653a2e48b832b12313a261a087589d0f3a146c04d63874e358a742c77f0efa25aa720c77f1b0336047204e8384621a3a740c58d137139fe2e785d1002139f672d846d0a911af611f86bc9cf721ac45688ed13ba24442f185df02f205d473cc50d0a0e290273bc883111e32cc4434e75818e0f6417a4e738aba247a738c7550e8e1d2c4b14e6f82d204ca736c58d137939ae4e4865d126139a60b181869ccf078431e4e6592be25d466e89e49cc701f427c8e618d2629ec1204e5f8ef21dd44b84e5d89fa13e42384e5b807200d42a44e5991fe395e66e88fc9cab13cc0474e538eee1dd44da4be18bea1d345f04e518b1a26d2727ce411b0233743a689589c9b0fd41ff894e9b03)) (q (ReplayFast.packedGroup 6 0xffc1fa8933126e0d64757876d128a250c36387ad1082230c5b985b51eaa35e275bceb7122d3c8e24084ac900f1fbc23c87e081b3201c06c892f1eda3c8c4894f7787ea3d4a7bacf311756146628c851b0fc13c8e79181b1138d3dce23e8524800b1fe450c87fd000a1fbc79884789ee315545934f6f833209027b6c92f1eda0d044f183391d36262a7b6c92f1eda262c6b189c69edb333474d89e29ed725847b4c3030f623b260698ab081b3201c42c80d90efe1e0c4ed893111ee21d4757898d067221d447b8eaf131a0e9c1598dc798aa272206cc0d91262371c19c8ec913193d8e4c68f53874e37826e3cdc712623b244c683a718a227827a4c98d07de258a6e3c9311e5e371c4f24ec9926223dc43a8b7516e6272434a8a2f03622db467289da9b8f0acc6e3898d074e0fbc4b18ec517362452762c5691d91371e74d89c91d2a24526bdc2c9059621fa06ccd7b01b224b4137c9250aa61484495865513dd036606c83231af60c9c1a08339067e26246e3895f122227140d8826f0f613a462eb81e30a9a171479b426f938a16d4072854d0a8e123c2a7826f1335175e0f184a11e6d09be32f848104de175c2544dc787da371c3d688ef10da2dd45b989dd145e1b1c4eb4dc791de21b42da8d791ec62dca06ccd7b1b8e3a4466680d89c330204042820081b303641f6840307fe10047628f490f5a386436989dc9c333b1447688ad0ff238644af4f4992be23b445685bd0ff2386647688ef10da21ac1598b911e8e310c16e87ef074a02bc265891106ae116c22c81851c32098c5b940d981b23b4e2a8899a81b33b143d887af0b6a16f42df80d884df120432f85230e4e2a0206cc9c511da22b443582b317223d1c16e80ab015e244406c895f01ca1534247899b0902197c2548509147e2864137827503f13b160d88ccd1389371e6bd8dc71d8911e628c84790a45371e1d38c431af63a4476985bf0b7a0fd43d78dc70b6a3d226e3c3a71bc233343ffc2b305b602ac45688ed01b30c0c6e387ff01b13d261fa83a71bc23d242a7855312223c444af4f4983621d644e24ed38f620fd4762cccd13113a46666892c9af735ec748832706720cfc762833f064e3b4c7af8f4903623d4a7b1c79b1492098c22c4f5f918e307c45d4f538d2a2dd45b6860d0c1612042f78851145e265a773ce9b12193b4e3cf879d07ba28dc7a58a489d8b3d144a74e919af60dec7a98ed31d8a3b9c2da8f5f1d2228dc4758d290afe348c3984e9185660dec7488f631d36318441c4f6396ea318452485a30d863d8c36385a3149228bc7a1890c9ebf0acc7a74ee79dce2f943d84e919d221e82773cf5f0f620fb466e84351dcd3b167628f529ecb17ec3464ec586f63da46bd8ed31d8a3d7a7b0c84d145e3d62762cc43074a0e9c76287a09ebf3a443cf4ed383623b4c7b0879f0f3a0f7451b885d14913b4e0d8837b1da616d47b48f5f1ec93da60288053146e0f943d04f5f90ba35e42d28f5e9ecb06c41bd879f0f3a35c42d283e51eca26027b3c6cd13053d963d585b50f3e1e742d28a37074a1b0c159837b05b602bc6288f6380b23d0c4874f6190ba237c5ba8f5f945e3d764e186c713813d664c286c7130d3d4e7a987af187a0fb41fa8f5917ca0acc7a78ee78566310c16e83a5015e1e847ad845904c629244228ee710713d6e1b8835911f93d663d783f50566360c6308f449ea735ec15981b10f5e30f41f68f5312ae0d643b68f4f1eaa1e841d28b9b1e913d5e2b488389eab2dd43cd845b08b2098c15380790ad2061a7a9c7af1ea30fd44c04b758b4a2dd27a7c79f0f3a0e941ee8a3705b629247a6c0af1e973a6c41c4f499d3624227a3c3af035a310a7a2c9011dcf15a476642918e0a1c0c1488e789d8b1a542d2884d145e26144c389810bde06c432c860a9af722fc41e8ec50b6a35e452485a50b460dec77386c30f5635ec48e83a71e86378447c4f438ad2151c2a280e301be04c42c284f708d6131c72d8f41945e3ce630182350d193b9e45f883d1d8a16d46bc8a490b4633ac48e8aab0f3e098c3d78c3d07da3ce448c4ec58f5a3b9c6bdc83d117e24ac3638d7a9d7b0e9c0bb843a9af73abc4944b9185660ec405882da900f2164403877f0f0624c44f389af0b3e1e8475e83a506723b12403c859172235ec4034f3f82c6117279bc011001a00da403c92f13c60d0479b47f5900e1fd411683830126047279ec03d09613cde3ab8667133935ee6bd8931135e27942cf83410f420e94762cf3d139135ee6bd8ec513553b6e354850d0e053b1679589209af73b146bd83410672262476889c513ba06c47138c189af73b142cf87a10f3a0e946988edb0b6a35ec79e88de9db73b142cf87a1074a0dec3d883f51e6e3cf42cf8d3111be3b6a79ec1b118853cde2cf87a10f3a09a44c483e502a62cfc29b4f2d87be2aac53084dd0b063cb429d4ec58b3e34c445f8d790b6a3b12767c2db0eb202942a78536972321645c889ad125e279c76785b50aca29dc06989c70eda3cdc1598d6313160d6477489609d9f3b3c4e34f37864e0ce419f8961122615ac7664ecf925e26b46b18ece97232e4479b89209e770c8c19f876d0ad2241279cc35908b135e63d08d790f393cde4d1885511ae06c46b1897d1352196460c89a71d5f3a842d185a51d5d3cd6517879e97230acc2cf8b910f41) (ReplayFast.packedGroup 6 0x154c769409390163c3a00fc0d9003e024c1bd893f1f1a22ba75bc6d51dbd227e20184011431024e00f80d906f638bc4a58eb71276024c44f8ee919ba1ec449983f51e4a24da273c4e709da12ba7c6c6a712893ba62c385b50bb217542b28a771a961db406980a5064603fc07a88fa9d9f0ae4774489f9c0a2512049c01f128e03641bd8e2f1296245c049834b113d3b0e7618946812723ec4a38eb71276210404985871d9e33743d8893307da0fd449b835707053b3e2da85d51e263b367458758812723ec4a38eb71276230c420878d158a0e9449b8ecd19ba1ec449983ed06ae039404982c906353b3647d85b51e263a2c76187589d6f3adc4a38ecd1d9e1ec27c3c3ad19853d56461800d0022003c4164ecf8b7a16fc2ca87890f1a0edc1da88c1110220fc7678a3f14321ebc36a89449d9b0fd449b83ff12660d64200840307da16544608881107e1e343c483a5076a0edc22d81731d9a15547678a3f143216f42f14ecf8d5a2512766c3f5126e3a6c47d409381ca0d5c22d8459063e060c13d8e9103d1007e06c801f012639b45d84093803e03647668093067e0c9c00f80d91eaa3b3c79d89551d96241a767c0930682036400f8e809d27039418f831b05920b2c7498e029b7716546dd4e819d022ec2049c01f01b2024c766cf3b1245024e00f837b01b238bc0498f3b11b2226442b8ecc81273d547678f3b07fe226446c89551d96024c4834ecf9eaa3cec4dc8bb10b0e0acc1d98ece9eab3b1c4d08f3b8b1a2ec200fcf55003e24c44d78f3b064e0d0419f896313ca3b2c48a4f3b9eaa007c06c89af10123cae4f283b31762161c1598f2a90132ec42c383b3135e0acc767401f9eaa03641bd8e2f003e20244908f3b1f0e1ec27c5c011001a3e2600788229f0f0c8c7c28ab712593e167458343012a23e279dc7b105660ecc5d885870baa1d644968f2b9b6a352a404c37b1c5e3cac4048323064e0d0419f8f3b0f613516477886d1e260e0c2e485c5082235127c0c00f11053cee55b8ad992be025448848099e5615bc6f584990f620006159800115461f9446285651ed11f966f582b306fa00b4181888480032ec42ec85d50b6a2b6400080811e2629dc45c811d81a603e2000cbb10b7e0ecc7a385991bd60acc1be87e50002202408e837e89333e047c287b117623cec2ea886b0932210a7c0cf850f622ec42da85d50bb23cec56ccad91e2620da79dcbb10baa0df43ac88ac9e5708b479d8f05912a23544298ecd9bd61ec41bec5bd0b7e2ec42cc8f47147e0df450c422d9e5626aa00fcf5506f6036471783ff07ea007c4908919123a08b4792892c9ce71664782422d89560c8c1a183ff0802100c1f68921123223e404a83b30f1608b43d643838ace0e0a116c695123223e443e883d107622fc45e86c30d4608b4494489f8ac22b42255ce7315a1007e7aa837b01b238bc00f84ab113e0ffc19f8ecd1c9a3b0447e4ecd87ea1594766489f803e0cfc1fa897d1d3624123f9c6a714fd12ae06c837b1c5e3d5400f833f06820c8c3f984aa90071b5c4e747f38a9e26ac1ff895f122221b41f68bb10b0e0e0a255c0d906f638bc7aa801f06f638bc200840305660ecc5d88deb0b0e166419f83411f0e12aa0d6c1ad05bd19de28285e689570d044d588ed115a21ac44f80a50a6a266c16f847303ee06b40fa8a3f0962141450c438381ca0c6c5b0831f05920b2c29a8465006d08b678980e50b92171418d831f0e5e0b2434682811e6d02562da8f12803f0fd41ff8003012a153c00f88cd151e231200fc003012a153c15983b305b6029400f855f131e14dc056c587176102561fa83ff012a233446a8f25118902561fa83ff07da15bc00f8093005a00ac017888d110a03e41ac817308be1dac147863f03fd024e1d982b3015a3d1c6218aa30802100c5d8859901260e0c55180ad0b321fbc3fc85bd0fe6069c255822c803f15bc1d98c43034e0acc16d8f47154610042018bb11bd61e2c2cc80930fde1f943f98803003e025439683830cee08b230fc9531eda24122fcc0e5022912461ab861e8007100420182b307662ec46f585870b323e145518c431e8e0b6c6f981a70fee1f9405288030922153c2ea889f0ac2007c00180950e5a00042fc489f8a6e26aa2fcc89f0ca217e4255c6a30f5912467c282b315463d1c1d982db014a28fc200840315a226ac4568a190a6e14ec239899b0a0a3e1c053803d1f0212442554f879356159c4884f8591da2b447c1c55d11a13e066218f47034e28d2049c2b31e8e0b6c3f28093101204721bec7af05660ecc138837c9ef302ac16f4f6d8ad23c4228cc1a70a31146e28d80ab0a4d3d5676380d89e87071c6bf4f2d8b6a039418d854d05920b2c411891f093e193c493461f90da0fb42da87ab01ca0c6c18f854d05920b2c70181c7091e266c24f89cf0ca6187a763c5951761201e3fc8807143121662a98ad081b30dec42c80d91296210446189490efe3d0c49d859f1af216d4763859f0f3a1e847968d789e8725243bf89171d6e251c7aa8f431ef23db449b4f438efe1ec43bf85b51ef224dc7a188fb02fa10fc14d89449eff251436689409efb250c36389449e87230c4208d79149216942d1837b1d8a3d0c4998f7b8d8630f27bcc8c310823abc4a289430d8e1eba7b6c345065a23ec76289329eab1dfc461884107da)))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc1fa897f119a22344c385b90f5a1b4c44f897b0abe16e4466884b067e14647a38f07147d1266001849913d22b625dec50f1e792b663bf82b30f6216d453b80d315b2244c7898961064e0c0a56cc77f0aca1ec42da854513be123c4ce855f007a143c33284ae93d312643bf87af00061dfc1bd86c30b3e34c43d885b50aca15f42bf85370a6a134c2338271018602e44f4813100a601ec0398f411a6512660018499003d20ee2da8f6c8fab011c08c41ad85660ebc0d6449987ea0ffc1f6877f06f620ec24c85b50f561f543e889611eda244a3eac77f12023c4c6c144998f5a1f54361856b1aae2b64479898b12c20dc424c89df0b3a168460e86cd00c627644e885fb0e6229ec16582c90986380a56cc56b1aae1eb43e88d81119e261c1af86cd03ea260a41dc3f507fe1dfc1bd80f10faa16d441d898b0b3e203241dc7d10126277c2b285450ede123c31f8e3b133920366a582710afd1f563d686c30faa167451b85a10b3e21c44b0806313be307436689d913a217ec3988a7b05960b24261888a8fab1eb424c8d81130e30743668985130617ec39882cb0592223c261858304e2352a24cc6c30fa2277c4b08c1d0d9a27644e885fb0e620b2c164888b0923130c700822d892215f2049c3590fa22582001c093045a126411680931d02024c5d8822d125a024c00f87870faa000c193833f12be244419185871a89000e00184999d8e26aa001c003125908b6049822d06821264255cec712411266116809306823e141a18e8b06462ec43bf87b107da23e441e8587070508b604984ab01262164116809300071dfc6f585210efe000c24c480b93ae17bc4e2480789fa174a34dc0d30605142e285869b0e050ec6164824d8c061cc2049c24d01260dec3bf8e650f5a277436689cf183a275c43686c307611f7e3328f3c876317ec39882cb05920ec46fd46fd82d2028a2eac2710b05024e3bf824d0f5a1ec41fa83ed19ba024c1bd8f1b1232247449586cd124e1fec47c8357107a02cc41e88bf03e912460b485828763127c33986348167159c749406b816601ac406438583ca18f2148c1df063109c60a3809901910936049877f05660dec2da85b9049a24b44f189b910da23bc2cf857d0afe0a443d782711ea626244ee86c713ae12ec2618aab0f4628bc24381470a7509c62dc89b90b6a2b6448883270ace09c2148c5b9137223b445685bd0b7e0ffc1fa87ab113e2b644c4833f13ba3d1c19f859f11da22b4477886d10d6146451f84cb13362aac33287a30d2a0a4216fc03100563aec448424d812609342ae899d0aba153c2dc85b505660dec16f89231f0a09c216fc5b506822644159837b04e3167c69885350a6e15fc2be80a5028e0264098846709a60b6c03d806d074a131c51787a2849b024c7448f850eb10366789895c81271dfc04980d90f62100c20083f5049a22f443e8923125a24842a987df0279093612688071de23dc44dc424d85be1dfc3d883f50802100c79789b9115a23b4769813c81b316e449189a11e5e26e2049c01f01260364126892d1242154c2cb892b164e1dfc3d688bd0f621004201887d0da601ac406855307ea02cc53886fd0bcd09361268807067e1dfc3d8840108061eb47b8886b115a23b44ee86d30921093612682de84df39e42f3424d8efe1eb43d88cdd1e5e257c48889dd0d9a09bc4e740d98b0e0acc2da85d5076224b4490857f0236036459388f881b321f441d88bd0b7a16fc3bf80d90f5e0e141bf824d04e23cc450c40d987fe036448c43b18baa0ec4755833f0baa1764057880b010203ea405c33f0b7a16fc3bf8f7110d622b440587af13ba1b54248c4911431202e7b888ad10d60cfc2de889f09233d1c79843b18baa3aac2ea83b109223a2447647ff891e12ba248c5bd0b7e124443588ad12be0ffc1938c3d0ffe0ebc7988a190daa2772248c5d51d110ec62ea85b50b0e3a243bf82b306f621b4477891101ca15f42bf854d023636b423584f7008e128c13783b113120e9c1bf43b181ca0d5c087844b03e909be477886d06f60fb41fa81f506ae2622049c77f06f6024c1378cdd1cca2464797895284df09bc49689210aa63b32137c3b1100e0cfc2de85bf0566155405781f71ee221ac456895f187a277436a826f14310ec611683b1010e020c47685530bd10ec62de85bf1e5e21ac456895f07fe0c9c61e87ff074e0ec41d789dd0daa1fe473c880b01663b4c2f44093812612445de8807067e1dfc3d884011ee23d1c2aa80f11cf512462488bbd925a3dc449044918922201e3fd89aa8a330acc1d88bbc89230cfc2de85bf0efe0acc2aa80af03ee12443d78f7110d622b44ee86d50a363d1c5c882dd034e201a248c0af067e16f41598f7110d622b444f826f9756146416e4093812624b4137892081b30fb41fa891d06ae3cb463640938126036416fc9ab068226a43318d8a81b303643bf87ad0f620fd41f6837b1d1221b4477891113120d5c4ee86cd139e07d6072831b063e35a416581e51c063a4424f8aac812708b42da877f003e07d424887af012607de04380830bd107d62a785531e222442049c5b505663a2448880e50a9a123c4cd8093076202c45c882df03ee07d4257850f13b9024e04984350fb1024e2de85bf1d1222b44cd89dd0daa143c3fc809289230dec1fa80d91d122624248891081b3) (ReplayFast.packedGroup 6 0x1c3223fc77f0a1a1b4c28786651182220441f8f3d127e381423f859b1dad14361da85098d5e1e2a156c0ad12961dfc00f837b12920c243e8893707ea13bc2da85b9127a1ebc4a289170fa224dc14d894b0d861b1c3668943128217ec74487310982130c27388fb1eda15a42158547013e038c4168f55033e066c146868d04c60ab2277c093126d139e1a2817d087d13360e58ada895714d4248c46708ef134c2434309815a251c4a28ec3015a245c331875483a709c429d40d987ea330a056c01f0002036449881d313ca0c240238ec7135e0ce44c6833f122a0c9c4b1832310ea325422580ad07050c261848ec7135d0c264988f2b03a70d0442c880881b3000400f89e701b21f444c681d3135e2784498829b12620ce41d382b305b6029409e89150ad224c447b88b708823c5c48a81731c3d074e3e8898d074e0acc498833905b602944f0829b116e110478b891502e615ac3ea41ad8a1a133438141a78a2e148a06cc00112623c344f240958ace14da020c59f0a6d000e23984ac8003010400084ab0002000c04a80d912550636269858281b31dfc43e88bd05661ec427787af0b6a16fc36a86c70d9a15942a28a770ffa24a4493849f01a6204c2fd8731013e208c0c682c903a60c2448c40958006000402083ff07ea246448e8359034e23e404a80d8834f0004001804101e206b42da85b9034e248a1bec50f123d06b61fa891d07fe24641ac80d997620ffc48c83ed0f0e1dfc1bd85870b1a248c495883d0f5a307436186cd1252249c2fd873105960b242488e0280030104001800101b23b1c0d68b510b6a1dfc30f83271e0906b63bf83b305661ec409e833f035a1dfc6f58853112a0df209ec33f173503661ff80d90b6a04f423b8bb0893325747b6890e88ef165430f413d835a04f47638894835b23542ca855503ed04f65d885bd0b32165442984e681b31dfc6f583b317621e2c2cc859510a6235444a89a90d5e2b3c76b400180821e1c00f87d7000601041d98787056604f42da85b90002236c4db856501b211dc4838f131c422554052832705b503662dc88d91132215c2de877f067e37ac24c837c800316e43bf8509035a036428c8327000114665d885b50fea14642de85bf0efe16642cd87af07661dfc36a8a190f161abc353885b147d03662da877f10ce23a448780d91e260c9c3f241ad8aca16d41ff8f5b0fea06b45d847f590f23c4c44241ad87fe0fb42cd85b50a3216f40d6889e8a3322e478988c481b303644874509976203c42da85871019139e71d889e834f02b4406413d808204f40d38f3b1131069e0d3877f0f5a1b4c3d88041027a12663bf837b176237ac45785990b1a1abc42b88d91dad11de1b88f3b120d069e020813d1e7626da09ec003008204f40d34475810e39e20d3c77f19ba3d6c3d883ed08ee069a0d6cd570b0e166429b8475014a06b451f44778aca355c1d98bb10f16161c35389090706255a23ac843070620da0d3c77f0f5a1b0c3d883ed19ba0dec475886912ba243c789838301ca07d418d89cd0e5e1b5c61589d4827b0cfc020813d1be6227209ec003008215bc3bf87ad034e1b4c60e833f1be61ec446e813c834f1dfc3d68cdd0f620acc19f83b310ce23a44ae83590aca1dbc4cc863f0abe00f454282db09ce069c053889f0fc238ec23a8509096104f619f8a85034e3d1c1d982b305b61004201877f1bd61fd444f404180061dfc159801f008224bc3e8891d07ea04f42da8f5311f215a47b68919064a3da209ec7d101262472020c0030efe0acc00f849908ee26b4020898b07ea0ce47a98913012620ec2b48f6a81270fd45a84041808226ec2dc843511e222c43bf87b1080610047788519027901064ef843510de23c445880930b7e16f40208913107625841938c3d0daa3d1c5c88a191cf23cc403585e90a3315444ce40418b7a16fc4ef88f111621dfc2aa85190f5e1b5436687e7103e26742878665007a010228cc5550b7a277c43788f11162227c4ce850f0cca3992049c9df11e621bc43888f111621dfc1bd87b119ba1eb41f6896101261b344e8899d1d0207d448944778fa211dc5f58dad12fa25fc2dc888d119a1dfc3d8840308023bc476e813c88ef11dc28c4c9581ca15a408b49e981ca15a464a45198a3227a42da8dad0efe0acc4808f6d0ad239344a783271ed127a63bf837b0f621eb46c083ed07ea1b3442688cf1202260c1af81f48a331dfc1598987121e0fd419c87b10b6a3db42b48f6912b911de4f4833f0efe0acc73d87b10f5e13bc2df86d51e8e14645518f5312fa2334446897b0aaa1fe43f78e790cca3802020cf3d095e11dc0204e9385960b244474e898d161e542be4e7b87ea25f442588cd111a25ec2aa850f0cca3a042de8e7a9d03199428785550efe1eb43698e7b913e399671d8e0188fa3cf24f4cf77130d12663bf849913d226ec2dc8e011656262a700c003093227a44dd8e0112260dc42dc88710efe0dec66e87b112c20fb40594e0193be16e443788f111621dfc3d887ad0da6227c4ce8e011c770cfc28c8f47147d38062af8f0693d3007c00187d117d627a46d6c3f51a8b0e9c77549e9803e000c3e889e90efe0dec4bf884d120216e43d88d8107da0d7c0594beb8efe26dc5f5898693d3007c4f4800295b305d452049e98fa227a43bf87b10b723ddc4bf49e98fa2)) (q (ReplayFast.packedGroup 6 0x104418f4fbd80160024003801905c6220c505885c9e77002c00480071e7600627b8c00b0012001c1718883067a0cc47b84fbb8016002400382e3110600a4012854f0aa614e44494fb9847a1a32698c00b0012001c2c385951a62224a079c17301a60094011854f01e6044441c4fb78cb621da7dac77f19d53ece0bc85e89c2b103c20a8e149f5f1ce459e4fad82de05a41cf4f4782d6043a570c4a30a990b8e57088411f5a37f41d282c110923c9442a800b0012001c171888f07b6222c39e87791e8d0b8e5708841057e21147d68dfd0582015c02c843507ce0b8c43a88490016002400380191f5e20f47d48fb18cd23ca4414480f9e02203c0da4faf95c2210415f88451f5a37f4160884907de0e941968c509f5b2b8442082bf108a0b04424800b0012001c1b5836906ca20ac411884d07de30ca7b4c5171ab53b263a78f6898670064612c29b09cd2b860058009000e2b844458c250fa230cc41c85691f561d8c76488509f57015c01280231f1d3e8607181889d933c9442a80070012002c570888b184a006461988390ad23e943e8884d0e8a0abc3b7885d06460dcc41181b11f4202ac05882d9077217ce0d88833105e006c30f8f97150117c62f885f30fb930ce42e82af1e4a21543a280070012002c570888b184a1f44426833b015e3b243b2876118663ea602c8023004e088c113827b05513b267928855000e00240058ae1111630942aa80af0fa221340be80190676214428780f51d92179a7d3cc3310b93e960058009000e006442e865710ed309642e8851184a195c4344c25984a1da40058007001215a4415876b1e4a215442e854f064602bc570888b10a212047d0883d06de2134169835d05a2211400c8fa50a4a1b0c2c387a1074a0e1c6f087c307f621d27d2c50f0a4a161c3ce8fa38d2a1c0a7d0c2af05c306c41704c25984a21727cfc1cb1eaf1d4430d4c2590a218fc003800900162b844458f2510aa1d142408f571e9602bc612833f107a19a441485ed1f3d3d5e4268c2506460cec7ab876c984b21447928855090218fc003800900162b844458745184a19a441485ed1f3a20ac0578f9f8ab2182434a879d0b0e14927cec5691f2b0dcc3b64c2590a23c9442a863f000e00240058ae11116208c0d884810e8a0abc625869518492b860058009000e21dc792885510ba1204570863f0016002400380190d4e3e543348c4b10453e560058009000e006479288551f2a21727cdc7c31f3317442e7841700fd17e601280230bf13e56451882895c33c9442a800b0012001c42e8f9506461dbc2a7856910a220ac24080af15c13e567ca88509f2f17c42f98a349f2b217479288550e8a0abc0058009000e3e5405788390ad21dbc1b88373109a208c1de8c529f2b21747928855090216542a88524986730cc4114ca78536329a7c9c0af0e8a0b6a7c8c1b10cb213aa7c7c119022a057c0c44f8580160024003863f0cd2217400c87e710453dc644382bf10813dae0be85e89eb7103c3e787c49e8f16543c64f418d4e006279dc6a710b93cbe3718dac9e3713e42c14c87804a008c0c180e1021d0b8e0058009000e38541718f1b190e20aa796c16708513cae004800707b60f2c1684f258aca355a643c7cb1c2a37f43b683db109a3c942da800b0012001c2e38565102a21544288589190d3c9670a8dfd07b61f2c3b5800b14661f14145842900f605ac2a6862709453c6e3e58dc09e2f043c787c16303113c366fe87a1146e2922672c1b319c93c1e1b58f05818a0bd2775c3e107c6018a774c3d307aa35d403184dd0f393b76754859f0f421e741e983d509ba018a766c1270b053b0e1de82d8984b30943cf4eab82960e82740c39d04b60e8a73dc539135d33fe65483a10506291241dc73b077a0ce40d884ea903f196471e47e78e8620ea275c60b0e520b62252c41f0735125e3a68d7f0f5e071c67f44638e760efc359878a82b717b4320874d0d9a056c30c427386a60c620adc7730d9a1d343d684eb094a00c43d7827302b619042f686a70e7620243f3881f0c1213ac2318496894b1b3432085ed0d4e1cec38184a50c1109ce1398d7e9cf32df42a24e658e8a0ecc16d4e6186c62c8a71dc5cf1c431bac3e44e1f8f9e3a6a700c16501dd37ae2fe85ff10f50ade0ee835d0445029e05382b705b528f62fa8a3c9b5b1cbc7304c95801e004401a4beb8a9213f458b4b5189fe2c5a595c55916e12b660438081096223422e0c5c10f5915ce28b8572959f36d429b4a858caa249246dc6cd101122be05780f6913f0cec5cd487184d20f9242cc465090d20ee0d88c18906f1eb460e86cd13952036015802f19622272404c087010a1c2a3fac77f080211fa3f2ce19036223723eacc1d13ad187e24186a9189514363bf8b2b130d0ede1a0833913110c261d38c50855b1a543d1401f855a02b44a5877f1182220441f8945003e16fc2de83b7061211fe36a87ae876f16f42df877f1182220441f840106131fe428682910fde166435687888523166c1db878c83eb0b24148401f815a252c3bf801f0f6102ce287855f1d6a39cc2f3859b15b1007e056894b0efe1eb4056894b07fe24cc1f68917055a0c2400f87870fae251449c8047118621041bd86cd128202cc23f88fa81670d642b480e503ea325418d81150166061416580ce88ff157c23f4519852e) (ReplayFast.packedGroup 6 0x1fc02b8e6f108a20d442682e317ae205c2108f4b074621943028285050218ec31f8f8518da220a5ebc2b1064a2f5a59fc23d07452b562b38d56956321145588cb3106a015c0c4884d064a002c004800715aa0fb459f87c911063eec39c8019142220a256ac01b107221141588835109a0c94012802300160024003830301a604442a7856915aa220a659c74b0ea221b44308fbb14652ac641a80570312006c41c8845109a0b4c02c800b0012001c44583eb15623ef42a785691966220a7dec835109a006c41c884505620c94012802300160024003811101a63ef4441874b06053ef641a884d108a0ac41928f2510aa165464e871906053eee3758fc0956320d4426884505c601640058009000e0fb41f7881707362ac43e44fa785021a327cdc28b08613d2e11e84210745316612183a083e30a3c0e38023004e18fc0f8822110792ee619283ef17712ac6142807f0dce090a4f5c6c71a5920ce334876e8037002c00480070036220c422874b0ff5006e42282b1106a2134192800b0012001c00d888b1e7620be1de873f173509be192843a8037006c4288b3f1e4a21542aa80af106a21340be8de1074a09bc3d085871cf221a2137c00b0012001c3b087651f522dc4411401b906a21344228007001600247928855167e37841dd83b9003215540be89eb01a6035c00d8ab10bc5006e419882f0016002400d80070b1220542a4854709fa16d42e4807f04da09ba59fc835109a211417180570016002400383ed07de0fec40b88750f961f0c3e285c70b9e1744737807f050a0e8a4f5cf2510aa15540578835109a05f4422832501e920d641a80070012002c4f5888b167e21b43e880271bca20b44228029004a316474d882b0a720ca4158800b0012001c42a8745015e1db41b78fa698b30f2c3e887a10b0e0024003800b004e3794416854f1e96159442a8851015e31627ccc0af05c1316662c885c93d70024003800b167e21b44f58f3a9ee7154443b49eb93d621727a6c8511cf3143c2f449eb8012001c0058027106a2cfc4368de5105a27ac43a873f0ee6002c004800700321a9c5e54b3f906a0b8c0128027167e21041e282f89c13079c31e4db18db21fe2284c3bf0a11101e3a7840701ae0c0a6a3c59f0a752cfe422832b0e7227ac43a800b0012001c00c8fa51b1520d642289eb1092351c41a8db11072002c00480071106222c0048007001639e4416832b0e7221d41ff82b90e9e0094011800106da0c0c0698b3f022936c60058009000e220c44588750e9e002c00480071cf21fec4164835800e00240058d47111639e441688351b623cec6e9c7451de136c600380090016351c44587d11e9520d642280070012002c6a3888b1cf220b43e8883506523d2a41ac0070012002c6a3888b0fa221144f58835102a3aa442a8e79105a21247a687d110ea3d2c3e88fbb0012001c0058e79105a1d141ff82b90e9e0b6c1d287a10b0e2eac15c874505b60ebc16e8b9110a20ae4419882f00360c040c78f011ee61fba6a3c849001600240038d47105a34c45d84d4793d621d4422874f05c600940058009000e009c6d882f711060c8c1b187331ba620aa4f5cd471f32001c004800b1f36222c4f588451f8e220c3a58e090e663ef27e3c7cf0f853e6e6a389eb0f9a3e6a6a3c9eb108a351c3e04fbb8aaa3d2a6a3c009000e002c6a3882d0f9a1f3c445888300321cfc3a58e091f75351e1718025004e0bdc17c8fc708861f1a4f5c9eb1a8e210420c85d10f8a3f1e1718025004e0bdc22682f89a8f21140058009000e27ac6a388830e960cac39c8fbd80323eee3ab8fa58caa21726a3c4190f9e351a7b8c6590fcd39960578e649b630b8c01280271b613cee792889293d727ac376800b0dd2002430282e30e613cae3a8833516713af61e5839a9cf30b8c012802707b60be2704c2e306460cac71a88409b630d9417b4a87881e1f124f5c07f0dce219400486eb0016001c41484fb09fe1404422805900ae016c42e86bf13d621b43e78a870f8a39e42078130950f1f3c0058009000e1f14207884905721e0c6b3873b0e86222c543884093d701fc373886500160024003801910ba1a5c375882900b6016435f8845048613ec28089eb1c123cec422800b0012001c7958ebd0eea1e0c4458db1102d3cae171800b0012001c7954f3b85c6002c00480070f9a222c3ba8ebd1e570ae4158881710820f141cd4e098e6a002c00480070e461f143e6888b0f12002c00480070b0e15f470449eb80fe1b9c02d80590dd6002c004885d10ca001c41484fb09fe1404422883500ae103c3dd884913d60ae43c18ebd1cf320d40058009000e161440a8517112639e42a6856701dd3af639a8d6685c73eec1714e1584fe0a9a6fec4f700fd0fce1f98ebc90431dfc201882085c7002c004800705c6220c6fe8887057e20b439c8fa50eba38543aa4dfd8016002400382e311061d2c6fe8fbc96fb1f345be4b018da62c026fec2fd1e76002c004800705c6220c1918f710656223c4208f2b1bf93cee0058009000e0b8c441888b1e76205c16082c7105a21143a5832b1f793f160ed8fc385460a3279dc7791e76002c004800705c6220c3998d310f113f06376807e9c2b0024003800b057e20b41718883068220f41a188391ee2223c19187470e9221d44308e1503ba039418f4fbf83b2))) (q (q (ReplayFast.packedGroup 6 0x21da24bc497110521b6003800b0012217400d80270046223c1ac835510ab220c411884d8cba1d72170c65f05c1125e7db875c804b009c42e801b00160024003802506ba125a424c3b903660b5a2f9c5c90a8d009600d800b0012001c41185f3109a009c424882d004a21b41af8f25105621540be80af16e221da43acaed0a9921463a18d629093001c0058009004e217400d8353092d17ce42e80270036002c004800706b2125e5ef888280ff03b4190405b82b6006202cc05b03d1009e011800b0012001c02c863f004e1d74441405b85123e9a02bc7d308b5009e02c8851004e008c0058009000e3cec0048007001638d4416863f00ae208c42e84810c7e002c004800705c2312c00c80b101561aac2f9405790ba12042908009000e002c71a882d0e86015c02d8865105200642f6807f1146182444586951bd22124159879d1e9e16b2170c1b105c21ca45404059892e016443642e38e4e148a081c59519b1016600380090016009c7e3888b003638d4416885d1bfa208c01180191be6205c564840900b22ccc43082e30632079415381030f9e21d43b98d311821040e02b877108be057c0814dfd80160024003886510520064599c07f0ed5009e00480070016009c43b484581a62cca38bc1c70445009e0058009000e009c441885d004602b22fcc63f0eb9009e2fc8027107117e638b88750012001c0058e35105a006c2fc8855109a008c17180af02fa2114793831a907b165441e484580360fb420f8f5310911c5e426800b000e0024013882b02fa00647a6871705c6006c0038009001617e442a8589102a161c4268027105605f471a882d015e008c2da857f0afa03d47bb80d3102e0c6c2a6812d083637f241ec82f0e562eaa38bc5e70a1e21da2fccf250016001c0048883092f008c42e8851015b196c3ae402597be2172011c00b0012001c191802311263c944418e35105a009419e884c804b002c00480070046224c792888310ba00945ef8828804b0c8c0058009000e008c4498f25110638d44168341107a3ef41a1883910ba1cd400d82e31b121054012407f90ba002c00480070fa21f3c445815b10e9008e191885d00360b8c0058009000e1c5c4368e35105a008c43a807f10560cfc19d883d111e219441480191afe1b340e3849706321dfc204881680ff1c5c4368323004f006c2b485f8804b21d400d840910921dfc0048007001620b403f80ac80470024003800b064638d44168845109a0ce419d883d10723f2c00d8057004a008c2138027062e0624087402780b2008c0138f8504393f2e00d82e31dfd2116191871710da006c17184150636039400d832305c6105418c831b0f9e0024003800b1c6a20b402b882b067e20f4422820b08be057c0c34fc98f9e1daa7e3c7d10ed5211619188450ed53f062da87c49c6b0b8c71a4c878b2a34d2432c01b0046009c15bc669056d1c5e191885d00360164011802717be21844328717107a077410e822304fa18fc1548fbd14e11c5e432885d0036002c00480070cba0d1c538888f0e8e1c5a432c01b10ba2f7c430832305c6002c00480071b120c6c411834b01ca20e203fc01b190e0b8c02b800b0012001c1f684150812104443a813100fe1ec43d785b9102a0394561831d10ca077436b88289f7b006c17187490e8e218443a84151b113eee2be85010d153eae37385cb0f913ea6319854c9f4b0c5c2a64f8584fa0aa267dc3b30f15330e1ab8cbd81ca2b2265dc74d003d32ce14381e8969f0a6c3268704915f156445741038206061a434c28903d121163e78fa8906b1de43c54717882a21d200dc01b10d103ce0c783008037002c00480070036220c079854f169e3e943ae401b969e006c4208835109a0b8c012800b0012001c01382f705f20da41b583a5104620ac67d801881e721a407988450e9621b4003800b0012006c42082e3004a009c17b836910460dac41582f9074a20d477d884c81e7001c004800b0036210442280f30572205c659888b0e2e1c941718025004e0be46988bb299670b8c012802717af0f4417c40f38036210441a884d108a0b8c012800b0012001c01380f307de205c17c83d11116355c69888550e7a21741d28cbb10d103ce0798b4f8036210417183231c6907c639e8591197903ce00d8841106a2134171802500160024003802701e621b417b82f906d60e94661882a81e7211418183010036210441a884d05c6009401382f9074a10ec21c80f303e21d7256ac5170b22149a400c29b0223143c385402988420e6a00dc01b107220d44268845064a002c004800715aa21543a280290a9e15a44008882805320d400d88390052038c02b8023004a0444787854695631df42dc8b2c8d37159c29c4029803620e40058009000e00a456a8892805320d44268845005221d400d8325156220d44268845005221d41fd874f00ae062400d883905620c9401280230d360442558c7450e9e20e40058009000e153c2b48759110500a600d8839106a001c0058009108a213419280290a9e15a45a7888280530b8c00d8839106a015c0c48ab10e62173c03f8007001600242e38e6f108a0b4c4268029004a008c7d581110a72034c2a188550e8a2f5c3a5875110da21841b98fbb104621746598d63109132ce171805900ae10843e1839d0f960faa5ebc0070016002455885c70b9e) (ReplayFast.packedGroup 6 0x3dee2e88f7588321f127b9c7cd1eaf1bb420b87c29e9f1f3c55e4f4d918e003c0068011110d2d2e16182c11b5a135c360430187fe30f418086c316953cee05f80c702653c6e78d857e9e6f22ec0078011001a20aa79ac2b1064a0c02793c15301913c9636289429dd7245c4a08933126e293c49a4c75838e237c33488e30bda1d8431f8a3700a6015436086bf0f4231d43618eeb119e32dc7ab88c698eb28dc3b0805300aa1afc36087a10412237c33488e30bda234c3b3863f00de1f0c63a8f2503d6066c1264f2580a6014420a841f07c931d634a806f00da2c440ea82bf05ee1cc43008811017e31d2775c5ed0d8619e477588c30c361d44786cce1118d3bae21a85ed00a6014416983e50c361d445a188c69dd302340448edd84421d9c10e429985322902003c0071db93ac60038ee89d5f001c7754c95800e3252750c0071e693a460038eb09af3001c6bc4383800e0e0a73ec0071d5d2dce0038b728baf001c2eb4e5b800e3cda71ac0071d21380e0038ea08d7b001c35e4075800e01d2615c007185501ce0038072806b001c01a4dfd800e380a03bc00700ed00de00380369bf7001c72d4039800e00e26efc0071bf535d60038e7c9ad7001c6ba4aab800e35aa533c007155529260038a48948f001c5334063800e018a517c007145d21260038a46808702bc0be8023109203ec7ba87eb0085375e0ab814b073d215626e8486856b006461888830c920ad442a4c31800e30c2698c77d0b721eca61fc26105511926003872f006e00e431f86491a6130c62b28e5a96ff052409848558eba0c8c42a87550e661ce4445882d03520afc4478331110d2156003872f006e00d401c874b0e8e1d24443887f10520c7c31e88158f7e153215ac00705690b8632a88268353001c01b8035187e2dfc0038c3f10aa1f3443f87d100320f6c03a88870352205c1708c311aae20543d1887f1bae3dec3464dd7800e220c00c807500ee204439785fb05ea209c41486f702aa1cd43478f2b09aa377c4114d5784b20902436c00710d930c642a87cd0fa2220c443887f07b630fc3a3801905e60bec3978007006e00e4618889318da319431f8d318c7220a2618c0c51056209c19b8a0a902b3a3c43d42e190aa1f3443f87d1110600cc1708826835330fc42a87cd10fe1f44441801907b60b0459182f5000e0b043a38073102206a43d181551aae21ec69883ed102a1ebc3668a4b10512056003874710221c443be88151492167c0de88931046154c6184d31800e0b04565839b1a6204ca6abc00710221b1c60e8d2d0b720fb440a839b1a63096452441a9858200cc0d486c710f530fe42a87d111060064191836106c6208c41586631bad215642a83db16161e7c019826309be1afa170c73505c121561ed88550f412dfe15f831c90ab001c1ed8b7f08c2204442a8f3500e61e7c26f86bf04ce0bec0c3810b1cb530c619a875896ff00641918365069a220c44388270e96282a42ac00700320f6c408805d146a11841b28361069a220c41188870e96198c5858d7510a928d61ed81510f4121960a8818690c3052c099485d86562d1a170c0190caa1aec6c5800710f61dec3638a6f07da1d1c01b803506460c7c44383ff07f60cac40b888f105a0b041e581a88067001c40886b9145e00641f1803311062174430887f05c228d444785a902aa224c17a82f9187e06fc1b3882a90c3001c42e88270066220c39a8811145e0f8c00c803700722dfc3d08861111e21945088829174b17ec370863c96ff001c42e8827003200cc4418655102228bc1f185a902aa224c17a855316670c8c3ae4a35800e204451783e30066220c42e80190f4221844478865104e21fc3a38a0a90cb0c8c1a482f5018220aa430c7cd05c1217600380331106204451783e30032209c15f88870e9621743d0886505c22182436c6c30d9a37ec4144865857e221c3a587cd10c328c4447485d800e209c00c8655102228bc2d488559126154c4f74033800e204451783e30032209c35c869500ea01dc01987cb0f4216a4524815511262dfc41c82c11b5a1b8441485ed0c822f3443b483985ea0be41b481be8067001c01a80371516221c4088a2f07c6006435c807300ea00cc43f82e10862223c15483fb1072215417a82f3028e06fc56582251f62205a42ac01906d60da442e882a9073001c00c86b9102228bc170888f10fe0f8c03a8077058220e440b88550f42292440a8b7f0b7236b43618b9490ab001c3b28e5a9073001c43f8035006e2a2c44383fb00321ae403a84350552204451783e300e600e401980771072215406082eb1056087442ecc251045215600380370066388c11287611cb520e61f18f0d0ba61532170c00707c621fc0398037006a01d4170888315160d943e887a102a2055422d82f5058210ca170c8270e6a195400387470eaa0ad62a78e5a8353001c03a887b148a2e946964027835e06a451a402586aa10246f1402383560ad416e401b86aa0c7a005c0af05c10026076831a800f006c0058009000e3dcc00d800b0012001c449854f1aad006e42e801b001600240038023004e009441c835f06b62152420c5fb0dca3ee2012c01b004e008c42e800b0012001c012884106a60d3c42a44978dc21f0a012c0070016002442e802510c2008c4368497000e002c004885d10ca208c00c86591862)) (q (ReplayFast.packedGroup 6 0x12046015033970e40b4471501b85fa3d7c2af88d29a2b23bc39a87471a2a238c3218c349a2b23bc3a3873517fe1b0c14c8d15186919de2de86769a2b07bc31f865d1a292ffe14c901b17df18fc0299033174223bc5ff88e30c8e22fc1ae8bef205740ac0e14bff974223bc5c38bff117d40ce31f808d011240cc477865d0c8622fc471834f170940ce46986450cbe238c5c388bea0370a6417e84350f4e01bc036901b0e8e1d3447788e31ebe40ec81c9033085d40f605280faa07701bc0368071058e0afc4658f771ea940e614c82fd1ebe234c2af8b87117e00f41a2817d023a00f4037806d00e22b1c1908f55038e32c281bc5ed0c3540d60f78730907b0cec41e501ba0360a62819c1ef168509ce15f8272a06316e42aa85890bc5406e0f78fb51686232a6e7c8ef0e6a30d63ab87550a9e30d2691c3471679327e3a1801e988f1aac3f74a638e9e17b43238a6285330a6445f8bff11d60a6445f829b193e311c51b88c7065a0fec21c83a51b9e1e8a683c7410e86341c46b4c9f946e231c037806d03de01c45588ead193e1c842f78b2d11ce16d42be857f0986406c3984c9f918e1b0c51b81ef11d61b1c4738c9f1a461dfc67b88ca993f311c51b88c7053222fc3a7806f0f4e01b40f780711eaa1d0c00f81b1119640c43468c9f0f4540c645f88eb0cb240be34a860a967b1cd459e4d2380da01bc0388ab11d5a2cb42da8d22a05b1b344754c4791e634a414c88bf188e239c47590278d8e361a623c06d00de01c446388f315623ab48168773053222fc0f788eb146e361c3618c470d1a130c8138b2d0b6a15fa816c05300aa1b0214cc29911d540ae0468089044e06441125029844e08940c881c2a04f01b40289027002608fc098502780de014c408812f0481402623584a28533231c3a78299146223ba14cc4350f4e07bc046808b011201bc0298071146e319c80488bb06e615a408c8299165e2a843eb863f0cd2234c47186f70d9a2f0434a869711ce1a343d182f107a23dbc10e500998ce235c463806f00da01c481385b50b723ab42aa80f1146e01b4469850f0cae1204254848f0a9a402407750278e9e0fec0f78b2d0f6a1dfc36186cd1196238c33486370e6218d40eb82cf093e2042662cf310fd5319e51b808d011201bc02980551f7a15946a58487002e11942a48c67198a1dbc0e190258cd207ac10e50238e7e0ef415882da99ab33543aa50218ee61ec214cc08b0112014408c8117012e033a149c29305313a7618d8e9d063d29be3618a6ea03f2a2c218501d86aa362257ac03d068a2bd2691c1ef0afe1cc41608d22a037028469182cd102140663bc83ad0f15405e261857ca01b043c31e8635041a19ca68acaf9117d340e3308cfc986b0cc461a83491a0507be47581ef11de345446b88df11a6403447185fb11ce17ac34b8ba8a02b196c69550138e6a1d62808c2f7012e2aaa807c1750bc5403668a88d703de23bc2a988df03de2f7c477500b88da128a804c09d0afd345602a8fff146e14ec46f853503e607bc477854f1a29400609783a09a2b17ec68a4d298d4e23aa60bc7331b652a0e34c8a8283df07bc46f4be98e7a2f2a0f7c8eb17d207ba528c8a711a507be52885eb0aca235c3a08c1711c617ec0f74c1794a2159446b874111a62f1c60b88c3146e17ac30488a30d2a23cc3ce87a3151a1f2c1e888cf11ee232c694874d1f69305e5288a370bd60234044805305a61d0c0f785fb0c06238c0e18565178e234c46b86090c1e228c34a81b111e622fc3ce87650ec2089a0f7c8e703de305a528ca3700aa294480050078d4e18225c6c73b17192a962e9854694a323ac46f87410bd62a9452850058e82195c7e74aa591be2a94353869711e6239c3e887cb0bf6180c30088cf11ee238c4088d2915fa1d3424785450a9216d407588c720070fec3da4ffd8c962f027fdc5951a353fe609785829a1716545cc4aa58ed223ac51b8aa511e61e7434a8ff911ee34a46854aa59ff223dc4758d2911be1da431f86a715493fe64758ff911e61db446f86a71ffa230c1b2836906d6233c45f88bb05363fec36187c307da139a7fec8df1ff223cc3b683230ed218fc51b80551ffa22fc1ae836f06e6231c46788bb056220bc800c8d70a6a3ffe23484869ffb1a9c39d85eb1a712ebe046808b175d3fee46f836506d2233c6c388be9ff31db451b806f00da014c02a87a10f3a1afc33c87c31ff20d4c5884ff9946e1e843b6879d00a6015435f86790f86110c46783ed11be1a541d2832300de01b40388f550e863e4445f83731bc222ea7fbc46910a93fd6327875a9fe7117c20783e899430ac41598ca1118d3fc6045808900de01b4038811706ce287c7aa4fef818a14da7f6c8f31fd7056c4754fe988123fa40a38a289fd30d3417a4fe787be28ba6ccc3d11b3111de3af84769fcb0c74659831a9fc71d346964fe1802a032a7efc23f0d213f6617b82f302a63f627eec2c105e63f6e1e683cf00c53f6613480629ce319547384fd7859a0b3c4434fd58cd22a827e9c28b086601ec37a4fd18e5e0e6c1d181491cdd3f3e34b8b969f9b17ec4ab815b12b13f2e2e4812b0afd3ef62b285348a3f137c0ab80628a3b147428f4fb985823c127dbca2f07c61e827d8c1db0c6d39ce39d86b117b104fe73985df0bc6141409f8a409f4f1f345798f731e9a) (ReplayFast.packedGroup 6 0x230e47788eb053223dc51b850f0aba1e7434a8b5d117e2e7c4618ad71a32233a5aec29911ee23bc2ae88eb00de01b40388ba916ba3d525d4cba911ae14ac45d808b01120d9c6524ba98a5622ec475829911ee28dc3ce8695175a230c1b3805300aa1afc3d0806f00da2ea462685ed034a238c24b8be716212eb62ae8b9f853223dc5aeca75180d2a3629588bb0e6a341c477452b8a5623aa528c3c5175d239e20787c28a5714ac471864111ce23cc353873b0bda18245468b5d0fb628dc239852b11c63ef452888d696bb2a3429588e311ce23cc320873b053223dc3e78b5c951b14ac47188e711e6190439d8a8d16bb23bc2b08cae951b14ac47185ed11ce23cc35386410e7618243f981a501e201bc0368071146e2a347aa8ba3117e2eb45cf8bc6951b14ac47185ed11ce23cc35386410e7618243f98b5d119e304c45f8c1f06a6231c0e58a8d11a5307e2958c198cde1daa609c369178f2f1c3b64b5d834a1cec046808b06ca379441ac46111960e9441a48e78a56238c320829911ee28dc47388ef0f961e746098ad716ba233a609c6950a56238c2f680f1053223dc037806d00e23d543a18ba314fe182445f81a5170e2e7c5d6c05100aa3ba4469848111ae14dc65c80c8973f08345e38768970f0234044876b0eda31d410e4b5d82fa0a6447b8a370f961e845c383a507a2232c5cf8b5d118d2e7e0f78ce08fcf004c3f34b8783de2e1c467833b065e3c344614b8780de01b40388cb707b6231c1948f5495af1f3458548e78a56238c2b08bde8a5714ac46947e783222aaa182c2b1060914ae60c8a37053223dc0298055182623ac56b88ef0fce233c54688bf0cd22e1c5cf88f30d8214ac47385ef1022319c46b48118e7631fa295c1ef00de014c03880550dc21a3434586370c6a11ac0eb8f6f10221314097852a973f2b5c4778c19182623ac3f388cf151a22fc3348a37053223dc0f7805300aa1f2c3b4879d0d7e1b843e0853d0c692a361a2803d185d1f9e56b88ef11d6304c14c88f70fce103c5d688cb1a522a3447947e7973e22fc14c88f70f9e0234045806f00da01c424b845f11ce0d943f38f54975b2b5c4778b9f117e0a6447b8cb7118e307c3e78a37011a022c20788cb151a23cc39d87791886230c1b28da308c12e7e14c8f4f11ed2a3614c88f715ae23bc65b88c7183e28dc037806d00e22a347a78f55117e1d0c6214ad798260a6447b8ad7175a233c5cf8cfc975b304c6424ad7982632d43a98bad0ce60a6447b808d0112014c56b88c703ba10541aa901d043a0afc16481c295af23cc2af829911ee307c56b4bad98262eb467e4cb5919e32161a48cfc9833234c60988eb11a6143c0e381ef053223dc68a863d091e18dc65a88c7183e157c2578c19007a32144774d15853223dc46986c30dc223ac473850f1a0b1a5c3814cb591a60a6447b8cb511de32dc5c388cf117e197c68286c3100223aa682c8d3196a23bc5c388bf007a197c2af81c703de18f42478d14988706c414c88f71be6310c47983a50f9a1e8266ac06f00da01c415f82c71eaa358c4654cbf882a2e0a65ac29911ee32d4469865b19f932d6191834b06920d0c45f88cf1186105415f8d8898931a5c3824c1f865e0ccc19b88cf117e3d3c4774c198ac2301a5f7c6550e6a30625f2c5970fdd2f760ca81c2853301c4037806d17ba3d545f288ef0e8e1cd43fd88bb05321d54636875717a7153c68288d685332f745f288ef0532233c029863f0cba22fc1b6902b17a52f765f288ef0e8e1cd414c88cf17ba235c5f78cd511a52fbe04580890a9e158465a4bdd97ca23bc2a987350e8e307c479859500aa014429085b30532233c046808b17de0f145ee8be511de1d1c3b9806f00da01c41f68dd90f621b0c2da85b91d5a15fc1cb8be511de1cd40f78d1b1a3e1a5434688e697df307c4798be511de154c3a387351892231c5f7875498932f9447787350ee6165414c88cf0f4e0234045806f00da0bf42198c4906462ecc22b4c4997ca23bc2a9874720252f765ee8456983f2f944778c4911ae154c60f4c498532233c1ed87a7011a022c037806d18920d8c7828fb908ae0afc2194c4997ca23bc45d8561183f1d1c39a8db311d52f964698be511ae28dc14c88cf00a201547af8cb90a6e3a543e88c1f11e623ac694865700e201bc0368f5500aa28dc65c808b011201446a58fbd019211cc6248c67189622fa60fc8d30532233c47586570a1e307c51b8be511ae3d7c1b28cbf0ede22ec334855f117e3fae7de84731e793d7e5f2856511ad345675d88ea983f2f9446b8299119e238c60f8d149d2b3b0457380c89973005465c4d15946e014402a8d4b0aca3ef474d8ae7090e328600a80c8983f0a6446787d11fd92ffe5478e9b01dd2f963a08be511e634a47fd4be597ca238c14c88cf0fa22af445f807100de01b45468f550f4e02340458bff08be118465083a5079610cc17e8c55067e3d7a5ffc1b10e820c8c1ac8371118e22ec1588c6097cb1d0414c88cf00de01b40388feb11e62a347aa8be506460d641b7837117fd2f9614c88cf1fd623cc3e88be5205a1d34046808b08c20f2c4658c038efe1eba5ffc8c7117e22ec1588e9485330a645ff8d152066345414c8c1f146e07bc02888bf1806352c80d8ce10191406e0f78e569807235c14c82fd1a2a3d7c5f7901b11a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb43e44ee982ca3ba281fc699128540ee09383a0a0730cdc4994a178e96285a81ac427084a3d52819c48f174940b671e8942a05705ac05150258d2a346a80dc5871a35036e06d8072a02b1d3c3d6501382b62512808c1d9170540362a88522a00b1c6c802500781d204ac05150058cae20427fdc59518813fce2c88d1a9fe307941ac83189fdb191457d4fe38eea1e227efcb9912853efe49a82b912653ebe26a84c69f3325b40d8891a9f230c9419c89189edf05ac2144f5f8b0a15f40a581309e4b01742d94f0d92e61a9c4b64ee9813a04c2772c0510f8a34543e04e95865e399e1f78f86999f195c6674e658c8a19044cc4e6380a2003464a4e5b85061a4a684c5ed1a1139264a28f251281390632086188a23229c4cc44f1891e12a2268c4d10b0a15f40a584d90b65134627884d10a21383e5c585850afa052c26d85b29c0f076418c4c05815e0cec6024e0182a60faa6f5c35d074606640f44dd982da33ea6e7c1c7206d36ce2128d829b0b173c37387c09b071ba43e14d6385161bca6abc051001e0044006888a9a5335b44e04d278d2a1a2c70d4d1f84fa089268ac16b14d5343e2c48baa9a0f1a9c6684cfb851228de0288a3699cb01442e88e7f001e00347a68037006a0c8266fcdbb0f110c0615c830099bb1a9c5d14cb98e8632e265bc1ed196d335619f8f98903f1a5c40f400185a6000265ac74d19692e3633a8b8c8fe719043f94c618d423182575c74d15d51bc61658e0e8ddf01440a380628b5f1bbc03e86f08b5716ac02f85ae86031d3c1804cbd8cae2f0265cc3391f2132de3d3801e95071dd454148118e76401a013c65710210086010802680031e9c0004cb58ef6337a61bc561186d32be3bf8e48994b155c80a4c9185663992275c74309d531fe1a08fae80d7020c03548e188d2381a42fc85f11c131ee1bd8e4098eb1dfc6c14c678e8e1eb2417c33b105d142639f850890bb1ce442e47f38e761fca148c7790521187e32c861e98c31d0c6724bab8e8a2eaa629c5511dc904f63a2813c988714047314aeb8bea2baa620c73b1a3d30d62f79004983f1b5c7f14ad58e7a2b52011c7430045146e3a2851a97231d145c84c138bfe399a603c77f19b930063bf8d8497cf180c7ef4bdf86aa3efa252c2c709492f761408f6e97a713dc8044bc78326355a5d7c09d1c012eb62fd8dea97430144007800d002220a25cfc6a720312e1e028800f001a00444474b3386723152577c051001a00440078dde953724b40ee89ce951b02e40514a7580a22bba51bc00f1cb523de1e587a091e70d3420a831891df029417a484581f221140fe48eb8e7e0ef41928c9091bf16e45ca405180a2237a471c2cd0e61235e2da8c8a91a71f4478e48cf8b7216342ef48cb85d61cc2463c2c7083e0c6245fc2bf01ca0d4418e48bb8026032241dc74518c120d615f8aab2022004c7f2452b8e7a3fea1c3c6651e3d022e3bc808a85331de43c441f3875a329a0f7c5bd0db90236062836705ed022e39f8cfa8113352c04b8a7680e315ac1b9876e80df066c0f3406d83361cc202ac7cf1d81014681a8a3700a20154174806d0d2a1e8c69488f280db014416088cb053223dc0f78a8d0a5622ec0368b2f0f961f3c4799019119d01b629588bb0ad207ba02ac52b117607bc028836b01160224029c5690231014614c88f703de28dc29588bb00de01b402980711eaa20d43e5879d0d2a01444678ec106e2235c3b5863f11a6120462588bf17ba2e1a028c83503de28dc14c88f70f961e843ce869500e201bc0368f5503e6014c0288055086a0f9416683870386023445f8ba311c6125c35f483583de0a6447b88f310761f3c47588cf0d4e20d241dc8f303de14ac45d829911ee34a441a88cf06e22eb241ac07100de01b47aa81f3118e0abc5468053064a0ef441a88cb059a070c0468c53117d02360f7852b11760234044806f06e640941134835951a40620f9c1ef151a14ac45d829911ee02340448053196e0d7c15f82c90596233c0e181f3062a087466a88be83e707bc29588bb011602240288117021e15ac06741ef8a5622ec14c88f703de022c044805111de20d441d874b0e92231c47180e503e62a6c15f82cb093e2d842a680cf0f7240320f9c8ef18f6349c599852b117623bc41d874b118e03943a488e30116022408b810f149607ca41dc29911ee20d453a87cd10752d8e0c981be94eb20d4477852b11761f6c5b18357118e1d2c53a4b63906a1f6c477852b11762d8c53a874b197a231a53ac07100de01b453a8f5511d6349c4778a8d0eaa282c6368bd296c701c4037806d14ea3d5447588f30d4e2a34465877919f529d641a87db1a4e23bc546852b11762e7c3aa852b11760a6447b874b118e29460728afe9187029417d483b919e349c6e7483591de2e844778a8d0a5622ec14c88f7011a022c46188f31a5220ec53a8a5106c620d253ac52b11762e7c4678a7516c622fa5cfc54f0aa628dc7f788d694eb14ac45d836718f6343c19888c7057e14ac45d8bdf11c60774072831c907723cc694829911ee01bc03680711eaa29d45cf88cf151a20ec45f852b11761d7461a854f0e321d2c6208ff0973f0a6447b807100de01b47aa8a75151a14ac45d8bad06ae2e7a5d6c08d0116014c0288ff308c1230e46188d29753075418c4b9f968e231a5aec3ef1801) (ReplayFast.packedGroup 6 0x242c1a48561139a2c844ca4e21857e0d3c86b4c339c42109407a8c330f761ef484b84a10a99425e8518aef0c461532619c0f515fe388421283ed040e425c554910b0f8229ac37590ef001a2e1c6198f88a21703d4710909715522bfc21283ed040e1efc2e78e7f1f1600345c38c33801e30cc79b509795e629d2710c2bf01ea0c6c1a783230642081c3a48e212216242c49387490ac2425a885c1e52183173c51b4e21857e03d418d834f06460c8410390c103ca388451b510783ca175c2a650c18e92379e4858561221d03d610387490ea64304485856101ea441c88589830692379c1a7910f924e425e88689cc9bcf03ac15f83191bce173c2e38e6305020e8c84b84a49bcf0afc18c87c521d233ec14487db220236641e882f30326379c0f4510b81d60afc1a68a29078a0c640ae839b1b52115c1408257006a32541218e7f2201441e3a490c101ea081c48580eb057e441c191834906960c644c18927221643ec4e88c950b9e273438787c919f613fc27d910120ea272c3f189b2a21b198c3ae510b87b62b5c3e6886508b5441e3a490c1040e242c2b09106a2131f6c3e2510793e21d7207ac7492182081c48580d3057e0fb420a830f130605f41a48561220e0bd405280f4a20f260c1a48adca20b05540655103844a088c12f82a8a2031b9c3e450fb857e0d3c70350c181d62d9487d90fd0c7a12842a190c11cc543fe3a98e2b0eb943f62ff85fd006943ee075831703ca38ec64a50f99556032c02e81bea1ef215429d50f584be0a9a103c0e5040d43ce0f28f17884a0c625b2c6eb0dda398a103cb65040e3c5c1a882bf063a0c6c0f281e3084e00dc53a849d21dd43c63ed87c0a1df39fc2a64b658e923c5c1a882bf1dfe109c2128ba10b9e10544c180e5117e081c788854d0a9e126c4ca803703aa2d9449342079e2e0d4415f801301ba02dc57f831d0636109c8778fe5014643c410382f6a1df0d4415f80dd063a0c6c78b842714ea109487750f1821e05140c450ef8bae173c2a64f179e2e0d4415f87490e8e274c77f88bf01ca07940ee81e321d600dc05b80a3008e059c0878e35085e43b60c28134a1d71d1c3a489d303ca039438e870f0bfa127c5b085490a9a26bc2a7816f14ea38d472e90ed13793c5e1a882bf0e921d1c38e870f21d6274c77f88bf01ca07940f1841d14ea38d42eb89bd16c226bc78b887f0bfa15242a6854f1cba43b62398bb49e2f22fc1a882bf1dfe10740f285d70812077407280b70a9a028c02381231e2d43ae1a882bf083e3bfa874c41f0f91439e0cd81950441439616282c310fd438e13d82a6a1c3137c3e890e108ba11640a8837100c609740ae839ea1c3137c13180631bae09e415350df86de116422d82a502a2018a86ec68f0d1606841204db18db636c286dc3571591436606082f4a1af077418e50d587b20f5c03150d39a963ef40a984dd00c543462bf857d024e12ec03150cf8cde2cda866c5650a8937361e98dcca1971d243a58958a1934324480833111f943261a48337129d431e4868349130943163c1878112d5430e3cf879d0b4e3aba860c425208142fe3e88e90a17b06e4179423b8476003a85dc3ed156542e637687c2a16f0e840b3813287930f241e38062a16b1e8c859c3d521630f4c03150af88120c62856c13300c6059c1e990ab84660e6a854c3230ead429e39d873f127d414e1cb9052a14b15bc7058a9c9fcf3f9c4928651137d3f9e321865d124d01460288fe68a3f014428f4fd980a23f627eec0511fb92df60288b7c800f01440034eb180a23ac2757c0511d5d32560288c949d4301447504e9180a23a426bcc0511af13d860288f609d5301447544e7d80a239f25b9c05116e5175e02885d69c6b014471a4e0380a2380a35ec0510d79003e028800e801b0144006401180a2004273fc0511cfd35ae0288d6a94cf01445334a4980a229220bfc05102fd291e0288a46808b01440224a6b80a229aa031c05100c528be0288a2e90930144424486187420e6c0b38860a147014451b800d0022003c01c863aa1431d4424f89d2a13f01442d0859d00c54276062909b82a214da84cc739067a2842611c5ef1845415e0289056a12f0524099509586b63bfa053c33b014d424e0288eaf0f3e424613382f89f0301440088f80a11f014484785d10b9e0032847c0510ba2173c0078e7f110542363e18cfb0641422e26e84df0a7542264f083fb130d421e387871115bd421639f8000968f0cc43998b46a1071d446474fdb80a23f6a840c26520ff055c1f3507d84d2099c17d507b81820d8c7114f8b80a21f0c3e08af302de10947c5507980a228bc3464f8980a200447c44d1580a20c7431c8d150c6d41de27d90758b0a2a7c2be907382963ba2512c749144941c62a3906f812e03ba836c42107360a143e44dd182de3742639c6470bda1d0c639506b8512079a834c2cb00262a2c1a980971bd9419e3a687b4a0cb16742c15063a0c6279c3bb89bca0c71dcc3be89baa0c3277c3b989e0a0bf26e43be89e4a0bb229c4b3505b8d221a2c1428240a0b30144007800d0022205a82ac68b20aa1a3a82bc04504394156301905385060902828c3ef1849413e02885a30b4a3abc7504fb780a23edc3ce504d82aa0bd2825c0510fa239f2824c4f708d61312823c017097e090a822c6690c6d410e0758320a083)) (q (ReplayFast.packedGroup 6 0xb24165872f03ba18f487590ef056a224a513c1dd015a03d4513872f05960b24416849f0c7a1bb487590ee944f03d405681dd0e6201fc2ff85fd142a20b4212910b225d156e3a980ad0a4203d42ad874912822e0c51383231272155c5908944944f077403f90d71b1243cc8758a271866442c31e4b8381ea156c3a580ad0e92250416582c9105a127c64b455b815a03d43a5855b06460cf41a1913303ba2e0c48080e5063a0b2464b849f1d252e0e0ee88c7082a2e0c37882c9192e127c6fe51338ab60d0c19e8323015a03d43a4871b1306242c20a80e521b61bc484a8bdf059237f473f899519a627444e68027137d44c60d08a44a25f44942e88b488ab71d242ad89950e92155c59089cca25b0b240ea807ea24f004424d90eea2433d4c485511d859610940ec9042944f109c2128c3322162d243978a269a071a64045455b8ab602b43a58d030596325c88ac49f0071325e165872f03ba2e9431e86c30dda43ac8778c97104e443643d801921db1a5c65e50eb81da2d92681c1dd0a4202b43a9871b0e1e01fc50a842522162e945a48a270c7218f431f86eb002221dc413887b1f9e00625a4d1250b9e0032513c5fd03ba43f46fd831d06b615b250ac07f0642410c5b290fd225600d22adc1dd015a0b242ff807f1866109484a86ed0c6e18fc3ae855b019b155c481407f884e01fa056c747133e02b43a380e5122a03d44a580cd131a0cf42b18b2113c102b63a380ad0a8e1d244e98549093e35ec5a4832102de128407a894b019a263419e8a27142a21fa513c5ff001e106c1418979144e068a50ac3ed0e3e1c3c38c800d083625e41d382db142a0dfa5a4c7470e92274c4cf80f5129603344c6833d03ba24c4507c6671a1902b63a3899f0e8e27242a780f5129603344c6833d015917e6642911c848b33ec31c42078942104c2089120819b03d43a3894b0e92274c4f080cd040e004c07582cb224e447c4cf89310cc20d042fc910b18ee09122fcc0f50e8e252c498834113c203ac4cf866116c2091667e8914840f03d43a3894b0e92274c0668207122a0d0c4f08d03133d081e0728b6106ae2d22066c74713c203d44a5874913a626bc06685f9040e35ec24f8245122a03942a4854d133e153c8758661225909163a389af01ea252c1a1855b048a4434498424581ea1d1c4a583430e92274c6bd849f141e267c31f8cfc840f1d1c3a489d3040e039407690fd122a43b449881dd203a10444cf8c9509422724122863ca1db198c87642078e8e1d244e9911f1262198c876891506ae0c741038efea1db03d43a3894b068244522fcc74701ea252c3a489d301d60b2c88f89310682198c2fc9115122917e607582cb223e449c051801500260d5c86d8c77008e17e40878e3521d903363a389af13c203d44a5874913a6154c06680eb0596447c4988341221903363a389af0e92274c07a80cd01ca0d5c4cf8661225e15345a4c49f1af62d2443f512f8e8e154c07a894b0e92274c875912d92620d043ae50eb86ae03940ee90d7003643ac1648d7b223a44ae24f863ca24f0b2c0f284112085447e1aa90d6a23310241ce45f99af617e2875c72f0bfe17f42fcc31d01d621fa186c0eb21f909160769117186a276a103d0eb223d03d63a48747040e03d448a89d3048a0c342a18e210bf224c25edcbdb12610c3607a87470e92274c186910f1262081c5ed4de78d2e361a5edc9150bf30d2c88c430d8e8e081c07a8915048a05bc8938561062e1d244e981e51c6a26f40ee830d0bf2447415f871d0e1e379c714887f1bda37bc0528bdb135d379e3a389150ac2379c49851278e8e03d412285f9223a1d244e98207122a0afc31e863b0bfa18fc43f80eb063a0c8c89351298c7e449c48a511d82de14041458e7b801a004443f45f9848a1d1c3a480f513a6078c2ff85f91c42443c2a18c850c7917e63a3874901ea274c2ff81e3048a0afc3a989310bf2267c88e84a10a7a150c190831d02de003c14181a3034a0bbc4e4871b0e1e183c54084731cf544763398610990b14040b7828b001d17e6333899e848b1d1c3a480f513a6081c88e82450942267c2fc91291262199c07a87470e92274c122899f040e245488e84a1224632144c6512983c60d3c71081b902d6398c13e90568bf31d1c10380f5122a44743a489d3048a1284891898d0692267c2b1849f10fe03ac7108b451261091688e87470e9203d44e98207122a4494122898d069244a443f85fd0a9a151418b854f0bf218e2894c7470e9203d44e986110c7e081c48a8245131a0d24893ccfd133d09163a380f5040e24544f082450cc6267c2b18be2a24b03ac2a6424581ea1d1c15f874913a644741a6841313c210248918411040e24c40ee8e2101d643f431e911709f6276c89280770372415c0d182a5048944963a389c908e211cc5e25123882629d415f834d0822398c18e5121801e442a88fc1e310fd44763a3874901ea274c15f911d2236153288ec2bf223a2d04190511d857e446e07590fd0e614466889899ea22f1b943718e629bcf18fc5f140f581ea081c3a48de6a22b156c3ae4805900a013a6f3c2bf084e03b418d834f06460c842e887c91bce3ea62e880ed1f51444e3338cfca223130c82d510f857e0d3c6c4510b893e128400680389867078c2ff800f0dd628e207ac0f5040e1d246198aff1306) (ReplayFast.packedGroup 6 0x390a8d4c9d90d2e277a8d3c9e5146302b44e4898d13c228c44b151a5937e307c4e0517d939a207c4e54e439c86279a8b7d16f22f9468e717877f12ed468614582830d19467e399873d135545f68be89e6a33b1d343a78958a2bb45744e387411359466e0b781670b01327e8cc8977138e327c4a45199a14e007c4bc896d12de056c4b95197828e04c28cac739003d464e0568754a2bf01ec8af80170026121c02f81311e3501b6036863c8e0b269c4d489a5124226b44be829b0d8a1a643825191822a045c0a680cea31f25bc890c983224225028c6c973130e25147a9890ea1e31054878518ba1aa46261a682f2a30f16544d1518593b6279c5c689c8a307429c72151818eaa45fe3998735138d45f63b9877b13b145ee1b18f0498471cec611517993ae307c4e748039006275a695c0ad1a55457e2e2915ea2ef0da485e517586d20bca8b9c9311392274c8b8ccdd129534fe69f89c10bea26fa8b7c7730eea276a63fc9c7129224bc0568c7ea2db1e8c3ce83cb0fb145ae4ec8bef138d45a60ce8730a2cf0bcc17c8367019545962ff88e2a2c7277c4f189d9178a271a8b0c9a3134e26a45e289aaa2bf0b342be873109663ffa8aec73b0e7a268a8adc595150545661c587a2a2af251c0568933128a24fc4fa8a0a90db21b436686c7175a20a28aac2c104e1454e09381530741016e02d8826a0773f6c81d515182d605941d1514f850e10c28a6c5a11a95452e4e88591136543660568643206d33360568ccc9feb02b41a18ff4a19713f48054e7b801e39ea860c2a30822117a6dac45908ba0d5c0c34bd785822f5a6cfc7410c112ede39a8bb68e973c6c69985828cc71ce46da853a815b02b43a5866296cb018c86a90d88e8f13545f346638cc61d1c865895d12c64534860914b12c22d9420c914912b61a646cf51498dc21f226cfd0c10e8e258c331914d12a225743308b650a1e10646cf8702a18325743a389632196198c8a6914912a63d342508b651f4e25842a685450ace255c353906f0a2623f44a886610e361c3c860860b06460d0c0d282f7126545362e785d11e99452e3a3896321963e9c5b2514992ba1d1c4b190cb16ca3e9c4b0871b228f255c0138950a2871cbc17b4b658e9602b45b28950a27b03a42a64b65815a1d2c5b289569ecb0b14161911496cb02b43a5894f0cc61d1c4b190cb1eca0c8c19e8347219244f449989192286161c8a289530b1225542e3857f0afa3e2c2a680e31cc602745b284bd1c72075c4434f8b8942127c7a68fcb1f1638c444351458ace3fba8a1c0ad0e9624642ae895d0cc21c6c40889611d26254c8a0c5672276031429b84db1ad63abc819c1bd05f53d962ae874b015a2c844ae48d78a8a151c25080e31cc5198e3a580ad12ba1d1c4b190cb0cc6076c4ab865512a2235c2ae875d0aba143c89e8655178a12a4819895a91af02b486587470e96235c4b146638e8e1d2c05689632196198c4a788d79f4e258446b89508cc71d2c056866312b9235e056874b0e8e258c86586ed1eca36344aa858d12ba235c3e44c958d4e369a331c919068e198c64a513f8ce618ea7b2c74b015a2544056874b0e8e258c86586ed082e255c141913f0e9602b44ae865521961c6c3878609178a1a547b2895aa27f15743a580ad12ba19543ae913d929e0cf4864893308e612044a9913b818a1a6a89cc149026944ce6208956a23b0a1c0f350c18eba153c2a2503592ae196c4a84fd18ba243027c5c5ff0bfa221a749c71d0e1e309a71cc63d21fa2a7a67ec0df014532566868950986f163464e47498e361c3c69c455b85960b2415a40f582d20b1c1d18dd104b6090a056c7490ab602b407a874b0c912b3e4898e3913bd192656785d10b9e19243de87b9186633943978aee986717442e78b4d03ca30cc39782c9222a18f2619c1e5064228542a18c12969b0b2c00681e52085192656785cf0ba2192407582cb001a10948464649959e173c2e886490f863e2c20f8425082a40d4899905918662e1c42888268c932b3c2e785d10dda1efc73f8ce518663d547c480190c920d045a68dfa959f325461b8ace992b004c8928c95084a109c8854c95a24a0b2c3e48633208530de61b87c921d635a488a854c986f109421387bb1866442c61b80770bfa449c18b863c986f325484b4acf95e62da43e291331d1a0fb420f8425084e40d482c8c33001a2e1c41183090031283e1648072902b03941ab831e8e931d2407a89410ab6249c1a08a0f1329156e05680f50e921c7c387855b102a25044d28e9319fa16d42e885cf0b8e2e8421281d9223a20a41649095197e0c64190890b13060c8c29f873103423f444b783a7186e161c5675137877a2a7267ec749102a265440a874901ea25042ad89a51e2633f2749c7490ab620544d280f5128202b474983ed083e109420a896f1cfe260c7899120a26b07641905133884a109c0084e938e9220542ad89a501ea02b464b89411693242c5a489949bfb14e46f880c899fb242c5a4cb491399325e0728f1306b62e0e73f8a2783b20c7a40ac55b015a20545134b498cc20d0c67e481583ba2e0c03f88150bfe30cc21286ed1ad218f42a19040902b07745c1807f142a109420a910b1692205431e863b0bfa43f431f8549111e153c19e875c902b109488590eb10292e0e0ee872f05960b2488a863d0dda))) (q (q (ReplayFast.packedGroup 6 0x14040085199803e46644bb525f92f23c3468d5207857e481a92ec16b02ce01cc16580a2a4b70ecc1d68936a4b3028c03952558bda2042926c96d23832b144c0442ba4aa491c0b7818d249a48ec84f859f0a5a14cc26d88590b8a29d42a48e630516470421588591ffe121c31e8731002a005c33782d106de495e0de90d505f549560c6923b0b3e47542c3847324a748fc8d4878922c549463eb8ae8a49f01f4219524d8b8e491a925c97712c2262c4e88a4f125d28f66ab8011001e003451e52498bd618f469f5247831a491400a846708ed49160c6924389b6121a920c2c9059601da91fd17f138a1cec4f1523d80f6059c6998584a47706348bec4db0919457e3e88e9a989f3abc62747bf924e45f44df447788ee16122fcd1a90f1111de0a5816702610dfe7ed82f8831b11dc1bf87a307a60f541c5818d00c50dfe3df847723de48f41bf91c50b6a0fb4248915f0b061b0c28085f9072e355c3b986910bf62e843a687b68f7f11dc8f7837f0f7e48ea91ec47706fe0a2c91dc49122bd45ce8b989e0a2bf1a3c1cb858288ef48ec1bf91c523de457c00a800d0a0211da8afd15f06fe471424885830262017c02e92359ffe416a23bc477246a121a91dc37f051611dc91952398e721cd449f51b3938a27944f191b3139d48de4ab8337121148d60309054a4670a2c7419054a4631d44500522f94a6207c2be521b92ea275c90d89e299030b14640522d93b6279c4cf89e11ada274a915d22b135a1d144a4522b8e7e1cf449d52298a9a15142b48baea427275c90989e2a44f02b48da89e4a44b1bd4577522392ea279465b892ca43f487c4bb522192ee279c90fc00112913df67be894aa3f7151c8fd8544a43b25d44eb921b93ba340c4a3521992de1b344b95217a1aa0be290ac9491ea6244a909c99b139e47e66b689dca3e702b43ab51d78e6e1ccc4d651bd984a277a8dbc745003d46ae4a28941225324e46b689429bff279c3a689d095a301f4214437fa2be0fb48e2837f0e9604bc1c587a3103e15f4568840b0812103c8b785b50b8a39ec7a6874f0f612b466ff837f22be1d2c097881f0afa0e2c3d18395238a11cc31f8ad1225210c48eb8074a25318fc2108a2b002247ca568c41b083e2b44398846918612b4623985b507da17147c080ad2355207e699846700ed0dfe6ff91c507da207c3d1874b0f3a0e9408d91970292111402081311dd21d8405084910afa16d43de8783085e10ac1438567063a0c8c56887b10e3e02b41bf897495a344a44f2481f9bfe47148af91f5103e2b4421991b723f146e67f78537008a02fc063821d00ea06f42428062a36f471456891b70b6a47541f684730c7e46e48e791bca37315948d491d50c7e19a490891b914463e6490591dd8e1e1c6c3a7860912ad46e64e48931237206c44a551b78b6a2b4423991d507da46dc8ee52119fde14dc83780bf241f44542a4520d857e0bda568d1ef238a2b428dec7b12379482e00f9203a14e480a7cccf9912692b462088ad124012f164b8896d12ea2f144b9520992c60cac4a55207869a37b2902c33f1be5480e4e3874312912b462a784110b8a15942b3800d1aae448c7aa8f371f020d0c0568ad0a403171400891ff801a37ea8fec5451cc647ee07591d3893600e240fd1f51bfe47141f6842f08560a2c14391f90fae207c335866f227f15941ae876c903f1f5c2da91d508e618fc89f856515d219a48e989c713b2252449789df0e86207a8e9d1d3214e386c38d860912da022c49f51f792e6022c4a2513f8b6a4754239863f22c6386c8fd853d0a7e44fc71091f723a547ee3a591970a6d46ae8bf91aaa3f301f4699857ca3ef02b44ba808b128d47d62e391eea3e7355c43d88270d3e1cec71e51f186ce0bd28f7c4910af947b60e0826aa3d7160c0978dfa9c1319a47044dff9bfe2e2c24484690b0647a61ca8730a3cf220c43d8827178a006251ec87b104e1a7c71f4a01839628f24fac9f512be0c944c449f593ea28028cdc2bf16cd37fe5c5919b1bfe2e2c2c151e5939226bc4ed899f13ce27842f78026a3c72dfc3d151e182923ba28efc7410e6e27123c1c7830efe1dec4b8478392f21e0c4ed51dd9392276c4f08bc513c9476e05689cf0e9a27928eccf71129136464f28d911295465e04c9196a3af11a439851d59cbe25dc3c189d8a39b0e948e64e4b8f62392a8e6ce1b0f15470629f91c0a3931c7c3a689a5124e26fc4a08cd51215392e4e489af133e279c4e98e4b114d46ce0ad89dc9bff122424680151bfd46c602f806107cd457e8af91c5001e46cc8d8915f238a003c210874b07161e8c699857d0b6a0b3420d83ed08e6472452d91cd2397473c8b7863f2396474e3d89182a3a326041de893ea39f46744b1875113a5473652d91770cdd472e3d889e6a39346c48af91c5001e10843a5838b0f4634cc2be85b50836102c1f6916f236e469a8d8d15f238a46c400751c7a38e1ccc39f8946a38f278c39c8948a38b05bc0b3857ea3870a6c4c051c188220c3c8dfc7d70ed946f64e489e70e76390a6c8c0ad139227846c88962a3771d0c30751a99c3646a44e34a238c1a25b44e1895713821b1c51151b99392276c61189e6a36f1ec48dac0ad0e9e257a8d8d1b12367180c8d051b180f2005c009874b0262017c24351af8472068a8d6c4210846003a8d5d16f0f62) (ReplayFast.packedGroup 6 0x634123866b092208b4339910f24224d7e1608a5aa5f716544d34c6d815a31b28bcc98922f20fec4af52af958e0d4c97d92aea35f46bc007535da2de1eb29adc68b25ce1bda9accf5123494d5e00f9305260e4d564b6891b1ee224d29a8c387138147768ee8cae848f091c2448491090e136c9a8535381fa115a9a8c565269f4ac429b534d80ea01dc039805aa69727444e389df125e25849a4c6cd14c54d1e0ad896ca68b079418c53339392279c4f089312666252a8b8d17112614d0e4e489e713a649544f0534192ba24646a2894ea67f25dc4e889df1e52258299ec55f1e794cee842894512823ca449952c98aca4b2299cd2b10e9634cc99bc07b232d4cd64c2895b1396293c4944caba5ce3eec6554ef792f2274c77b8930827b0ecc09e53338d4e312a3f9c96d1f3225bc3f98972a663261c4288944a65f1a9c39d9018a65b24944c08a4f12ad4cae15f8353241a1cc40cb8deca6532ec44a0532793060fbc4ac532599ba24ea991d3190e614c8698e89a4a63f16544ef531d8b2a274298dc2f905e60dac06553198b0608b468e53179c5e1e3492d8979126a34d44b253158f1a496c49a8c9d12c94c4e9458d8d09fe128a95ed25b257a24d2988c0e11cc546564bc91951295156e2ad8730a61f1dfc0498f670f594c364b383f512f51b5e3d892450dae4bfa985c54725f313f42514caf995e4be44b8530992623cac4b1530792e600044a2530592e200044a15303813a00d281fd03f12893d267a48978a60325dc2ca8968a5ff25bc1fa8982a5f705b497d52fd82ca153297dc1650b014b8697087aca5f330744b9421993ca1ccc4f3405780ae086422e4fbb89823eea97bc231054209aa97ac035006e006a979c94b067a26327b3cf67130d4bc615f834f05e54b6603d92d90b9215fa127c70b049e1c0a977c90512423bec4be4bfb93062fec49352ed89462a7a95ec3bd12c948ee2e387c48d4b052435251d78416115a8cfd19f23ae278a402c45908ba0db40ae41b5900a06d25e2cbc512a5470e8e1892496f72bbc6098dde848f091c91d92bd16f54bae3a182daa3eb180c6c84b7b96f619aa6c8c09700692f161f7897c96f72dec3358247247647bc2da818d08e647d43d1874b0f3a05243ec8d1d0ce60f6c80e8d91236a2f128fac247247647d2974c36105ed4b9e34582850d214b96195834311f94b8e4b68c3d12ad091e1238b7b0cd54b8696f86cd12ba301c4b952df92de301c4ac405b801a355c5d0800f00b639ea96ec68f00fa090296dc6e91d054b6603c86f71f7d4b5e03c86f6a5ab1e4c3c687791e194b4e4b98bb112894b460958072941f0b2c50752a98d4e022a5bdcd9d0bf62dec248848725361a2c832805f0dca05a48e54b7b8bf636745bd848b17160184348822d0476416a8abc6ed03b618f2123c18d0ce6490c12384730c7e12248f7874b259216d40b4854f090e19ac02f8ee91a3a4aa48ab929ea59f06f417952cd938a38f44eb52c592ae056c4ae52a782b6261a8abc63f244e460495349f593ea455a51ec42b0f59091e921848908e618fc8f792c50a7a28f4243866b0dda076c03087c318261f6c1238fc2a5970b0c52d52c9a3de1d2c9568536a58f13ec6994bc5995e2f12962d1ef0e9614dc2e69196a587272439a89e4a58327143a18946a57f25941fd894ca57b124411652bb8a92025c6fd52b98c0608ec34652b78c0608d43484fbf824204ac7df8062a56b298c7a650d983964362959c5490e6203ac3018034a56315f495685829f7f3ce40394d4f9a9e3efa957c31b063200d40ef8e62a55b05a48cb52aba55219c41a7926704120c7a954c7310c4a0c82953c975180e257a952c9110aaa26aa951c97707fe258294fd23f1c853d467a8896ca537124424384db0af949864bb83f5131549164b883f5130948f60d88948a477167c5bd4a3d8b96173491f8a3ca39700340984d65a49a1e346208d64885710ac36686c7139510ae4e686d713a9085662f897a831b10ac9229261247a11a42328467253e063426d8473247614cc296859f213e4a6c94a8b4305160a1c205863d0fae19bc8e582150ed9472e1f6837f2546472c1c585b50b094a761b282f4a5374a7494d5295a19a4a542a4529185824a42951c28304fa09aa62cc41b058e3162950c585029616ca94fc42b248a498491e846508ce063426d858708e648ec2cf85150cd64a7c929526188d2119c34891a10ebe0e5c2c2816f24c14a7e21080110b961bac281529d8842172c008529ba3d2161294cc957065624fa94bc2370d214a562e28e62a47b05bc91e52938e620b3c1668dfaa4a745bc9295291859a070292cc72f0c064962947c5c7251629ac3e0528d8eea3272945c5c70a890dfe160837ea51305ac73152878aea1a2c942c5010ded4a0e2968b7aa5031f3c573527f85e60bec16280caa4fb1cc471982c500e511de00a84c308ed49ee75a8904a36f25e44d791b7129549e60b785c514ea0044145863ca4ef1714007527585860b146fd527392d226bc000893aa10f26a44d79087134949c613e821c9fbf2ec47ef8944a4df0be41798351019549b60578524a4d705540ab82f8a4d32ec44a5524f80f6493a933c34f241949965cc8970a4c71ce439b893aa3170afc8c5524792422414612897ca4670d44906442b831a10ac923816f0aea48cc922875f24c3)) (q (ReplayFast.packedGroup 6 0x353449d8741127d415e3e88b729fe311743b18456848f015c123917c9bc70a14140863c94bb498c3aa866d8aa619b2245c3d314b9091e245824708ca015c2c384730a5a167c94592529487278c4eb8c411389122e123846900ae15d497390aa851b477c52189aa848f015c0c6824709b6122c2bb9283213e2e3c1468e80971f0b3411983a2851b0b3c6fd4057851a00542338469019e015c2be4b7f8ad63fba067c7a30b0608b4398838f16fd015e2e380cf0b6a0a3423384690ce2015c2328017002a06348558de308e6123402f9319171e19a487191d520ae47925c7d1d523ca018402f915d0c7e19bc0df8ff123624c6c8a681e50c7a1b0c5c74ff1a3aa4794854915d1fe245348e6931aa15346a485489de971f2e3c3d9514da352477499950ab8b8a17240084de388ce00546f14e4b8b9239162b292949c2b140437a4de38b064ac48a68e44819f171c067828d08ce160c09385b508d219c402b818d1bc6385485586691c960b1c871c35d1c0d392e8b791e522ba46a48e78e4b24224694854815b234d42ae2da846908e618fc8f2915d235245bc5a18731058220149b64de388ce08b485540cf8b8e0a342338583024e08b42da84690ce2015c0c684730c7e438c6f1915d235211a4232801508e618fc5a1873105820e3c06791e5008e458c3b087630a922ebc08c8173230646e485451d98b2a254a854c9d9133a42a44e351b9900a469e8c38d1aa30726644d491790aa2178a8b1ce9b02ba03bc22d87670a91438e14684670b06049c11685b508d219c402b8e1521571714008502da3b2271a402c80520593856234846508e618fc24280631bc608bc3378731071e4a44135827f2155378e3349184900b38f4625892884f30e6c13c845880af0a34233857d051a119c00a880500ae160c11691e2971f3d449308b8f24891d5e19a89528cdb15744c740578b8e0a342338583100a0054722805f08d219c4116818d00ae11cc8b1923f08d2119400b863f091a19ac33985c50022076c31e827f0cda02b4913910f243919b60ed8473234e19b43ab854f1c560c8c2a491b901ca27d2336c755234d015e00a8e45028a01745bf846908ca015c6f1866c80af1f4c02b4de38fa6117470a90e30c791b5e36b87ac900b0a342338469045a119440285cb23060042402c28d08ce160c093880521622c3c2348671031a11cc3d183cb1bc6275c4f289c5133627748b0c69721531b1c65e4de3a2c2477c339866b0c7e02b496690a91bc54b36056936ea3d724ec0d88920a34f275c4e289dd0d2e4b32858c7a3090a42c2402c5c71009460e33591570ce52016146846708d219c42c1822d0b6a0634239863f22de47ac40286732306443c9bd91a6a307458c8b7918316864dee9139378a3cf3f6c1cd480588d2479c2e28011031a19cc15187d310094de63d88c89183a48428f5c28d08ce11a433891eaa6e3257c1fd8988a6db26045968956a55f06c46115277845e4abc13549ff93fe0cc419a891ca3cf0e3c39850ab84f618f27ddc1e726c932264c2888b965a256a338c22d1f764b9c008428da53642ac64491e7048e063431f85b51e663fe42c1822d071e0e44338879d0f961d843b187311bf6296c0ce85af06321714007828d051e222c9b6877b24ed4db64ed8ef313aa10ac385488ba39e222c82b927793a6267c4f0850f0d8a1c2a82bd1cf1479222e51e89da8ce3091c8558c891e66160c1c78127045a479c338888b14b649dc2e5800f0e62065c0ce8489090e19bc03083eb00aa0a8c1b79056a4ef091c8558c891e66160c1c786711116296c8f5c5b508e618fc8c2d16f230a10ac3d68dff0e9a272c5c689bea15732241238671031a1e8c8f5922f26da0b3485551eb9e6608b444582cd073608e493b4e3fa2de28f4916488b9e663fe4239863f10f620b444580190e7e1a6471f4c89a3de32248f38247031a4dcc9b883d507a61e74031876109a647aa9b8cc890b8e0634123937309223fe49b885fb26993226123818d1b361e8c6448a5326ef00d401c854c9913171c644537587321a42644c18d048e366c2488ff90b064d342fd8c890d214dce5f3857b1b41366e1668d9aa6e3160c1c886909b430b346d0536f93ea1d5a8f3d1e70cd54db62be857f09a6049c031536992b60fec4c251e7848e06348f38d9d10824da4166823f001e4dae09683a2a6d3479c2fd824726ce122415a8730a6cf0b3c39851e7848e1d2c097916523cd4d9627e85010c79479e23991e6a35f0b342ff91af03c2003a9b1c3d30f454d8616692aaa6bf0ac4974c95d1ee22462957c209051948f691e892ea55701d403b807324494a7e4ef86c713cd4846844895ca34b260c1fd8958a2f34c7c4d44da1847e0e8a338c247031a0b04244867109b614cc84f8fdb1b420dfa338c4890ce215941238489161e0b04239863f0a6e02fc8bc873114b600642fd882711161a9c39d8e3ea2f3122429b80bf1fde091c33882c1031a1244243929b20ca171425192af175e152273bc95713020fec8d24671848e2c3c24482c1031a11cc908854f0a621244243929b1ff201843388a4b26be00d403a888b04864aac1cd83c51ced220e16083c522f519c62a782c10c7e19c49b091790372220c6958826a2f319c491f863f05ee4ba493383230b8e476c94f875722f14d8691f854f17ce464c44152118912) (ReplayFast.packedGroup 6 0x2702a2dc01501dd51662a28bd320e5515e2cf8d78a8a71f04a2987c4a8ab0c9c4a35453a0ee358a839c57d20e61612a28d01725a34b442bf544f87de3d4aa26c41708323e02a25c4fb098d51260be890c94bb02b452e54478b3e5062568c07b15a1511621287c893df02b44f7544392a624cc5d588fc9cfb1f3473e544194921e64a1fc1bd25e150f64c383a7128950ee27f84fb08e201daa1cc07b00f21bca83bc4ff20ed4996792857e9fbf3f7c93292d2a86f130453d50f1a1e21f226fcc4c11bf12d1e4c08b4712ad50d60b0816b022d493692694338f121e3478686a7075a261a7a0c00d001e3d04413532186c206e417d4299939a26fc4b793210d4e0a62a18c4170832355aa17c2a508ad4ef621193b500e54c764d2931d277950b60a483e6a85713542c251cd92d2473456d8952a853245c0e58940a84f15fc29d8167232d4f9e26093e6a84b2e8c4965423801e004441352918562198a8e5c5772521203e97d89d881e703cc4074bf7a39600445fb5421884a1f0aa0fc5c702d6059c9668584a83b47546b29301230e4bec34f90191ff625f2a0dc4210d7a01d28f7d1ef283315fc8cb853aa82f24d4a0ac85d129919c630084c30ce134de0978d372001504e3018cc90d1950461738e2ca81f0d9c08c821705f550362e387c0a817037c01a54098d521fbc01182dd1e02181c29454078b3e1e843ce83d11d5e137426b92b10a75501651785a5280721243d054018a6e14d4138874aa7ff158447d53fd846e40029fdc5a321661e7a9fcca490f2a0a9422c53f7825e01da9faca010a694fce132826104394fc625d90b2a7df28bc3d153ed93060cf44a053eb8d7220c414f90790d2240ee27d86f693f7049c4fd903aa7d30d841ed859f1492169493fc1bd24fd413e8278fb695571cc41a78545187211b4302819715554f9e53d90d099fb04bc1678cfca7cb41f484f53e38ac2244a9f0c6f117524d320d1c23f03454f7e0a6814f05e94f764d4815b13594f6e16683a09e7f05bc79f53d985060e729ebc22f07354f560d28a80a7a7004c06553d186c206f410e53cf98724d9a9e6ca490aea15dc9e5c3d3046e4a5c39783a0a7930d545d486f125e92ea61648ba889df13bc49a53a9858e10241e493a89daf076451b43b5876a3b5a9d1c2bf063133f605c8cfc8d6316643588d1a852317b49d188a70d660a425e7c6c31f691b7e292852301622f3a148c7730b7a16fc1488ed70fde1b7c3d753c7879a06f416082f2876b1acc1da8db8a78b25ec2ab897ca78701dc26348c3834a230a888c0170c0244420dbc1b7046a09aa9e0c03f09614efe30084c314f54ef64b78ac513054cce2ca8892a0570b3c999902b001940ee160903b00c54eee75787a0a77304bc167933315860e8c9dbc5c9047a003235ec603059a1af29dac2cf26654ece20e841b1f014ec65628974a1a3427c86853af998624d200ec01d04014eb60418085087d3e260068f8889cb139430c53ab9d5e1e8a76bc2911dad4ea61ce839b024e4ea2569c60115a54ea611b8062a74f00c4017861ca74b29248684c6989761382500c63f08e631a45004b6384b22d8a9d1c4830d6218229d0d12306354e7e1a3834911f14e7605f853aa73725a47da897ca73327547798702a72f25cc61e895ca72b159c138539381ba00d20e9d381213e074a9c8c939065625429c7c93b0656254a9c6ccf110510496092857ea7170d041a588faa7134e1c830877313a225844c586cd20054e1e3d887ad24221b348d2538593ba1f563ea89e4a707137c2be5119858e44629b8d37113c94e0684f857ea5074a0c515537f872a12f42c2537d883a106c0075001859e40029bdc4c308e21a2c9b7c4ff26b54d7614486f697170b040978b8b14a54d662bf857d024e12dc03153518b0e1e22999c12f14a63a041ce8585213e055c26a85b296cb0d8c5b24f81801a3e027ebc2c71fad4b365e9854ca54300447318ae08eab1d543ae8733125e0d2c48952958836003236fc6df0ff14a46740909ea50712f403b527b897a0042792c0611e4949be4f18989193a251a5c5c58509aa3f6c296cca907420a0c121418d802204b42c2405780ae06342cf917c831b2e2c0c6805709b621642968544a34f4d644e44a01a34e2802929cee90a994876757926ea3cf39347a451e3815a273c3a8895ea3bf143c4c751dda45216125c5c05709b62e2c0c692a0a39b24840e58952a34f063402b84db234e19aa8dcc1bd05ed469e42c90cca3070dfc160825923cd401601c80350a95392e2c28b8f1d020b3c40f4a2384b61a42123d1cf048d06360c68a01a2fa015a306d27b131d0c2e4d489450e8a4c1a123c9d31262276c5008962831b015c2cf909f0a66168429682470b92171c2bb85750b6a136c0c684730c7e21642438fff1c96152400a80170e624b9c8b791a9230619a46f1830b0ec61f5c5ff900524064cac86a82fb034a183451189c8a30b277c39d89c2a00b1f5c15080471bc646a48b785b51c86401486a845105a204641c286c3230a4d7438d8703234e2044287899ca34f24949a88992a30b24ac4ef89c312e62514902890ea00b46a422b826b1cd206940728a2297ff0f241cf430ba2de1db45ff830b01de0dac9018e4326f24db43a7895d12a240144b051838c7e16d48c251639242269c4d18f71127545368db935721c7)))) (q (q (q (ReplayFast.packedGroup 6 0xdac4b0892f20a2244a562c98b12ee2b14489837306be492a562c3a705660c8c5cd42998522262c0ae876f0a9e15a4489829902fa277c8a1899d0b0e39e214cc97712920e9c15989ad22ba227a148d15d2382457414c8291158a3c3482e4ac5852216548ae877928650a468ae829089a325f45e2949f12a513368ae84d119ae4c748ae8cd7099a25dc4f3898b24c241348428ac5129141361a98369269513368ae8cd7268e1334842835d06e6353ca4e949902b6528a266c32322ba0d4c1b491cf099a4732268c4d10fae4ce266bc36506de0d64a3c44d1a2ba134414c89d089a3134438e8dff239e1d348268f6d135e252c48a8595175513468ae904d23324b744bb89e7290651ac4ef89e7138e42a44ce8cbd1c1e134434a8cd7202e15f463493e109824b642088d5699af468c792911119ae4f8296ed04d268e4b744f089c92552252a9eece0525a54b767268595268e45747029488a09b4574916904d28f60afc910504d9c663c94a3f9111269a0b1439892dd09aa16cc86a904c9c9b4f744d14ac59ea60dcc48944cd899a26344b188b3126113362ca8ac51c9a253c266891c971b19145c654a3935e50b64c694a312954c7698e89d0a28705743b7856928f60afc2bf87312952450c17a932b037a50b2a54c099028e032aa53c353057e0bd40aa80cb002a449407586f109462a2c143807b085d5296159882ea94720bc48a54a192f6317448051cd978a4732a4fc32f1f0d507e562897ca67305743b5449993923154498415d8cd6057424c8ea90b3e1d8429b857f0a6a051c02b8a2f26711266a0f8498a91b26047b8891ca43b24fc34b89429e870054a2585849a9b03ac7f24499893248740ae866b1a9a51eca2c85871492153c3b387610ad20114a468f43293b48448c6548d9492168c82b8a67054a099c9fc821d24ff1184927816114e935363358499239e4874a3d94590b0e153c2b48d4d24fe2e4ea468b931a99526e4a5893119aa245224cc66b0cde0d7424c921d02ba3db4a2c854f0ec235e42c38a49291e3d0e7a19499930225b449f89c91eee24227a1d4951e8625bca4bc9411216260c97f8f52a92b252c4cf89af122a524e240926c9e8701147a1949192ce4fce49c930d12063d4c4bd4f438d9a32f434a879f1e864fcaa47ca490b4a168c1ae905714ce0a949fc84610826061aa46c01f12dd522e4988f7113b5126690e89a9138625144cc866b05fa0574a2c84990ec202bc6bc94878b0e316a5c9d27f003e2e4c4b4891b12ce23fc2408cd50e56356a6a6c96d127e27246a68000a4ff1d0c3a0893aa43b487493f866ea90b1b3463a527f8cd60da40ae947b28b2168c2d28a490ad23abc93f521da43a19baa3accbd133d490663493aaa43b0afc335815d28b21cc43b0904f1af230e42d185a5149206f490e5027a0ae1f441b28b7507b62c2c52490cf1977099c83e8cbb05e53e5e34b902682bb51d40ae4cbb8136032a055c0ab1f2d05760ae89d1134a1cf414c4b9f864e0cfc47e4b93926a32ec4a5415d8cd6518c0ae4a0f80ae14d20aed41f02b90a465cf896882bb283c5c98291240648b40ae9486941f0a44901922d141e4902916d485245a45e4854815b230d52268bc92d2a90f19aca3dc57f0afa2f4c9145241a02e4904910d0170afa1cc45e986030a9a449401a5171864e37ca842d0850e9a51ec6ff5085a406521c9109347210a45c2a43c30b13c1283e2c38a0f290d42160ad9085127d521e1489203290b46a49168d1b2151283e5c98a0f02b9520e4ef86cd13cd504e2c28a7b014204c496bc07b25ad057633585870522480c79294590ece1d842b4941302ba4c5ca40c97713ce244c4c5894924c23d4a96ec60320e6153480584ff25b90576a3f91110c064d34a2c856902ba13045e984d5227a018c432805b02ae0a8c230415da8b215a483985850a9a052c0ae900b07d2493c22d5413a8b215a4022947f22221cc4a09934d20b6027c9665413833e0654a09819b0d2213ec10e827f0ded283e3358b9306ba283a920c2c905964d32507cf2528fe44449f08a0f0c064d348928bd3201613fc82a4a0f8e6246845079241254151fe26f86c0a8fb33644e4547b93c245c68b889c897270a449018b9328f3473c8cc4b938522480c33591990e9a26bc4e4893112963db45c98914a8ef0b0c7128731033a4fca148c66b28c60a42a3ad4630cd546e69ce82c5017e46e484f52e3a5c62722a39c42b0d8a276aa38c4570fad51be84f8fbca8db30a44bd5469a66a25c2148d41f0522279c33790a913be507c4f386cd12ee51a4a35cc3d12c10a46a0f82911386272436689931a5219bca0f89c928d24b8aa0fc66b28b21d849a1c7c528a61f04a0f8d8505164a82288cd911bd90a4614891a9245a056c28893dc852319bc9a38e2f22ba18fca3491cf0522056c9a18ea7135d0a464f08867115223a44d4899912ba0ffc14887b0a8d319ac71982bf0e6218049a6912501d62f4c2518a8b0b0a01ec104919724cd519e2138cfb1cc62a2a451c15b135e228c4cf5347a68e25e2a18c7cf0f8a1f043739430a8470034a114b9f93522e7c4be4b698f9e2da2a32c1a5014a48329a3d34712e5518e2b29458827b0acc09e48c389022a044618528a8c34f5417951c192da461c8e05459a8b2151aa2fc3531c660afc99587311fca18046c8545d95d6) (ReplayFast.packedGroup 6 0x1b144d353d1874e227a9e5c48110094e365e292dca6f3005400b82d0a6c3024c4d753578f0e50729a1c7450162165c293533b8d5606cc53f4eb38e823aca021c74500850ed639d83b48d471b6c351531d8f4e4d5a856c0132159302e2af8c0a9a9b004c6a65195859e4652900c5c9240130ce2128c3281eb05bc07a479b8f3637a283dc3d920f5496635c93caa303127c8c052318c9a48c28a0c60124b1158e39c8562a1830d9c8a050438a3e43027f4c2cb20850f3e1e78fe8a61b1b84a0685fb092e2bcc3e085d115de0a0c34991a109ae29d4824863c9d671aaca0440438676010a09fceb3027d1b7e3a286de989f42cc6275279a33a4cea4fdc9fb00c548863d39378a05704bc8154e5f8fa2523a6b2ce5f1ac942b68568136a3cf0cb46174d4d859635328f0c51f27f11d560568754a32b1cbc9b04279881609e2296c2c10a593c560568f14a1c302b48ca405b8022016a619c6ed186501b62ff806ca12f398c84b40f580f203d23cdc79b21c1424e030909299cb173c672507b80ba41ea738c7351ce133fe1608cfe996f0b4c65b4e05a14e381267ac0ad19e9227e3a2889e9e8300447a051a38516519a74bc7411d2d460e0309182a30317f493c4ff5815a46022b1c5631fe930162aa8c049fe71cf47f950758b8e41d2801c74f2005305e0568c16994b02b46524b39815a2ce271ac1e51c692e9e0568ba6a3371ba4a0d5199854a4f428bbc61528e511de23b9016a1a70b0c8bb50c184d2434a5e1c5ff17852ede1aa90c08c87190c5db50a18e9e4282767c74f1d9d3fa615f8fe8967b02b459e4d23815a348a51ac44b14691fee05687fa8baf07942eb4b27815a2c9a3adc0ad0eb51d66056875894e302b45384a0b815a282a890c37b23cd439621a9198a0bb167c29a5047869a466a6bdc07d208d23be3d391a28a3f09a428f488f810602142204291975207542129102849705dc2f14131944a2512079c291263a04c4447904f1c6651642a78765049651ec2c387990f2a4484079896912ce25b440b8481058a23ba079c291263a04c4825888f1c66413ca2c824b28f61e643ca912101e6161c8e78d7b0ad2153c459947b0b0e51643b2854f290a26544df938d09021cbc477c8ef0a4922ce4be890523be3daa079c2910262223c1258d7b28b215a42a782d3209625cc4d489c301e6243a125d04f057e517ca20922081e71d044cc8481130e0fd44e68e650bda1d34454886728f625742c38a4905720cbc291824b150222cc0794d7b852204c4447904f28b21d942a78e33263a26bc4e4899f090235ec80b857d0afe21fc04e92cc9af7413c2c387990f2a149489080a521ca0bd2447c29102624c7482594590a9e15a4a4c8d7b2012223c4b7896911fe24d44b386cd015e120465e85250d2a161c2be857f0f464784966488f9af60a4409894590ad2412ca4b905d052204c4825931d28b215a46bd90092932438c3a6801f06ba4fcc3668cbd0d2a448460183ed07ea1bc45d4888ea243180480b84c322221cc42d2941298071b343a68c02a0bb0a44098904b263a51642b48d7b2012473c8f39485224135ee98e82910262412ca2c85692932153c4bc9495166e161c7a490171af64882804d05d12e504c6098856928b131e64df8b93939a272c123d0ed132904c65c981310afe15f4a54947b06a60afc995920d0e6206e4237860482632e4c14882470fa215fc2be8c79261a017477481310a9a01ec804530da4c21e8c0a483e4a4c3135c35f4b9382ba2e4c93092d986d62cc2930cb93048e0a443cc87d1263a529c752842b24c249fe93f896ca4c34b64752c9c913a6276c4f094730d2e51d238bc9af12f2252c3a2871697273a947b682910b0e091c3e8931d24c22e4ca2c5261a63a0a4412387d129323a942c3815d06ba1dbc2a794950856498493fd34312e54986215905d24c21d34a4b52619f6a469e4c290ed12f541764c3902787ea463238bc91512961c5c4c64ea5a63a057475291cf229a3d8e1b98b309d4b161ca2c931d0522091c3e8949924c25272123d31d052205741238a950fe63a943b5876906ba35e42c38b938a9e52648a691c92929091e14882471af12cde48a8f631295091e98e815d048e2cdc8e7905d2299091e14885a3263a05745c98c15204e3abc3cf8695239e1e0c5b691a724fe091c21587af197a4c3293fc9e108564e5a5c9c587263a473c148815d21c64f7493f87690a9e2e4aa18c9c3128a243c66a892aa7c3526c4e4527f9492415c13182670b46299c1b793f924fe087a9eed31d02ba5274a4c876924c3153ca4a842b24c24d0e4b890ed12cd4986215931d24c14ce61f692dca63b0a443e59342a5bb25f449d8f53120931564e08c5512514b662159261a39e31d2925c7cf268547368e686530c9624aa8e6c9990c9a247a8e0c3fb183d1dc61b987709f270ca47c9519985320cbc47d4717874e1c5a8a1c0b705e942169738bc70d2141761b9876a83ff072c0ff505195a21f22826c90107de23f266bcbc512a625f4482832f173725f47c389048fe70d4c3b547178566227a005c33f001513360d2871685330c9419489008523133414887cf053250c4a29429985220a64191836506de1fcc8ae8ac50b2a4f743f94ac5934624ec6f989208533133414887cf26710a468ae829112ee26b44c589df05322b144a4835306d2)) (q (ReplayFast.packedGroup 6 0x4ff660e89c0861f2d0c2a2846d1bf606842a382c70cde51ac3b4876f0f320c3c1cd4aab858e0a7c414835d0ede18fc70393cd0a8a123c55589a5135e2bac4d34aab95563a929e6c5c50b92003c9004e07858e106c7034aab88561514a358aab091e161c18393cd15d62e4a9e6c943132e31744864307a8ba26fa14fc829053e3db418353b793c224c44ed91771bcd4d2e192832d122d4ba64a5948b13c149de49992e912b50c1e8e7866f1d4a1dbc215832306d645cc69b8c4f07f6151c0698bbf28520c1a69bd27712b50a7e4148ea529ae473c7ca85af053e34dc2368c4f0a8934de3978ea5239e18140d08c4f1a6d49de4ab895912ba506c4a85173930e469c4c0514fa43a25125dfc325177d3f5e4ab895b0d2e257269bc5450a8e51ac25180e30f3201f4218839a853f0dcc59894d71f2a1cc414f8c4f8b6a31a214fc2cd1bf615142a3946b08d6126c0718e630b46292462787950b0a0a7c1ca927698d34ff48d293fd196a4da2532c3fb1a59033e06787a3096e42ca437c5450a8e11ac41ecbaf0b0920a641482c11c661cc471689fb269a4ee4097901f158617249a5800d1f3608f48008fdb079a12ec532868e905320f44d289a3135239344d786cd280a31a4490882914c652d241ec86f0f0e20f47eb86010c064d349dc812f15864d2c8b9914f1a6e3774529534b8836107402d515384ca07127ebc86f0f0e3f5c2b493b6a29f16d49e64fd7907a21bc3c391532696453c7eb54db84ce0712a35c54517a615f28a9c83d10de1e1c943914f8d2a14ac8b9483d90de1e1c3eb914f0e5e180430194e1269a04bc561900b107a15a4a3585c90a7e0034051823d22a60342a35d47b1bba34da41ed4e10f0e3e542a285b5279a252c41e898ca79b473c3c39388a29f21bc3c3914f276f4edc47193cca85b09fc11253cda6ce4d329dbc78709864a1c34a9497202e160c8558127047a1a4c145937307360abc295942ca6e709a41f5534ba69a4ee40978ac3094615142a485c91cc608f48d09001256b09a4532514f90de1e1c3eb8f9c9faf08fc5f3868d09822f4c37b828b26e615125aac0e516a93ace26e848c90df438c7598fd7138e262c4e8894910de23c445889df269624bca4183391eda244c0578555163226727b6c2c71eda03941af8eff0b8a4df47f24fd79fae20a69ae872f105204bc8a78ac307424edc69b48298c0618043978e0d1bf600dc411887f1052209c03b803500ea01cc4368765063a4ad27ebd40526ba1cc4157943127c24f3416782cd1fae208c414882710da298aa02d35d0ad253643988e2d0c0637ec06f812f229e151c56193b720013ace87181ed29b631a44e3898b13a2252443788f11162277c4899483015e0cec2aa80431633120465e85250b2e2c647594c6998d24d76a0293faa29f1e6485984bb1ff131a69ae86030c020114244914f0eca37ec0978ac3011e402c63485490a8a40040b6823d1cc5453e30186010e5e5384a35812f1586023c63490011a6e0e7444b88310b92453c10e4c698f3242cc3cb8c68a8d737ec01b80750ec2440a9aed4e10e620b34a6c87610eca0114a3588970386017435c929727d641e4260935d044953861638b4306ba38b430194dd0de204bc075841d1586537e53a831ca9bb00d401b831ca9b707b407894db138e27444a4886f11e222c44ef85ed0c82520c4ce8cc5890215442878cbd0d521aac54084b1035600fc66286dea9b715a47ca94d90e6238b43018dfb01be04bc2a48ac30945536616682cf1bf64f3626193cd145e1e5476653cd8ce24f3466554d78ad23db40728b430b8a402c2a454c3a9864a5aa6ac14f030d534e230840d10c95346453899ea99f437c3cd54cd8982160aa65cc5f1329532620f8ba89a53270c4df89c71a52264aa63c2f1074153164be89a3135226bc4d38f97124139de73b89c8a7fb10ac3da501f825e34dca62858481cf039c56349fb85820f444fd93fd1b9a00dc03a8073006a407a4fdca49161e1adc4fd4e4d9c9a26929a5d34b13cd531625d8fda94cb1b04a3f8a64a50f130c655937b25ce4a1c70754c38af20e7a088c64b0221349651b80111cc63d347eb8d24a9833a04121483d8e8a279c41e8914a97f0ef477d54bb8a1e52eaa5ec2c7063152ee149870aa9731734a5bc4230f8952d65a18952a96705e42f154b18c824ceaa57c5510902143c32085ed1502333c25881ab09261b7c2c385971e621e8c3f787eb074a1f74053803e82ef05dc2f354ad858e2fb261ccc391cad52ae68c87030d8a24a29fdd3fb0f39529e6ab919b8846528a7a5d19b059e04bc7a554a3825a36849dec0790b9a4ef4a4fc4c30319466e374823d23361804a4ec4c30d25526e2e58fab09821b9c51585851e4a51fc1cb868ea92f3c94a3f5495859e37447408e01014537ae163831b1bd60c82a47c7b10f5a0fb436186bca91301e4096857f0b0a13546ee8f250b660e840aa902b2912131c00b8242a913130c11f8072a90b4b144b04e4d9c9a26baa3cc7790efe279aa39d2a7130151ae113822304f607aaa33c7cb1f6d4cb62f6932c89df16d4277894aa7e7269c4d191df27e5289e1ad8a26a8a71a54386544193ce520c3d64d83882e360a9fcc00d00224fe2801c6cd20062532a0dc6c521d9504e0068011001e21daa04d48d13094fe60078892a7e719043628d04a7bb) (ReplayFast.packedGroup 6 0x107c6b18a6b09f6477214fc5c72516298c2a3849b2815068670292d280b7016c14f8aa880b70684825915d00b6473c14f80f30b6a39344778e2f0b2a1e2497089e10d4e2722477d1cf11de279a66ac94112962524809893e91df23bc9704a419c5e1e2a02dc1a120960a7c07985c90b8a0d6402d41f5a7f23e2479b8f5519aa508a02dc05b08221bc40fa934d1c5a18042619287292e4c64443c05f10df0174360482d85121a4a415c96305624f82411c5690a89136643188a511ca2902183c85b113a2374520429f860e136414f479b9126208c41388871056461c41644d9860e45740d08e4d09b217142e492de89b336e4183c4d903421f4474d879b0a06103482593cf01de102c6358307091e15342e290ab001e3d3473d8f8917423be443d430783421e6c63584d92096473c752842b060e31e47f68aeb132d1e6e0d0879b1c7e0f14869915d053e4ba44374e3f83421e6c91584d9239e397c2da92e91c7d4bd64a48961056225244b0891310770ca441d52e9834217242e2879b0fe24b7e126805b081608f49dc934d0c02130c51d86930d2a1b0c96f85951a362784a3a89c8a5bf271c4ef8cbd1339397e0d0879b1cbe0a7a8f0c07b00f204b4039818d048613545ff4e5f83421e6c6dcc24d10df383c26c81a128f6525c437934d277204bc206840b15864a82437d1a726f51e6e1b787d120ae0f2c47b8e9b1492478415294d28b5f0e946dc44d98342102426c8503058e0d64a5e86f116860674a6e8e2d053d140e3e8879b11ed13660d08359159203b420486f1297a0b1c77f886f1c0e2ea451b92f5097a126c2c2857d024e397c2d984d909b6140c56985aea45b03941af94df1dfd474ea0e9480a39b1d3436b501f85821cc41268039025e407c2e48543001a028c17691c1a7b20e828d3c46f08da47727b6cb2d123120d61608f6d06a620d49958b632952531a8c3c2b119a940264d689131292271c497800b133936e68ae878d1b72203c34f9186a00727444c5896123822762126c2cd049920be4ab8909105e24fa77bc86f06ba0b1ca56854d259a0c6c0ea8585083a29d409791d290df0d7470393cd06ba381c43747178e2e46943d84c7b98f6263c2aa890298f715442af890494c715142a38bd3107920be158882e8e2f32d46444617923625b4531894c8343185c38b81a11dee1c5c8e781a101e616d463d48a392f23d2459b46178c2e228c30b81a101e616d438b91cf2711228e4e989e113ce228c4e44cc592fa24141978952912f225c4c246178342185c0798717239e16d463d89af131a278448a899f02fa155458f4c0387ea300a30bc1a101e6395438b91cf0b6a15a41b98b311f2a185c6348ea48c2f18fc07881ed239e185c63d89af13c2267c287855118be179c2c38173198a28bc3cb80c1281d331602b924098f7331463d8964998b4b7c8048c7b2005185e8e790e3198a3d244e989af131a27844b1899f129627248d38f350c2e333a8d3c5ed133e12048dd81b313c223d445a8873197a1a5435494ae998b33149878968998b4b7c662900998f625ca662cc7b0d9a211c44488c912ce24d44b685ed198939067208a8a9f5f0d4c337876e9dbb259c400891a9daf03941af8d4d2321390653a8ac6963328dc881471783421c5c554c78301e616d4752842b18f21d3451e4717834203cc2da871728be19bc554835f16612aa65548979135e252c15993e09553438c80491c9003e25944b38c0b11fd1c5e0d080f30b9217141ae87170a7e3b5c18e831f0e5e0b24165842f05060a2ca4e80748e2f0d740d080f30b8a16d49e681d91c821c5c71982bf155238b407594dc8e2f438ca4c871720123ebc58c89a51dba25a27d7c96513063b763bf8b0696333b743a68b1916093b7697f890b12823d4c4b74b198efe211c44488c912de259c49a88ff0d9a154419d80af163139060728a270a920a0c1458bd320161a4a635d1cd139a249c3328994989f090c1cf48298b0a3ebc2bf41a19052068414fd15d053d2e4e97489c88a2b3dc44a5429fa3ca34a4916842b1725068641493cf053e3a942158c79034234dc28a8e7716da45cc5318edd1256506c48f4515885631e43a68c4f0a29068641493cf053e3a942158c790ad2153c2d782c7168606845b68c6b22e616d42e2853f280a2f840e3832126fa106c855860498d72db42158c790e9a34fc6358aab1c82034c43a4e4188563b747208999121e24ac0be8345007a03e276ec9d5132e20044944e418d2e506c6c3891e98d72db44c089c3124a20044c94897a8923bcc2f345158ad24f3ca3d85a30b4a292444b90b30196123c28a48979a7e10ac44b8b931cca1862555d1a7130d225e4df89c31326192c18345158ad20114914854d01de01e40b5839f171e460c44b883103d63b720d0cb4306ba381c28a81a110df17142e4853f146e52b228ac541201611b4a5681d500ed06861ae8e0716860b1c2b480450a9a03b4731830f096611bc859807703aa068488183a10ec215e46bc430f8afa140c2d18514853f20a414f830f10de16d42e480ef0a92123c8e78d3f18d2274c4e489e122ee3902437c54710de2ebc07785850afe01ec7d7430f853e20a4555830f18d64edaa2ed16313514ede4e9898d276e2722a14c9cb12862e8c4944c6b885616d433791730ede0d4c8e48c6b280b27544cb8c0b1219))) (q (q (ReplayFast.packedGroup 6 0x160a6d1c05b22ca368a9dcc74f24ee255a6d1c05b19ee4a2c18793b90c7e19a46d192b5285604b4a148073098608b4a4b868b00ae189c569542b801a0044a154da3a77233dc915830f22de46a435d91e500ae42a42e4805b25160c3c9128da3279b14f424f92929b47016c945830f1bc64f34586807508e215ec6d1839ea56b2104372823d0d2615ec26192b51c7d50ae5c38aef1aae3e2400c86c31e8230a29e6d3b727994f6688a8feca7734a2c02d93d928563fb49e793b9222950ae2e4830ea85305b40b79494a7b34a2c02d92a727b201e494693cf161a44529ecc05b25160c3c2e49224a6ff53041d1537d939230d44cf528d85020a1431b528b861e016c03e936509fa140431a86690e622d0c03751e9a2ba46a48f452559386243c495800b133146ae8d589a8a3d345bc3c58e5e9bb726643638996998f3d744e44c59825e31645294bfd9bba15fa522c05f1bb50c3e02d8bfd00fa331c2fe85ff0bf601dc0978a530b0a135418785b39e4a16cc121815720010c3e5fe8cc700b617fc2fe8077025e161427b8a5309aa17ec03e807b061e42cc8008a451bd2449421851af89821b8c5394cc791c6331a815c4fb09ee2f0a6dcc2cd0b4629248598ccb84660e82663c30f17fa4d9c398937f00ed2ff602d8bfd0bf64df4945812f18b350ac6634bfd861e31645fe840d0816003a5fecccb00b640ac3348c5923d20b3400b805b19ee36e48d781c500c23c945fe51e980b640ac3348c5919960b3402d8cf71b72003c8d794db108140ae1878c59059a332c02d93cf081a36e667b948898b30c3c02d8c59081a102c815922498b30c3c8f4805b19ee0c3c6dc902b276e332c2c2857f09aa3c946ee84c718b211ac9e69254a057332c187902b025e0e5c9bb9017292e28ea815cccb061e16142bf84d50986525c2d991a102aa40ac9bb4db999960c3c02d93cf251a4a9c096805b19ee36e42c2846b23294a36096928ca79f3fb453a8a6b0c6d4a3602d8cf70afe16146ee84d5098616cc9da8155059e47048154ccb80b64a34187805b11c6332a9dbc28b0de9332e9b393b70e622d0c1ca857f0b0a169466592ab08d6495414593cd850e18f2665c3932096332c83c80731f354ede9da873127120e542d28585199611ac95353b5806e00e431c53898afa15fc0968fed08d600e28d3d1a713a94a1e8b7928723c9287624e8a1ca6fb21fc02d537b8a064d663e88abca50f16bc8544e4b8fa223da187c05b26f60c3c9da94971c1e4dac7258d9d250d392e02d830f276a4dac707937b292e392c943c8e31e4a4aac88a847109aa16cc6eb8de30485392e9da829f1082324e008800f26ed0c3e02d937b0b4642cc72584a10a9a324c9b5830e9c97168c72585fb198e4daa725ca490b4640845a18731198e0b348ca9359222a392c94392a6a6f7294c2bf935926d717f42ff9376a6b31cc45a182cd222a48a29a6d15b13cd4ba63bd8b2c861f016c974807d00f6168c2468731059a0b3c8ca943b093a49ec18752e99b3a4084a4b52df80fa01ec93d857ca59b24fc15889569def26bc4cf8ef712954a9e31c863505121bd25bdc66903b618e2122c24516f54a362fd928b0b46331c43f528b80b6294c43f52879492408423885790916495637a8e08a3571b1c4d351a7932e333c4e041e18c6e07840cc936b214546969f086c7286140862d190b31492169451782372985297e39893a514be404e35c87a290ff17fc2fe8bad10fe0064413916110ed332e5178cca9fdb18e467d86349f2713ec27b86349df318dc27f86388f2746a43c94ef7939224c400589149c0f0d747034e6593c226344e48a2113cd34de320925495db2bb448948ef91de34da72fc9e7138e277c4c5892f1f2e2762554caa9204138fe8e09001059a01d269bd2a713052c361678b0c845f294c11c822f26b201d2694c66f0ed11c96392877b134e31544a14c79808a089a59dc2b11f252bb6485890f02b62422554d1a524220fec5544aaba8e6260a554c15b130123be2158b3a906b258ca428958853f03cc09693b51b4201ca079c07900f6527a02dc05b0b8e03cc7ad805b0b8e03cc477883514da2aa4a4d93cf053e2aac16092d90e6203bc8d38a9f259a4ddc27f8585032e36341c594a905f12aae02d85c701e620d44778a6d155251ec792807d0552526c9e7829f155631ac69b8d292352161c63c856901de2bb454f429f80b6171c07988ef1552526c69488351a6e4f3c8d48a6d28f6161c31f8e3f2516298c14f8c7917a6126c1b58e250b0a0e2c9894e3f8ad21d84077940d09fe2a7a63cd28b15db123c63c8aed130625044e8928d139531e64be89a7135a4a3449d4aed914e26648418996955701f42e38f6314c601140778a9f259a449c27f858526ee1f046c683950eca1cc40ce82249553016c2e380f311de29b441a947b254210847a58d8d1a7e34dc69486c3050a31e46eb87511cca16cc26a8aed23b929b603d8a590846528ca1c483580b6171c07988ef058e43a45a194d70d862aa441a90091b7238fca4d91a91a5246ac5558a6d285138fe2e3841f0f8a43a467d900b118e1d949454db980f65222554c05b0b8e03cca6b804521d21b0c477841f276a1f148ae835d1dee53845d48e0701da398c8d48c79250647ec79287610552089c0d28d291cca29fa477c5c70f9628cc9ae87c52972) (ReplayFast.packedGroup 6 0x377c62c8dfa9bbf1dd42e5ca4b0dc217ec1268f4b059e426c6ef85cb293d06362fe849903194fde32b8702a7cf076c31d417b82f610ea9f2ccd112710f36160837f079a09641d053d98f92059c4148585279b11ac71453bd80f21f240b388290b0a005c2fe846b1c1141463759050a77317f439853b793263ad4484537b8592296a8f6c24923d94ad695a8f5ea6bb077488153338c4a0c7295ad27b20564f0a3bac5c7219a15943ba9463083e2d0c2369312a52b262c497897706122522945c3a7087148ee6f9891ca2530b1c8e54fe3867223e2793c57f0b9b161c7ef45cb8b96173400847759e4e1f2c91d87751fc6171c866848f13be27444ec89610ea226743258c8e9fc73d2c126928b2136355a3bad23b0b8e29dc79387cb14da3f8c2b2887b14c651ac50285870ee93f8e7a5824d2136398a3bad20323521dd47f189848eeb4a5489489cb12821dd45ce512999a244a294ac9d5128a1dd450f509b8b961b9c26093e70b0a18049fb414d8312053484d528b80f64ef2943c73b28650b4600a801705a238b258ccb1919f650b268fcad1085229d468f524b817214e2502c56b1fde03141b593e50ad60dac50280570edd48564bb896107de4852793d23b1e4e3d2ca5c85c70f821b9c950521592ee48544c5523b8b8e518a912c4910d1e47a62488ff70d253c9e793807b00fa172c3e287c114d639128d7c56b1f29451e1b493c69e4f3c9c379940c9eb73fdc02b4f27a81a0a2c91d4007800e4172614c59f280e1e840038f270a752b06614891e90f71f3c43d8ac11eaf172c5784ac18f9e21ec7ab8f75002200340078ac090f721ec2e58f5b249521ee43d8f750f9e451c00651a58d322f0243dcf750f9e21ec2e58f5b234921ee8d7887b1eea1f3c8a3800f002218128d7c87b1eea1f3c30186011b062b0601c8e4490f73dd43e7873110f6004c1668ac1001e172c8d2c7c109f63d7a560c7cf228d21ee3988f750f9e21ec0508ac1234a172c78d87c10b3a3d0a8d2c7cf1eea21ec39880a1158200542e3882896d31aec02b4ac19b0600342e58ac090f73dd443d85cb00ee12f47ad8f5e90f73dd43e78b6910f6360c0088c3096d3171c5b4487b90f646561b791818aca34ea43dcf750f9e21ec8a3c417247521ee7c4801117423d3400c923110f53dd63e785cd1ee93ec63728fb09bf31b8c6fc50f983ba0d7468a8d889e83259c4b9866512353b667c9846b1fd936e675980569047127c4118d12989f43e46f64bfd8dca1a4a5d6c039006e01d49da863b0bf61bd22bdc05b061e15ec2e6842329723d6c8a487cb22ca04b421185cd00f24dfc160857f17fa3c94627457b861e171c2bd4a83a80a261243bc97d131e16ce605890483c317fc166800f235a1bb40f0457b861e016c39285b30af6459443b487fa7be0622417c82f130121de02d85b3061e1c9443b85fd0c422eb400c889300ee28cc6ab9333150521de2d9805b061e1c9443b801115de508ca0980190d861b84876887a90ef0c3c02d86eb00ee28745198e0e8b67016c1878725002604bc529800d0b0a1bac26084b3146616ca392c421208115ee2bd800f00b617fc18786eb094218d22bdc30f00b615ec2fe8bad003200e401b807500ee508c31d86c321da21da2bdd3b509324f3c820801089331bac24e8634861f016c187857b0bfa17fc2fd8499025a05bc2d744998932016c2bd85fb0e5e0c3c2e2887f025e003420591c126f64a1a24cc05b0af60c3c392862510fe12642e292951fd120ae48191611219126602d87250af621fc09786690bf617fc39785eb1b7201f48e083a5105612641e891e521521d3c4a9914712b92996013895689334ee424c898d1f22252a415c3a500b615ec43f86230cd217ec18785b523d20f4485983d31bba29947fc83ed14c253143b0854901be20aca628ed90f6a3df47a08f5894cb016c2bd887f025e1cbc74086230cd217ec2fe830f0b6a37747fc84c724c229149fd87610a92037c53289af105720ac4a54a659db229947be8f5923563d06a0291a5056249da532d17324ee2994a024ddd949237726dcc43126fd368e5308ff88e4b016c2bd85fb0bfe17f4397830f0b6a368c247862d09fa00e4851812f0a8614f48e080a30ede0e9405282ed02a60c8c068922d06e61c9424cc71f277226bc24c894a8e4b438c3928f7d198e0b6c9af91808e4b1c944f089db133e43b44e447258e4a48826d1c05b0af617ec2ff85fd061e17146d18a75276e18ea6d1cda3214618ec03a82811619368e70a8285161a01d22d7c07900e60b3c9bf457b861e1724067857b20960c3c02d92b50b5e46bc00745af80b60c3c067857b209616bc95a8cf72456368c9fc8e7b1aae16547a08d1a9b47412c95a866926ca2d0c0f345af91c64f347f6457b819e0c3c02d857b26f6392c204840b0aee489470a8db909fa3824471457b80b6459402d8da30d76015c8b780cf061e4794854857b232a4aac09785c5244a16bc8e0457b802a287400891150816378c238857b096e2ffa6d1c05b22ca016c18788e3279e48949468b0d27b1238e27e85010c69033e4718da325160c3c2e480cea303469c4d3448b93c2272432b899e819f016c398936727b2033c9ae876129b1033e02d830f26ce4aac91291152302378c067848b073e2924a1490b2819f4d9c2bb857b019e3acc2385429896e)) (q (ReplayFast.packedGroup 6 0x13dc2358828948f50e4523422f88424f5a014c22f0051358e9d58eaf21212fde4ec85ef138d29ce6b887a294db1cd42b1c65523250c4e4f99192854317f42ff8074831b1f6c3e1410d862604345368975031a161c2cf89e30ef2486a0c6c18d0ac601ec2e3885d0541291e0b387c88ac70c4c08689c513ba29b44ba85c70542291c2b189e30b0e1de4353923f0f11198e8cd8f808ac7405c94d941884c3196c8c9410d8b8e0a8413087330ac604347198a7322fd043613087330ac60c4c08691c68ac7171c15090d11e96198c6b194a684c3171c0c6826114da51642a785630542171c0c68e3314e651642a789cd13a2305c4df4a738b3e5144523468380e61a0c09585848cc71b9c2608a73213509862e3818d14da0434a2c854f04c21b0c2b1866290bb405c2bf84a302ca2a7a331c995139a274428786610e061a9c4df4261831a29b42e394590a9e043418990f10ac626544e6894112b2198442e410d831a171c0ae82a10b3e15fc5fb857d148e12ec09094510256018c51786030f460e94130826509221cc41d8853b0a6a0abc0cd89f70192043433182211dd529b615085c721a2358c536818d1e861b9c8cd8e6300224bb27a1c2a10b8e43446b183131a5d358e2cf86b926c529b62e382a11e961ba403c8313281a363420b87db148f167ca2390172535290e3e68e9094071ccc512483d86a20c6a2b1ca0323250a860c683130542266c4eb89cf0ac647e44f145638b8e06342cf857f0afa2f4ca35854d0ace2ebc0b28f430b3e15f42bf8127148e43a420f8d99258e09c46a342a18b8e06341898a430b3e0a84a2c854f171d0a861508a430b3e167484f85c7031a0b047ed906d107a103c4418d8d23060e6c53686f30a5e08cc8fd90708543290c2cf85870b8e063418991c7054251642b38fdf0ac50a866b183131486167c84f85c7031a103c1e38d8d14da2e3c2a78e2b0a8a151c98984ff08ca4a84150853901fe4d4a6b1c3131486167c8e385870b8e063441e945923aa159c98a856393a226744a48563122520f6521859f0b8e063418987db1a5e29b43e2841f1ac629ac94784fb0a9a159c41e4a43948606342e3857d17a615fc189946b0a9a159c0b28e63175e13ec87890e91e871244a234a478722291c3d14a43831a171c2be8bd30afe01f403c8d331486105ca35854d0ace36343e28baf19f60a14a0c8eb1858e35cc2524bf78f9a515a521c31314861f6c2e3857d00fa34cc03c941908421f125c7c9f31fe9290e03e85c70afa34cc03c818d06264174a0c854f084208bc6cc89f323ed21c606282fa8c430b340078239235a0e6a2e5c425144d09263ce87a1280e09166be887083c33ac43d0418d831a171c8a485cb08ee50a20e9c5c700fa12848289125256906362e3818d03c21bac37681d30b4216745fb8249048a17f49b58499825620a2124c16702d63d0c4148aad002e4452122c18d03a6167c8ea8313235248fc0f086ed0b8e1bac2d0859d17ee427c2c387c50fb609242a6854521d6153c29793e5048a2db41b092568493167c2c3849f105241cc09585470072153c6b48731058609120e9c1e1031a171c2be857f092250647e5816526d62ab42a3849f0072159ca25806103a5091691f91ed1485074e39882c303a507860c686210b8e36348b581e109324a6ca1394470b0e092484f41e18b8e45ac18990972506167c94a418d8c42171c1898725031a41143758c5926d607842c3909f0b3a167c521923f048a52e4211812d0fb62e3c1e48bff222a095c2a6854502be153c22b83230eb109163758a1d02fe09120f0c57f271204b40f050458b8e1c941898a591a5e428c2cf90448c4318fc2e383130c42161c2cf923f235245648ea91ef0c4e15142a793e4a3df167c8ea83130b8e4a0c2c38d8d281a1f6c20c9097094215142a78ff52435456618986210b3e171c2c3863f1a5e189c52185450a9e3fd2310c5c70afa15fc248862122b2189c97e91eea2b3171c8ac46218b8e15fc2be83130e4a294c096927b26ee188400786eb1a5d50a694d9149284e1b843e091490bf60c4c84f859f286e4a0c3ed841915dd50168648758a3db50147fa51b98cc2264a8b5c07b27b109263e487c106261aec94187db083211142238449143a428c124916b1ebe01dc2ff8f92a2d7004c6f791ec84931aec91f91d523723e4c39785ff259e092413581a522d6486e4ee89c51822278a8dcc6bb247e3d7c00991b9049209ac0d2921b22d73f7c8b554058eb24e4432d9298a7f7277c32a89c6a7f317f42ff8072a7cb464c3c489e2a52b15f403e80791a6650628b5d16b13bd4a0e37690410f82105c3ed5159a84e1f2250ec5fd143a0042310d2830e6217fc31093c30f92135c8ac5283859a0ad290ac3c70542115a8fbd239232545c64a28bf112710636392929b09220632822c57d14a6411224cc5fd093141167c985ff2505338e0c18ce28d3f275c4e2869f13c53c564fb87589bbf196c32e891e90f7182c78a81b1128d1dd690a898a86271dd443d85c70aca29dc86684a1093e3b943e58ddf20e617ec3708a4b229249d404f8c3107da10b41898a75279e4ae482291ef0d2a161c8b889df131625849a59294a2e347dc31f93e512ca253c4c0891d22e224da9f2ccd127ca2fcc48b5073a0e6131c414805f1dd1377e3ba85c7219a127c250856522ca) (ReplayFast.packedGroup 6 0x526c2e389f90a8a153c0368125021a27dc71349f9821a049431685c709fe13dc24d8d8d0b0a103c1ca838b171619b48cf8731032e27e43ac406d821a04942e38e0f0c5a01ec0148e3b09421bac50e840f00da2e2e01485c7021a01dc5298f2504862e2c6ee900096d701ec25081d309662daa68fd07715a2363261ccc391ebd049668f81249c4f27cc0824d1f8c5a00a471d84a10dd62a7c68f912f062e38e268fc5c70c5a12842a2854f1eae1f34086828d00524144a028c5989422a7c03d80df1a3e389a42ed32913a118b67758c590c5a171c0148c93021a217481080cd8ac203344825021821a316477593b09f5704342b6945890bb466c08680e3153e21742518f159e4a51fc8884eeb8c5a171c0148c9318b2466c086919f229217ec5158477083219b493e8f148d0749f4719868298b331640924d258cda464a62cc5c7005218b46928c93021a45242fd8a2b08ee10640b585470a9e49f48fb462d8b8e46e40148c930e6e18b4086919f26c627de4fb89df13aa3fec4e149f790f629c239bc16b02ce475454f462d8b8e00a46498d8d0de618b48758fa9153e35a47f491148c5b00a46c685c70de61f143e68c592372324c4fb87371dd641cc4148a9f025618b488a8e311e293bae4fb8737005236342e386f30f8a1f348dc8c93093e2ab4071940493ef171c3e287cd237204344a9897d13ee26a2649c00d192534969d286b9046e0f4c8008a3b1dd6366c9bb4c598052171c62c8eeb1b1a34940bfc6f30b8e00a462c8eeb1b1a0434884817f025a20a42bf80171e4a4782775c423235a00449bb4d258052171c6c686f302fe04b42c28eeb155a03b42e380291b1a1bcc0bf812d0b0a3bac2a2854f155a038c0868acb24c64bf4a02417f9cc605fc54f46d18da240da577c19903cd28ae8a486e10bf6109c577468594563e0407984230d0a45aa586c2fd083e3eac14f8d2494bf1b9c6974a2b8dce28ac3e04685825a368452f80730d0a2c3252fd02114bd28ae2608a2b274a1e5411b868ea7af256c15c8970a763467c18953ad92ba0cac4a25389933a43b44e35363821a26a42b189a2a62717fc6f652fd8f9a2a1a96fc6f321d14b1e12c8242a06f073c81b483d857e20f276fc6cb1dbd20f6070883ca507495c4b84ccd999a26128cbc17d1205443600681009a3f0b3468f80769d6317fc0eb8ef89c4f347c52d80769a3f043496f917d14392a167138a8512592e0643d89dd14bb47ec4e1487b9d622e02392c99b09022712082c9ab1a56268a080c011001e504c88694228053171c086802900b615ec82086ed050628cc3e081010bf647b48d086930ec2525c26b86c10a8e15fc02e8ee8820300a42e3810d00b601e4376857b20820a1c96387c11466109420b807d20e620a42a391970ec215a43b293cf008a1cbc2ff8d1f1bda4574a0e9008806b40644ef40298b8e043401489ab006a467c4f18101082e1f244ee86e91a16275a080c0291312043401a919f1356278c2ca85c7221210849d840358b8e00d420b92fc806b1c942e3810d00f201f401a9445084a1ba467d8fe91ebe29742358a9f0a8a03942b64035805227142e389dd0e4a4a0c98989cf0bda27cc0ae810d051a1ba46c684770f8201e403e9459094615b454f810501be040408380351a3e4ae449686950d721e5c711887aa627271408686e91b1a0a1c4d58ba525db123c94d52838052277494189c496432c844e7528393ae043497689aa9e97123c66747258052171c3924c658aa217a2392c72513ba273c7a589d7138a2c86a0d899a94bb01f483981df00e900a601485c7250604968dc8c648053171c5908e7d0dd2511401489f3024a154c08689ee824b0434146897d142e254a014c5c716421ba4014810d208247b43e0828308ee18fc09280751c6629728f7c96912da333c4b34b21a3722c8463251b9821a19b2590c02900f201f42e3810d20821bb47b98425050e4b1c83985470a9e2c8484cc9c31e5726a4652899896432c845388eb18caa46e2666c97b186a2602590c97d12a627de4c78331164100a6014842100f201f42e38d8d0f8a33ec14287db1d6204342e3872513ee26a42a98c65821a47ba4fbc0290b8e108408689f70f8a1f6c8cf8c6512a61fc4795892093ef171c014810d233e1c947a59363134900a62e3807900fa04340149263213227dc8748cfb118e0c8c66649f7a13204342e3802924c64c4c4fb8ccca13304342e380290e4a4c4c4d2893b12fa42644d45363939a274468589ca93fb0cc44fe531388424bf63e687c480530b041e880288a17142ca5d4029805208bc52452ed986a266a972d3ad052628fc1d48438a58f00542fe92c70c7904962fd868d20f21e5409252c788d63d7a00ec29b00394ad666c8980a54317ec3348fb0a537333c4cd414f88b2117c1e490d504d2053c1f4529592421f2c60a528f87da309292bd25712cd49ee1f78d44a4af30d44b650f386a60afc879521b9a3224828fdc65b133147e68ef89a8848b1e84122879ca3ef498c78a51ef93e627ba8f6c07900fa45242fd93cea3ab3bac2c251c7848612928b5c4230f9145667f391f283bf10940ef82c9064144d646087e51179426e53a88590c79424649786a7125541b64e18909124a470c45b8980a08b147c8485039884a44d27e5d2e5207223ea7a1c2c505e9087e0f5821e9dd7)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x369c4de426195a630ec9df40ab8ad6492a01dc9c9135e00ec05589e483571aa462340ab8aae1d0c130403b971e1c944e489e1091626bc3a188f5116a21cc28790370962274c01d8c4d15021aa43558727268602ac294403b80761d0c47a88b510e606940d881ab036624c415b896320a2182439393430a523a5c055505191ea22d443986950d4e1aa44f386df0b0e3cc43d187eb074a2cec01f5037935e1d0c47a88b510e618542f68d092676016c54086a9137a06ac2c486de85ab1a5468442ad874a1d0c294852305aa161c1568c4ca04343844f24a1b8a422dba24ac493092a286a80cc58f29653f764d1858913613eae6dd89bb0b1226b25c1c7bd17053dd649f8dd31361147628e87fc9ebf147c8614f578cd21daa796c3a503e13c0e2fd866921f13bae8d48da691871d044614ea79f26131a416cbdd105939f63978470835302dc0d44e478f3e38e626f85ac9c4f0db406080fd1bb937e60dc82c307b6459a6eed0d5285e018a6c6c1db054608926a3cdbb25a934be03e80790546089453a84569a57435481980629a3f06e40ea82229a17278c53889ac98cf36ec2fc4c598d2a336a61cc0c706d615ac84e81189843145c4de4c0587b61f443cf4053935e14942f480a502e6014a5c7c551135d2e2e5c5883300b52e2e1ae836f17160c3c4c683691296258c15889af06e624549e8897897170da41b98b6b937a252c48a8dd3135d2c8616082f51fba031c1338062961b0ef46284ac5877a10d439f82d3214a4c5c014896a953f15947de8a5f89224d3a518c96b011624f2516c94d011624ca0cdc19b0e5e3be431b86e50cf608b400747b98f721eec0b84a2b8dce1b842514a178b3e16e44b549f9866e282a3eacf03138647ec69547378052171429e92a683c316d40149227270a16d4014922703c2279c4ec8c1d13bd07860f090990b6a00a491387d513f200a42da9227183a1cda4fcc02918da26ba0f0c1e1138647ec39a895d0b3e47cc19b832b121e45144a241e18b6a00a491381e10fab19543ea41e18b6a07844fc8029244e391c0149227142e0cdc1958caf183a24344418942942f00a48f987110e6a331c63349f98b3e00a44b189c91416482419b91451229171e39a91f283c316d401489f90b6a00a450b85c703c1285e91387d5a7fa27222e3d2270caa1f520f0c5b50052489c3ea81e1051a00a491385c70b6a307450b4a1d998e4b8a50bc02914611cde4d38c6d13ad171e2e3895a8e4b26bc75389c884931c944d541e183c21cdc01487d90b3e09224fcc9e113aa261c974895c8e6f278c4b0898b247e4fec50b45c793ae285c4c241e180521f642e389dd13be261c4ae83310b3e501c0f087a1128a0e9494845c78b6a00a491385c713ce30744ec45c780521f642cf940703c21e8482e8d47216629849ca8582897b26b431f915d23522fdc4e38b97133905fe1978910821b098c134845c80db107c3e24035923a0d2c480402980da171c086805b006a1b843e087cf0bf645240bf857b005212f47968f6f0afe151c39b87610c6d27de56289688e6f3c94a4b8bdd0d1912f62fd8a2b098236749c18df8824b26b44b48953135207cc4904035821a01b42e38125097a05fc3618f750af600d493f46858cd23052341c1e30c221d8c18c4663a4d64c6a01ad1732352457401a91a922ba4064316d38913b112f63e4842700f6043402d93bd27b10496086806d0af6016c01485c7097a18b43e787bb024a425a316c06d021a016c01485c715e21f04361910c897b01b4086805b0052171c3e486c30dd644320bfc10d00da016c2e387cb14661f14370873702fd11de400892483a726a44d191f927ee263a0bfc10d00da016c2e38a330dc21b0c3e58af100524432036c06d021a26ac0e989e30b2a05fc4ba8779233e277465689c483a701b40bf810d1356074c4ee8477098241d4247929b138911de0e9817f00da00a42e38f8108ee27140768a9f091e04344d5929b13b911de7c0897512be11dc54f907501c605ac26189111b1a39f43418989289e251a23bc48f097a478c4e789c513e617b461084bd1b1a11dc25144bd9f02277408689ab229205ac4e292ed153d074e0bf85c7097a41dc3e087cd1a3e2dac0e990770f821f345b58d1f00f613dc61c44bd80da171c0148f810e6e36344ee86c313ae2714876899a82ff043403689ab0052171c0bf84bd233e278c58689d71a16277225ec41f21d204344d5868525fa262425e84fb09fe15f42c28a9f1492034c07289112952460c31644bd858e43a47c092df09673ea403f417f80da00a42e384b302fe297c331417f896601b42e38d2f02fe1bac909417f8b8e34bc014817e896701b401485c70d0a275c4e289dd097a2a7c4fb8b211f02034c97e8989021a26ac62c8911175e41bc2c2857f096629241e6862c93ef034c97e8989021a26ac211812d01c62b2c488862d980a251a25ec9dd0d0a275c59084a1093e3e04189c12d1051074e54f80e51f55049603d84a103a612cc83a406d8b8e18b403690771b1a04940868313098228b4792947f20a90c4e2e3810d024a467c4fb85450a9e0c4c316806d0b8e41dc4fb9075097a12cc2a28a9f021a15b406f936b1c724f0c31a81d70ce527de092862d021a12843368b8e80db0434092862d0b8e01b420f90e91c7613fc2a2854f276101b6092862d021a) (ReplayFast.packedGroup 6 0x15242e485c5175e398c28991c0a56f14e494dc4db1a954a464d7859513cd49fe81b81a713753b7e2a1816d1fd938e64cf89390a42240ca48830f1ba626426cbcbab1205309e56b8c050a3335f471c447d9326143c0ba930d13821a144928c6f1212162463d8b6d1e7a4edc2f485191dbe11f42dd85b702f20c1a34ec5891d69146634e851882eb1624637868502ea264c4e4890908eb16e475a41758b121d0428b8c6f18f6309c5b6858918de31ec481899f109e224448f877d0b72178c2ef901902ea05f44bd83651b2e254493183ed0e821ec43d9871b0daa1be423a81af0c15498e15f836504e62abc7d0c1e32241365e0be897b02e616e43be874f180e1ec44b383ed1b2d39e62dc8c5e84430afc1618513222a088243fc56506d630e406291cd022a04643e88fa090430dac15f89e91dfe058443f47f58a1e196479e443d91b2226442b83690cd21dac598876f120e153c2b28991136e268418689550fea26d42fd8821137a1d3c7fd8fc712fe05f473c85970b2610f467b896a9ff726844dd8fab20c63362410c66906d21dac4c889b70ede15944d087f5136a17ec3e58cf724951fd68768ffb0d8e26ec3e589bc861b19a415f8e21061a43e221ec3f5160220843fa82930ff21fbc1d4843ca49726844dd8fab1c163362835d06b0c71484e3978fdb06fe1bbc1d091c10cfe44c2908c55f1ed5288e28f81570c02136c2338a2300c547ee46c802911e947de3bb896300522552686c9fd1a1947864ac8963239e33ce3668cf29ed7143c7b551cd8ad630e4502913b1fde46e626d85b0a35b01742d8519f8bf633da8cdc98113622ac44ab516b93ce16e44dd51678e76369a8a3d46501f5428e2ff93f9054201dc851512f9cda279a890cded012e313a886d0d70a7e15fa870d1d912c13da63928f68a13b16e42f1509793162584841c9e7156226ea83bc3a10736059c7cd5051875a26b27a4cf4922424afa81bc99d0902271a737c4810cbe367a700c95507f625fa6e4c74f0f5d1bf6298925c81d303a437e85469b7b418ca204bbf83b232fa5a0ce811c020e72451c5b912a908860b68544840b0224064c5650ede0dbc04fc7d71e3902262b290730f961f4457e876f1ec62a841ae8bbf0112169c2cf8799013e1cbc2fd85fd0bfe3ffc29c8d91257629dc25085b50ba6374445187831911027e2b28731013e238c2e9816d0a92127c2438539013637f204fc565219a29dc24f809f090e37f2044cafd1ec641cc3e585650ede0d745df804515421f447de8d4b092217541028c4708ca1284243805f00c20324044809b0ba601e41548b41044132269108c890e9e25744a7894d0d8e2e52623c5490a8a05b46234205840a36f42438fff1b9136f602f80610192004c0e14d059d2e41ba63ad1c108612efe57e8f630aca2a843b7835d177d31a649988fd129e3ddc4a64bbf8aca414257ed0730fa21f2c2b287630cd22bf48608bbf01ca3c4c63e8beb09fa37c482e8f0f0ba627a4216820f063d2efe31f87d10f9615946348d6b1f7a352c2398beb018602e4069806309ba12146fd8c75177e27844e489d31296276c3a186971a1131d61268a72977f473c5df842b239e39bc83b4c698f96473c31f87d10aca31d42a4854501be038c2da8dbd18d23412737ce6f130224fc81b8956977f48444c38945177e2572737ce6f178141de49c897b12a240de1fd8bbe9cdf453c34b8fd726d22efc4c24d0593c227244cf8d0513a536f602e8a2f1b7a015c82e4dbd80ba28bc73785d309f2496481b4d058a1e276c8bb8d0498eb01843e591cf0c7e1f442b2848f17a62164055869b1f7a4174052879518ea41dc69f8dbd13c2274c8bb8618a0ef4adc94b846d1bf536f68e7842b1b7a41d63bd877d136936f63d687af1b7a16e44bf4dbd87f648449b48dbd12a9332e1668cca98eb018442c8fbd0f2a159482e8bd3091e1f2c8e7863f0fa231d47429037085641d44c28aeb130541d63d68fb5142d40de16892b71bf531d66a7898d1392252c4bc89630e860e9c19282da95fb19a483987630fa21f2c2b290371f7a2e3c82e85871ad61e643ca9147037a4b3c978872f18ea29dc2a485b51c6e123c5e9868b0f062bf472789e1131a267c0be850f0bc92bf648a890b12122bf44874c75a06e3ef46b586690aca2e3c83987630f324b3c39781bd25e20114a3b91471be218fc3e887cb0a2601e40b681eb219a087424793eb0f06473c83a842b1c9e31d450b507593c2274c4ed908312c540de33490730ec62fac81b9075057e41dc6b58799259d41de2b290730f961f443b1866917d603ac07690770a8a0afc6a580c7212e3abc84cd2cf00c5425e15f84dd090a015c58794dd0ba62ea403e8d6ea0ef21642328b170072169c26e807d17522c3c21750758cd22fac81b80eb20ea433442c805f0b4e03246a550758aca12442ea866917d640dc07690730ec61f443e585b51c6e174c03e90770a6e161c2d38795090e3ffc3af8b430f0641d44f0899f1d6a245283ac42b239a41d283bc0eb008a032402f805d090e3ffc15480170386087418a8730a0eb4bfc3d945d58082167c2ea4beb8aca2faa839c5651e3a1db48d7866906d20d74828cb8f206e2fae5f58a76a06f15946238e9780f605b458b90cc988f41bc0778537002a30ee2d38486971f14e46fe8097002a29dc97c854890e7)) (q (ReplayFast.packedGroup 6 0x160a22ec3c9081a11727b4c9bd0b12145c290899f0e4a40327b0c9ab0b2226e27aad1a91fbe16345184d9d958613042e2857d02961b8c2fd8d9d14f628bca3f4f4d936219644914f37938e19644974ead925e369c4914e7b88d2005c03084dd20b5398e82a87c89bdf3ef46a5873109224ac48aa85829ba30d4477f4daf8e6647ca09fc5b91b8a09dc09f4d758aba1d626b1c4db02ae16c26abc34f278e35ac5874c938efe1e144c6802912fd2f765ee86929903196c8414c318ba2173c0074c0d9e923b2213bc7ad04ee1ec25d6c66900012e86213800e970f25fc49188511361294e9ee89a8949b0d94553421589ba14d20cbc3d1058230c40cb8013002a085405f82f510721d94030852d890e14e2119c07d086108561198c31149a18540cb87cb0fa22e1c16083d114a652a48e08731042a10c403d8dd1201644f210ac3d1170e30c43e581970cc6293410a823307da294c04b8013295214b405d8a2f161e161c160861506a62a2ca2f82f304122a842a78ba1137a27247b48b6e974320c42dc89b7120e3dac4c84aa58902240a418c74d0f6a20c43d8452d85820f441d0852d00ba2a92526c2c1032e1cc43318013170e0f445268a53014a52a405d83a1154a14b451785fb161e242c4d289bf1366161c2aa8c0c954b018412e85ad161d294e331819700260b041e8883900c201742d68d62949b08cc0cb866318621f2c3e882c107a202fc6408565011210b49958b6308620e8403e809d154927ee1a982f48cc7065c00a801318621f2c3e8830f192a294c7fc939d13f63cca119c19700260b041e88acb0132460c41c4197970e0b041e88233161e198c0cb82f5019652a46be8a4d0741065e61886630af608cc58787cb0fa20b041e8836906a6065c98d805f00ba484c39848318efa1b344db419785820f441338b63037e36641d0907716e2005c0cb816700be35f4218869300fa1312331c66304662c3c5d08831161e324c5d686be992728bc0638536991b031c517483198621f444188b8705820f443b2876105e62c84022819316c61adc121828104492e86618866304662c3c1e88ba116422eb626e8fbc97430b041d0876510c314d429b84dd0ddd198e1198b0f18620b041e8806100ba09745908b710eca41747ff8730846730c43e587d1170e0b041e88c9510c2198c6b585a904b208cc1798ba106a62eb43988dd108da4332331c6630326096464680cb107130c61e887a1192630c40148c958b3e0c3a649c3d10f3e1e8426f82c100263234750806319fe02648494c8d80ba055441c4c3187a21e7c3d084df0582218412e8d6b00c6198c0aa819310712e1e16083d106d63ee417982f50af6030405b8b7104b2018c5c3879f09be1e825c3c2c107a20dac17a80b705e63ee42bd80c116e2064c12c87cb170d2eb61608133238210c46544ba180ee01d4039800c970f0b041b582f5016e03047dc857b0ad22e1c03b80730ba640125c3c2c10e6235d430080e3026614b25b8c2c107a230c23dac7b50e321eca10ac7cb0fa20f444c6898716e20dac7dc857b12fa25fc2c485b904292dc63e889870f9626344808b71174225fc2dc877d170e161c5878bad191a0d4c4a78c930e9e017c02e8d7d018e0dfca4781be99271f443e5898d0e9e1df42dc8f610f59323616083d105e60bd46f78b63018e30c685b8d98975b0b041e8836921a64b3c17a8b21017e031c35b8cff026601e40b382431b312e863e887cb131a261c4808b710b3e2c3c16087311fee3ef25c3c7d10f9626344c389010b723ad44bd4b718af625f44bf85b90d3a25ea449cb6305e521b63e58365180a0f6c56b886d0f96433a436c86d08b61f140a88e6890db106420b886508c2098c15348278f9e360c6c28f7b0019205e39d8c948f3705f464642e1a5b2208445f820f008d07d62dc80928203264c34b8996807336bc4d1400fa84600347c08735001d004613182a8801f4b7c170400d801e0034008801925be30c444991ff0ad2504c79b850f007218fc0808669104e3e242408f3c8203003c0068011282630c444992df00b63ab428b858919d2209a01cc10103ea3d348ff85691e6e504c0078011001a30c4449801925be00e45d0805b0ea23ab42c48f6b170e3f1c6ab87771f9239ec4368cec820347fc007800d00220064a09850f0ad23cdc618889325be1d9c3cd8b8702fa00e402d8ead0b1217a201cc00d001e004401c8a37175a18ec37086c302011e6e8ff81f50ad20034007801118620dbc1b2879a855f0d6420a831e83eb398c51b8a8b1eaa47fc2b48f37001e00440068c3116e2537418f82af058e0fb464988171ea62e1c20a85d300b62eb433481f496e347fc2b48f37001e00440068c311126398c51b8a8b1eaa02bca0992df06b20d745c38f8902fa2dc296fc54f23ff004400791fea37b06c40fc42e1a3260044007800d05c2006284bc05d046e41e2841c55d2325400e29a857508e1400688b949c853f0a7c84b805b061e52047ea829f122626b42aa892f13be26744e390370fe90a7e4b0829f125e262c48989e707f646f214fc29f06d246fa14fc29f13a219a43eb8768853f0a7c3eb8f94853f18544b0898b13ce244c0be94812106400c30a89611292262c19283fb053e2b74800429f885a172414f5001a57e4b546ab823d200237f40778beaa5ab13f453152bf8a8a) (ReplayFast.packedGroup 6 0x1ca591c5491dbe1512520c9150d8e2432066c0cd254921be7dd800e8d83099c0df420f91c63fb2105c5fb0dc22f745d24037806e19a410590d3041e1b042fd84d720923dea360c0370416434c2fd80770d82137443782c5190601ca437c06100be434c2fd883919e2032a360c037041602ec03b836119f621bc17982670d8121be162886f019510f68fc88ce841f19a455a87cf254217ec05d8077061e33c439880731696130c11684df220a33ea105c0370bf602ec03b869507b2435428f83c509ae4c8c8ae8669156a111488783c5074a0d843b7854f0f9e3eac1058433087a232c10785b916dd232e2dc899e886727242dc89b0841f354c21e420ba0c6082c4f08915137a26bc34e899e8417457472c820b13be26744dd869d135900de01b81058cd23d8a01bc037078a0e9403b80bb0d2a041410784330cda26aa219c66d1da5083e107814f13c5083e34a802922ba2902082c3c5074a457408289a1135a1ddc3c54105820a4574107820b13c5083e8ae8557133a082e705878a820b2e041058b810209082e3908e0b138e26b481b8d9e8213277c4db8ad5135100de1b08109016e00dc03982c3217906a64d881399ff626da082c1051a15043e8fc85de820b06a40a789aa806f127c08480b700ee3acc2fd8361020a1b8c09c863d03ae00dc25f8e7d05e5041608480b700ee02ec75985fb06c210cc31a863d0c7e19a40ed81d7041e00dc105800f286a2b4c20c854f020a342c83189ef021d10ce08480771d6619ec372800f0bf60d8421982f31cfa49f2219c5fb11950886206839a84131b94007410986c202ec4438d2b09ae01dc75983611e8604220d4c14f021d04e631a82090c79043e4ee89c51ec23362084c3612642042417a410b881a003a084c22100e502ee1b083db017606a408486b7145e1ae40c280c116ca0bec990904705820b14039810b0f9a1e540ac810f08ae414c0b384330272130c5fe410f8546084c1088b4b02ca043a085c46108b60a8c10982111e8e2d2a084c36107b601dc08487cd021641f417a932124c23acc16284c90443445473e4181a22a18d4a1d92a6821701dc05d80c11d6602dc6fc807302121f341b081a90302445423884d71bba389c08585488417076c1058ce3001d060605b818106c2232c5918fd3249e080e88a863d16ae29d20c0c0e51c4104261b080bb03520f6c03b818102120afc0ee8e21221e411c97880fd1a2a084c23041818052146456b410981760f6c1b08d7d03020b0458584df1a56018c152846108b204240c1924f14ea46620c0c36107b6060417941a98e5e17f42ff81a916cd06061338ca90d7d02ee03b80bb03ba38848879047040e01d407590fd019618f43718d7c81770ad403b80bb030215b4110418183020f6c03b83611616137c88282fb05ea4c84695872f222a054431c820308c102ee0c083db06c20b145b382f30176099c0318ca989be2c2a0c0c2b500ee0d840c0856d195208840098015058a2d9c3988623257508861ed83610442350c17981b9241d350e161920e84430f6c1b080ef02d6057c22b821304420bca654c2bf22363882646c58912a927e64ae8337121d06063e683db06c2060471289f90e5e0afc16284c9222a4a9c03d88e31a2527e61ed83611c4a1f3415a807716ce1cc4a5485fd19fe364488f848d0b6a489c50e8caf13c2279448a89f912c512362b68546830317ec3988a2f0f2a060405d85fb0d6e01dc1618033222a18d433d848d08e12f1e74287ac96af05bc6a141818bf63ec451783db06c20bec17a932105820b140199115169618e40c0820319512d2e2fd800f1db23cba0a7c14f13dd132639782c3058a4aaa15ac66914b901de1b08077028a137426b84df273a0ad41ed82f3037201cc2fe84c894bb1f4455a46338d8e277215ac07714961aea03ad123221d01ce0398074829f21ec52e414586c239d486a909880ef05143198361029e35f403b86bf1a56099c0628b4b0d7d053e1b084dd1afa1afc6958267018a2f1a0a2c2bf06c2053c26e8859056a05146be8d2b018a14c46234145991a051215ac4dd090e1aec36088e1028a18a406280452331053e0a7807789ae0ad203ac07700ea003a15ac2c505861cbc15a84c9a22a11c20a7c669058a0afc16082c306c243540a786bb1afa1afc3c382b51a560a940628045233218ac3148e7d16ae397426481e127d2494c2bf4e5d80f6493c0c3845696af1cbc01487cd099239743e0414fa1aa19a416282c306c2051406380c5145e018c02282a52332076c31580371cfa12fc007814f0fa610648a48e6908ad053e2308161029d18ce0a282eb0586031c51780c5017e17ec1b093b5178e18cc5ab4f7b8cf618d25e3c4dd16af018c5a5c04516ad18ce2fd8fb100c2135c5a584710c66011411141458bf605147d88bc71f1133ee1b0907d0d812f1e0a2836120fa17ec51780510d6e35ac5b382fb26422c8416282b5178e14ec23291e90c721b8c1018cfb030232a60ac816708ad05161b0907d195205147c48a43145e014435b8d6b208e0bec0ac8b210426115c0b3843299530d8483e86e503b63dec83e85fb0d6e35ac31e88590a7505167c08361001e1b8c7c48a2f00a228d45b38145264232a416282b5097e36b27c4c36120fa3deea3f8f7b0d813e061b0907d030228bc695947f1ef7137429d41218242))) (q (q (ReplayFast.packedGroup 6 0x2f14923403381ce1c3c5e490e319d626845e787cb135e1f444be80e71792438c0cb89691d5e26a44c789a30cae47e438786951f6a1b0c90d86b9032e17ec3348fb121a618d4120869319e211ac0194bcf832e25a43e8897d0f9626bc9d58bcf149217ec9df8f391f1133ae68a87d112fa1f2c4d7870f21c6065c0498968979326a43e589af0e1e1c4402d89a513421b3468a87ac81cf438c8ae86b719d6016c4d08711032e30140738bc912423f4c4d785b91c9d3f4e1b4897d131e1f2c3ce876d1352161c2b48fbba42224125e4c0e712a6457435b8c0512fa065c4b48ceb149e2692073d15d0d6e30140cb8ceb00b626840738bc91f731f2c33787f2979325f44b4870f03ea26ba073d15d0d6e039c0cb8c0512fa25a46758fb90d6e01843e58db314c24374348905b0dce44b411d40e7a2ba1adc602897d032e25a467580610c02180c0398fb917921f2c26a8db321ba1b9c8d180e7001d3ee64d783f5210d3e2667880729c7f16e45e34ceba2ba1adc38790e3032e30144b4897d19d612ec53089a10f9634549b04ceb8d6e30144be819712d217ec38787110d161b0c3708ceb135d067e71f91c1033e1b3e167807289cb190436784e50e0508ce03d82329ef70b041d04f759f561e223dbc5b90f6d3a0e34684fb0d2128e63718a389bcb0b047418a4b1bc93a0e160807d047a47041cd841b05162ebc7ba82f905ea09343988f7b037e1b04300856500c23a0c2bd84c49f031a3434984d709893dee03e82c1049a1cc42a481bf0d82180480f8061098a3a0a7bac2c123820264a5485651c5a09346fd4de58582379417982f516c60e6c1d081671eea003a6f2cde505820d4c7c08b63047e0be4398860100e6364404c839d1ef6003c8058b569ef701ec7bd84309f030e6c1d08e3902ce2ebc0078f7b8b9e36143b285469eeb02640a394a9026615942e2945f20e137961608de5078a0d945b182f5073608841d084090816003c04c814729522ebc09985650a92367496a4b3f88362cfa7b4c0c302ae14da0fcc29b0cb207e27b0c4a111c643327a3c56b06e21dba7a1c8e1277e51ba797c801131912a62c489bd129624542aa85870cd20da4550830d133e01142878b190afe48a4247899f0a421c9424584a8963317142e4853d16324f9c0074edf80f601f42174053933e252c290850f0aa23b7c1b592d90cd2011c0294edf931a484448a40538e4a014a72cc5891379354e4e18c5f132534563e585b9135d1ece65d8b28804f1c9c28b89b71376264401389b08da31d4436845ab8b56138c725857b027226644c8899d0c1b205c4c941398c1a1e9c2dc8139086516ae3d3857b0b5616e449e89b7032e3fec21945ab8f4e15ec2d5819706d21f5c7ab860d0dbf26644ce899302b62652306d15d0f4e06a462f8e688b571b7c4a244e38af6161c2d5819709c61f2c306893b128a24f44a585b90dbf317c49c460d8c1a15ec2d584e30f961ecc2c386df1aa6345476f85171cb23b865d5890e9dbf25fc63189069cb315ec2c385ab0f66138c30686df0f96354c68a8517175639626a9cd53137934562dc89b7120e16e43a2c97f2422264236fc60d0af616ac27187cb0f66161c1b98569166220cc31f8d1508661d142dc885711b222644db89910dbe26ca3a2c745137a35544cf4d158af6345401dc03b133d345631f8d1510ae236444c89b7132226cc4d886df8d9a154424085ed197a1aac35486df1502063c6bf4d158efa3b4c3a68831147a4e1c1f6948f058e3452769d4cb139939a64cc8e5d9aaa270a306c57b0b56138c3e589a1135226bc3be85b90c1a0dcc2b48833160e2692306c57b134216ac27187cb135e26a42c385b90c1938e61d0839b02ce10c2551ce5d154638e272ecf7512112a8e7708aa3128a1a7449e4aa3890249b477044e39f3a2a8c27187b30af616ac0cb85871cba367c5d5851712fe264490889b69cbb243c72ccc5f1205389e6be879e9bf32bcc5ad8ddd884610840074b5b95e61f1485c85d1001d2a8e4d484e30b0e3e7430644e38f66161c271897d1f3a1fc64c78905242226a2271c5b50f6615ec2d581970b0e1fc43e0806d0f8a1b0c1458423001e138c37586e716b63e74551851712fe36f64c889b72422241a551d4431546367e4a288fb126e484449c4aa38e8a0ac414c8bab26862a8c48089071206243c485890d117221e42dd864b0a151fc62bd85ab032e1fc44de894b1f3a354e6e989149a63263490889e08fe315ec2d587b3032e161c2dc87f096b7153c7ca8c7a8fe324f44c885510fe23b14483949308651fc64db899112fe143c3f883730f36241a3f8c9910aa21db42b4919b2926241a3d9c57b0b560f2c6f487d10d2a137c86f8abd07da102420791cf16b61ecc4de89b70d9a20c44c88cbd08651ece2bd85ab032e1fc43e88de909be0f2c86f840f0f6616e44a587451ed11ece3f88d310af616ac0cb87d1157a37a426f83cb21be0fb42078dd312963dfc3be87b29a6315ec2d587d1157a37a426f83cb21be0fb42078409239e2d6c6a9890f122a1b346984d538af6457c2d54b5b93662d6c4e94d4387921f44a6745038796392c6f487d10a061adc86f40bd817a01ca41dc2b1107534563788d0b9c5a01ca67dcdbd13a110f64d7843d134132a69ef8186990708fc9ed4ba58832105c0074b6582be0562504c4871412) (ReplayFast.packedGroup 6 0x15ac29a847322ca31cc4e64da38cc632562b2859f28012d665a187bf965a25723a5c56516b2167c7258663005214d402084730e9609c464a8da31eda022473b87430d2e34243df4f6d86be2d0c7ad876e9b471b1c49f8de70112245a64ac59f0a6a1d2c0968663025e2d64363880522ca48bc6fd85b50bfa11945a1820f0cd2325448b8de7127d32567b68f71183a1d3c4ab4b598cc600a44a589c901123dc4498480596b200a43c1857b0aca2d64014916f0f0632540cb857b0a6a11cc0448da30e421c4440289d5138224a40d886590c1d2016388877b126227844e486970cb220126d1c9430ef6252a614c029192a15ec00387a10ad642cc6d18c289ca70dcc7ab4b59a0d62d64729918320e5394e729922b13b141ce8468b59139641ac3e5907512b623dc4c281971286494c4e092fd125242345ac89cb20d61f2c83a895b20e6269c0cb8f9d233541ce835819712862d6447b898524a61f2c4e092fd20e624a297ec29b0396193419291bca11b1e044d992531362506c4c848f78f9623dc6f4840f09be350a83ac2c7083e01b43e1850128721bcc8468285094a0e8c1ea809d02652d6683a89db0f0226f2156c93705624b5201dc03b055a25ec4bf8e79130d0ab601d8b6d00662d642c48fdd136e264449e89231c0215442408f9105360ab421c4b5996da2d6473489b696b32d644a892ed9146317a5accb59156226c25acd34b25da2d64558893ca5db2ac44914b59a5da26444658b58a5db0a6c955855109020ab201dc03b12954ba640b89a294cb1c6c3a7895112ba29944b041399f5604e296fc9e128fa279a96acd6713094b3e3e5930ca5570fec21c52a59ba6240a94ace591a612a8e2c485b9154549ce2dc869c954b31ec0198bab0a462a94484526b9556262a576caed12293f8e93589011fc623ea935d26b067e0cec48e526b926e0d1448b4b4f806626bc4d2874d24e50df65a7837d2955146628c8244a4a726dc3c089d4a49f00e438152479f56367a915c781137522ce45989a89b4b1a646d2521b8dce1ba4007521393be262c4899211133918b60198d650c5a277a907ce0b262947fe122851922793a264a28e89127d396672c89ae9cf3162473c51978a8a15240b68e370ba613e4345512d8b12367a872c9a5225a465a14cd0e5053224da8f4c9b7121e468e6e98944a33724344da8dd31285465e48589b31a1e25028c1c7cb1bf1344e7e886f500f6344a8b8d38d12d12cde59b89789fa33f4470a4b01857e0b1488a8d14903b19942878b01103945762af88fea2ab1594623513d8f3e35c42684d558a4200cc2c48d54a25b26cc28b89a4a247241428b8906988f15142a48c4702da447e8378538a2372b8c49e50fd8a2e356e24085511ab5438e499891912a623f40058950a1bf255486ec9b1124624f448391871341433e49d897d219e248286dc93d0a2e24ea867c85112d143164808937001625f285cc97f07ea25aa051c0a300e531a66348962a16f1f0c0b787c0a13325e4159894aa10f247448b891b1eee23e2838d3e1135d41ae86289710f0a26d2610cc21135d414e4ad8985156226d2828c36905e93d7614d89390cca45c2473c7cf11cd3a7616083d117ae0e8404c814716e13a2649c8c351275391e5e689209c4f1f1420c800e959b0afc18d8acd02be32a2324c917068623e419587391d1a3a2c19180ad1c4e1924014801f12360b1c77f4649815a245c39c8e271256248c072881521b6246c00f86491d3a0a24a2287c30b6a1f34497858d1916247a713c415081224c4000891a9b671b0c6ea4aa5954a24126a9c97312da259c3fa891a851b1b1c1464d15a0d618d2523c5d1148d0a361ff8d2c806700cc1464bc98c9a3e7a5bace470f412dce1f18e26806700cc3a0899321c6457468a80330e822f246d9836507b61f4474d8d5302ea26c45b98b750f4232ec5244db380661d0438790e322ba065c4b68bc9139226040fa89b11aa63d4438880930b6a1ebc3618f5d0bf6413c7198cf11d12130c0394d5380b610cc7ee8d52979300cc3a0915d21c62f244c087cb18de242401489b1006616246d9501f805226c43e5847c9b67484468a4d499b0a36cc6a4800e9793209c5e4500d85360fd4273500586e23f1a567c48f159d3fe67d5916b18bd3f4e2dc92209f7716d42ef4fb18b124842777d19712f53456019874113852f3e3e58c6e93db30c43e244d18f3a3bbc3cf42a785860b14039403393da26a468a89af179e26ac153803309a248ac3e587691bf22d6c2b4933912d113464d584d112d2065c8ae4f89a9520bd2268c0331a2a26bc5e782a713563e24482897d09a20c343f992ef0f964142268c97d09a22f144d68c2525293e2601992d9135500ce5e7897d054e26ac019863f0cd2263c01c8bf312413ce601c8d86900319944004d15979e25f44d58033134e1b1c3878fb5183a25a42bd8ceb8b7226825e7c9ab0066269c5e789af054e45748718039056a24841c3898e979f26ac0198bc98052457461390e2854f26ac01989a527e626a2120c5b9196900ce019915c824b116c230827d054d039e092897c8067039c01990e3032e3abc7db89691d42090401980e721c63edc7578ea102a205543cf86b917920d947118461042630525e4c03321c625f44d48fb7131e161c6378fba848326a40aa926b05f60afc1b2836906d6)) (q (ReplayFast.packedGroup 6 0x25ca5482c5002e395433480431c1e0602162c4c9140e01ca04ec029096e0a8204bc043235200a44028097135e2fa44f3409780b6027400982c5061220e404b8e2100520c3c021878b0cc625c44b68977260231023c5c04312c24384899895a8cc7016c04e8013058a0c2441c80971c4202947ea854f008642a4014830f07fe1d3c50e8caf187a16d48d5854d0b2a1494247848119122662184c043005246a40198805074a47943c590a8813b0da402d8669182a00a40218061037a0274162917521aa1f5a04ec05d00c200a40658d2b0fad010e331809d14920c2402183e10f6606f41b4917505f60b1488247b38cc6027452480430612169402d88290c4a2e4c3d985470a8a2ebc8ea47b387c21d9c3b087b28c4b0d4c15f937b189e1cc431290689053010c331805b10522c063978a9585862c02414cbed1726198c02d8a5b105201f425081e723ba13ec31d48298cc6016c3988e550bfa2fb45c9809d1492010c0148a9506120c3c40288291a7a0264849876526252fb65c9866300862a54184805b00520c3c1a982bf26564dec62786f12952005476f88289727198c0218a950612016c014830f100a16d42e485c5001e2fb41a981e520d20afc9bd8c4e80870c2404e85870cc62e4c0218029171626bc48a894b0e4a153c9364043972607b454a83090052198c1879499172e30045f98971119225a447f8847111224d4363855521da010a5f9cc01152a0c240148663061e52645cb8bf318aa4b7465dcc35292131564868f531285300654a8f5922e52fce92283f50d8e45ca5cbc98713c2409c4b94b93952a0c240148663061e52648a6871f1606433c6bc9430952b0c2404e85a31492198c02d8029061e00cc82b87d114ce098c55e847706b20d9465d44d79726007c9aa930488ef118422c816110c90c268af8309013a2924331805b08ee0f8426b872f2286395226bc09d149211dc1f0866300b60c2471280290e6233c4264917d0ad244542a285751cf911de3318a950cc6016c014830f020a3d2453984770e9e135c4ad447793b611dc4f0430981e200a4331830f06460dc41b9835f06d63d245398b97131a27844bc89310612252a5cbc74f129a4d046fa4a738066007c0e991b68f7f1efc4f0409d94e6198c04e8a9586be016c8af8569020a039450982e11662011c8c886231cad29ce0148663061e02748af8f4900b604142b48805152a11dc4c389e112ba29cc495447788ee3a9c4b44b19931a24c45f9899e88ef4df46668b6d1c6a1b1c61a8476952b0274331805b020a00a4187915f1e9215a440289db130a256c4948a7394e60cb47644a73a7ae135c15c897312da45844b344d792ae25748b0895083a725c44f58972813b198c02d84d7172e3f541b48669013a2a54014830f18aa00542648a7305a6011458c857f0a9a046c04c848f20a20e940e989e112e630044ae41d39e92074c4d784a900a5074e76c80392356074a76cca1d1913469c66789eb0e9e25425cbc66300b6315454a8b9709ae00a400a84c914e6004c18788051db21d946f694a919113b660148663061e201469ecf49160634f476c898712ba387477bc2b91d913b665818e35298a31ec5b68ed91302331c23b4ed990561fd48b089288feb12043fa4e3592f6264c4cb8f97123d0276331805b18aa2a5426b8029002a1324539830f100a0274644c57f0b6a2fb66448b03935e276c9be89e094e7004c014830f06a629cc890809d0cd244345504a7380522b1c54591c51605135e54a8c550cc6016c014830f2932135c2c1822d0afa028404e8a730b8a38d45a68bed07da45348c6871f20e235e6867949118f620ac24087f5210d2cde1ae883294e716d43318029061e3d2459b88051911135e54a80290cc60c3c62a801509ae131c27c84f70afe02742a644d789ae29ca5cbc66300b600a462a8a95061e0914342879d0f4209a493092b119e24cac6bc85b50d2a20145b685eb006634f47538ed913322e5c4e14ed99a7a3a9c644937d13b53a9e4d78953235630f254ac66300b600a4187803320ae1f4455e8d7d0f422c2c5338a610b064c647748731152a32ee6a790711976007c69ec97112d2495c4b94cbb8e9e32ea54ac35926662a5265dd0e312ad315662a8cbb1afa34f43d14e558bfa17fc0394da380be35f49d54cbb98aa198c02d8029061e4c6465d93b900e532ee62a80290cc60c3c98c8a5b00b5325672a857c940f0da45034c558052198c02d8c55054212dc03985ff19761e8c18790571ae213243984c5599761e8c1d2802920ae198c02d830f0cd232546d19499229a3f8c8a7871f219e315434b92549b4732ec3ce87630cc6016c33487a30052368a64accbb0f3a1d8c331805b0cd218fc3d1802920ae32546d1d3ab07c612dc06584c926261cc265dc66300b600a434a84d7054218fc33486bf1afa09a43d0876319761f4464ac66300520c3c01994991dee433c9e5949085430a849e690a31d4d31ce24f8e28854313ec37a944b00f20a8476c474b82a6099417883e48cc7198c2cf92c90b3e3ef2331c59f1c961d2c4c289870cc624dc044948c8e97167c7258663005220143a5894313b6368c2b58535011224a419c8f6d12b64da45acc2b11d911d2e3318c950e96270c01489e10cc625142cf88050ad614d402080b9011224ac6398073245e11a42da8b5898e7) (ReplayFast.packedGroup 6 0x41844ef85691faa24ac39b89e101ee25744d4830f130e422419685430b2226dc0678ef712e5150e8c289df19ee50cc4e1430f933226a409c8551263e15a47ea92d9138612048c280470c7e2cbc1b585230a4a1c9c052811908a24f5417d4139928a150c082892b0ad20dc40238aa724062784074930702720c3c3dfc56906e21dbc39b8aa701ee070c67e91652526445441185491c8a400c6f1805720021aea187c569138606c407b895d064e0ac416e80a51a961a6c08c84db02a216c209cc9e1133226a418781388a87261c2a189450ad2270c3a189e101d203dc082876f260e459439b9367252644542a285490b6a05b443787bf00fa378c40290010ba51cde72a862301be15222a1c0f712ba25144c3832505622784074856906e624ac2a1872f0bf617fc72a89c301be06c43a185470a923b0c25089df00864c742e9807902d205bc9bf454386e603dc2b48543128a03dc4ae82b1130e0c941b9892b0ad2270c0d887431d86277c4a289c30e8627840749307252630a424f89b70a8a1df42da87be8a8725144f080e90ec6150c4db8737260e1ece3a189c28e6f033c7b09293093e2c8a2a1c95d128a261c1929089056227843be8ec881d302b44ee89e10e9a1d3c4e6895d01d203de1af85691e22284c250820302de03dc397922c84071bc42a140f78ad2284c2508f1102de48b453582c90596080a074c0e901ed047610384130f6503a639b80e9135226644f0874f12ba1d344e680ad13ba1c6c1a982bf061a047431289c316da1fcc22294608f6718e41078317220d0476487899913c21d344e6874f12ba02b44ee830d125600f407489a90ab2261c1a287b302fa01f403c811d1c811ece4f0874d139a1d3c4ae80ad13ba0c34495890f130e0d144cc803d0e6e03a44d4855902fa1ecc21780ed1516078c5ab849f207a49723d9c9e1015a2774074857b032e26dc8bc909c8e6f03a44f0874f12ba1d344e680ad13ba03dc37ac353057e0c3413986f103c6313a318c3451cd503de05689dd13c2251407489a90e9e25743a689cd013a4952074c9e10e9a273405689dd01ee43343a7895d01d218c49bd911481ef27843a689cd01d218c472a80ad13ba270c334892b0c7e15943a7895d13321bd403d807d0a024d9425084f91786071c2a48c7d00e6034c18b8311062a243c2af8471090a00f439b89451bda32a405280f7068a261c86a918b21ea3fc239bc1b10e1f0cfc0fe46f593c203a431880ad13ba1d344e685650e9e257437a85430a9203b44f0874f12ba1d344e680e90c6202b44ee86690dea150c63e8565138624ac31f871b0e1e003c0f28273128a06c46c98dfc8a8744542a18d688deb39540b7800f05164dec1014631815a27743a689cd138619a449585650e9e25740758a770a9213f431590691fd22514103816f0dea261a074c9e1015a27742b2874f12ba1d344e68b150ede25141ae83591256261c39b80eb14ee152427e80e90c62270c7f4816f0deb003c20d86f481d327843a689cd015a27742b2874f12ba1cdc075854914ee13f4165876f06ba24ac4cc835f121e00f41ac898706461e2c5a680e9014a157c589478b82de4f3a39bc9e1015a27742b2874f12ba1d344e68e551ec22c8c88a81e30c6e1cdc53b8c851ad11cde4f0874f12ba02b44ee85650ede0d7c1ae892b1332243c01e8359130e0c8c069855f1cd51bd642889728c5b32744a245f393521bd4487862d0cd217ca37ac9a9025626dc331c589006639a2316c62d05a626a448786631f8e277c8bc8dd3136e0c3c96945f380b617ca331c9a9121e155416989e1172e15ec55189b68c5b0b4c1b9836f121e08144d48b970af617ce6e989b68b9b131c33744c9987215ac0628f8e898f0adc0c08043005246a435d84c90c7e015c26391850a8210ac5e086de8a83272439d89e6898f010c8d48805098e4d447de4499a35210ac36f93991782273465a849915d51326021818100520322263c043138e010c01489e71bfe2014263883713bd131e02189df13a200a44f385b51e42433224cc5b5091e433215bc1810aca0ada224c72f1a2e3952184cb850892443a14cc29911fa24cc19d894e858b24dc1fd894a856f19a43b4883306de010c01487d68197032c2c2881f1bf90a862b5825f86e620ca0e1c56901c617ca0c0c0970257041402d409d8cd20d749bd8045056e2e1412f81c2812f027404b804300520c3c01991d2813b027402d866906de04ac0c08c7906de0054009809700b619a4014830f0086070c030805d1e4a131c0689319008a3634803800e830304ac1b7809d0026025c02d8669008617142509125245201141139265038504ae1b7809d0026025c02d8029061e00cc02182a303021154224812b0e5e362416291e52152003c88585c524523c9a095c09d012e016c3348029054220cc39b8309254e003c2a0812b02e10c26014804323ca42a402d830f006612847c992290b9a1602162c5c901950a8633482cb21f1060655e805a8197005403d8498813b016c014809d002e3954334911518e62dec31c81dd1a25027602d8e5500e6010c014805b0cd23ac40eb86370dea09fc3618097061e479402290a921ce089487c836f22e218b45cb949919764bea04bc05b0cd23f5404b8e550e6e025c04e81810b09027602d866900520a8404e805f01960b120c0c02900b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1544287802912da195c24081b116b23d246f093c0992b4eac92084bb1929155e2ab814e9c1b17ec4b6896900661c9c28b87310c1225ac15386950986127c338917d1cf9348e4b9896d1c1a348c4ba4e0d805225ac6fd896c9bfb517c0214dfb8f96205c4bb4df58cba464a6e8c41506aa11626d9cf0d0f11364e2df900e8f0700a43c14d898bfa17fc6c84d7982da445a6b4c6991e3d35361b48ab69a8f1f2c3e14d438a1e277a3c9c7870f2517e639985f8815703dc05541758a4205d2477c77311dd1a8e39f86a29a731d0c69c4d3d805241d2694c0331a8d349e3d393869a1731ac6854d17864a4aaa272c5ed09c92d2e00b8b4a99bf46749704717a33a1c5a655c0bf25652c360148caa829f1d4c0a7468386722c32164c2c90d0514461538510971700cc66f420b8dc2082a2e6c5cd0cd52d560148b8a95331de454c4a0785922d522d7c1290b5d0b0e1618a069903350c7254c458e6a3202368c6410da12cfe1638b3e85970afc6e841378dc23112099d04b008502fe164813280e702fc0394123824601ca094c12900e503ae0758072816b02d403940b9817201ca05bc0b700e504be097807281430284039409b813601ca04cc09900e504ce1658072812302440394015802a04ca009c013026d344e009813281df004c0774d0b924e242c4ca89cd15ea260a67ec90f120223e46a288fe8ca328448f986511255092e2c4824a99f737fc8b58cfa99e31eb49879218999b00644874cbb95be26ca658c55915a932261b88b30990b369c4db42c5858a24ca63cc97f0a2e25f2627ccd112fd30ae73f8544980330c4a5b800c97e700cc2914bed931605f44894be98f9e2a3a5eecbc128d92ed670e8901123a0ccc4a74b9b935a2e6c4b44b9d99e2342a5c9ce0b0f112e360198f7496f716e44d94b71a2962692331c4610cc6116a5acce57076201ca5a6c08b16992d4626086e317ba3be25a6c52b12752c8e8ae89668de31bc45d48072962b51e4717897695872b0c00746cf859a1b3a589c1551ad6167c05f825916e12bf63cf8aa389be116c22c815104c6018a105c5fb14f6082a546cad709be1e7a500c72f063a06747f248238182411a331c27d21e90c160628ad706c6430c83e8d6a8033033c00c805b136e198c4d440dd9332162472e40ab81ca0d7c0238d4d1042464200cc0cf139a02ac4a28823060a26dc00c89c30bda1d0c50040198156251400c895d01ba261c1928823019e27347b1892b03962bf2182c0dd130e02ac4a2856b154627841828f9513861f2c3a189df151a44da182c0dd130e208c055894500322574067892b139a072c192830495fb2734182c751060a034c5f54aa381ba02ac00c856b130e1df44ae83fb128a0c945ac40dda2be2a3406e4a098186168429b48239046277c8af882313be28240558945003215ac067898712ba24ac4e681cb0ea23cd48448aa18f9634a2411ca090f0e2a3405589450e7e00644ae80cf139a24ac0e5875101ba261c5ce8f3510464222504c56b0a6a161c504808913bd28263c38a09151b277c3bb9061005226da504c0ab128a1cfc06e8b9d130d02ae2b580c50a7229ac05580c506d615ac4cc80cf139a11cc50482c30eda3fbc550807309b62a3417d87991446277c4ea8b8d13852a360de82171872018a504c0c506d615ac0468f05140e06f403984851ed2018a055c56b002600540558fef09b62822535c0470ddf21fc63740198dde3b2c1af856b019e03947888a131be213f425180191a762e0c787804713d10066377856b1be23b2c788835f0ede006478787d713d22bf402340198dde15ac6f8835f0ede0bf455380189493031491946ef819e086e0728bea81bb15ac067837100aa03a44f0915f1e8e19bc06e80c3030a14dc08c85a102ae086c4db90bb1fe112662b5876e81bf124437740dd80aa2784067849901ba033c06f8e0d0e61037e06f8beb015512668c289df0b9a46a44db82cf8b1a346a06ec0cf0ad6015439780dd059e14d424884990ddf238442a868a893338dc5a88544859f16c426a84df0d164dbc8cb40dd819e15ac02a8019230a277c4f080e9059e25cc06e83ff1b650b3e39783710ad609341678dfb09861264a3585370a6a160c8558beb090a1bbc1ca80fd242912662618587213e409494b40dd8e5e05746d58c2b263100668c289df019e01544f0895d01ba0b24165801905921cbc33780550ad603947888a1317d62f7c9008e3708d63ef4693901a81bb2574398805513c2033c4e689991386191406e8e0d0931037663b8371015603745468f5b159204d241bc1cb064e191c658482986e234ea411c0290b1a26da08bc0e506be0b1c0238116903f18b41e988491ad61e72316c7a10b523a8208bc31b022e0454a1a80c3031101062b580430b3e010406193ee8a87010c5da89b6827315ac3b640cf8ad2033c01489b702721cdc4e1854313be46143bb881f0f9e261c2c69433005226dc3bb8cf70c59207e2a189df027219a449589c30c7e033c2b48b2f261a251495789d48a8704e4334892b138615a406787cb23062cbc4b98e1f266104e6067856902720c3e3e58768827315a43b492d9128a277c0678029136e1ddc3e78c37130d033e4f080f712ba15a409c8b2f25b23f5439b804710fe033c3e88987156226dc7188731008636e46789275222a2b4a067c13925b2) (ReplayFast.packedGroup 6 0x26d25f9c1f300812b46568842914ea1bb431e4b718f0e00cc4e58b7117312e7e5cf88fb066624ca09ec9a7121a250c09e8928977b072c6af4b4d928a0dec5a687a7128e02b49054b4d927e1a9c0208e050b0e16345a68a9f12792be63348af897771e9c074930696b317ec5a14ac58b6a433250fca1f1265187626d8ffe84eb187413a861894e70d4478249ed8ace15124b8c329192125960968a28926b0bf46198ce491ff2f0c07583170bfa18f2444ca750c75211e2e485c5001d183e24f80be8be31044209800e8b870afc9d044518eb2278a0b2c45102ca344a228d30302ca00521fec935008250544ba42e38b860ff43d84091974a27b2020c5f10122253407b804103a70c3404e4041808225a44b3896d090202442f8894d01ee23fc2ac8d52812301044b48033012225b44b384810aa20b8c2f8845112ce25cc334891b12da01044b481d312f239bc786869712ee4b3c4b841d3908e25941fd874f0be2114433481d3008200cc4b4896712da12042a8863f0122183c2918e0d1f31211e228884712ce01044b48a731112156474d88fe94e701044b4896712da120431f89730e4e145c408896b026625da444c04112d2259c4b68481006602442914847808225a44b6897301221f4442344cf86de20ca228c96d099e114447f804112d202444b3888918ba24d2444c973008225a40488a5d108f25dc0d98cd8899f133c228c45125b224d2228c45112ee401422889770be215a43b487cb12f21d3c17e8f49020a25941698973008229cc2fd8ab112d6070c6ce8fed091e47ba228cc8912ca02445624041808225ca0c4c5fb16b101060c48965008211420c4c189126a17c444487d11d2225cc55e8971108e246a591c36f157122264b9896d031224d44bb86a70e7e06cc0488788808317c407b81890122010476087d112ee06cc9018db28083062449a809112ca01044bb81b3193901062f882a11236062449a8973008225e43e5896d1ee24c344b8404192ca25342f882a1123625cc14d8189126a345c1d280411bf506262f881890bbb0a84535418983120d94267c96512e6114647f809117e5062655b85f10312246c137c5651fa906264b3897311fe02440c487cf242225920c4c18912e611443e8826e88a325947a48c2484df25b404889770e76497a0c4c5f104de06242988fd51e82246c07088ff08e6259c4b98b23177906262f8835301c2011447f826f057e0bd490682650312153c22886690d0a443c5c283091f0911464b389730a1e11cc48d8f411e7906261a9920d057e0bd41328fd5037e005c94d848681c30d4c15f82a10ad63b2c0628f07008e045461c8ca301c211440c4426f8aca17c429c8177857e4dec39885fd00e5050e2eb8320828338cc039409192e622244bc814102ee162c4b5809112d216644bb8ea902861e5c02080430be217ec2c38dee828702444b4888912f205040bb859912ee162c4b5813312ca133c26585870f464eac1d289350bba246c65c896c8283161c2f8813b0b36163c0a0814312ee25ac099804312ca17ec51787310ce202fc153894d1e9209bc49a4889812225a42c3802912d616344bb87cb0f3a410c3d048479ee225b20bbc17712ca02444b4888912ee1f44760884711fd222604889690b0e163454f896a908f211c48d89671e822c8c28785871fd5211e3d3809112d2177671a85f082ef259c04889690a1e2eec42385dd02ed211e42388c9111238c44b64e358cd208122eec4350f4e02444b485f116461774150891b008e03dc377829b129a3d249a5843e97771b4c5dd8f411db92eee2de850f0be20a8447f8b23177502462c48595012225ca0bbc5bf02ed38c632b850f052652ec38686d50ff206aa70ed02f0f45383e1538730815715a40554dfb956225aa67cc17313d1185e0758bea8be3185c014896b12da25cc6fd85f097e748444b345f19c1e259467c8bf312da02242b285f10eda0da449a4e0f99f2185c8ca8bf29a473b948664cf999f2259448d861717e619bc6918f1c9bfb18b47af8fb699f32fcc30b87cf19e319bc78e4c9588e62e3a625c35d237d185e4bc8bf312de25b42f68973268e19043668977189625ac2cf861701123ef46fe8473126a3e648dd461797e625bc0448616989725e43be896f12e61b3467c4bf380b625ac4b4896d12ce312c2c48bf312d1312e2a8896697e7120428b8bf297cb1b345e34b518f963e7252fc56b0b3e297c82e4a71940a016a3c1c74d19e117c64b98977036628822abc78320d506ce4bb8b150052382a048c96b12ee259c4b68657108e23242f889350aae25d45388c4d0366164c5f2896d126a259c32b8a71189a06cc2c3884711923cc40484a718b0e25b442388c90d56165c79881ab01231fac04845578a42155c4b345f18b0e25ac94189770a4217c434a8671091232522f8d28312ee25ac2c3896712da195c240852100663424626896f034a17c43388e2d09861ca6759849f1cf917c615385210912413c4b3896d0902154464a8a2f0f2e0be40608a7111fe25d48ba8d528123148402d92830bf6259c4b68657090200cc4238889126a1ca434a86b91896182448d85f10cd24a845a890590e6208b40cd84c301211ca649a813312ce4a0c4b6865709021484019884711121e8c33883a51c1e46ec3948f790be1383e1d289350a42016c2fd896512ce)) (q (ReplayFast.packedGroup 6 0x30c47b987cb188209146378e3d22aa11f44c08987130a30d44be447d97ee1b0c5668d47146630c47b987cb1bde310485b82451c7a2b442fe872f18260a1c924804316e604d43348c6f176a16d437d85b3014a37b4051876701a6311c63d847d199a3ae4495447d98de0b4c534847d134529a6541869714d223e434e892094d3302c7378f0e8df726dc60589068b672fdc3618acd1a8e28cc6188f730f9637bc62090b7048a38f456885fd0e5e0a1c9248c130cd231bc2da863f0df64c4c0398c7b18121f2c63785b30f9631bc80f8a830d2e2f3237dcbf70d862b346a38a3318623dcc3e58def188242dc1228e3d15a21cbc6098287249219a46378bb507da18fc3b38a69188e424c63d8839074a10e460491c305361bec7234c09806630244d44e3d893e188c7074a698ece0b9c83787310c461522122cbf70d862b346a38a3318623dcc3e58def0b9e19a462090b71a9e091471e8e6b0aca169c3b6832306ea1cdc84d8539014a3ab448b921d14d224da756cbf700821b0c6a383ed0c7e3b641d384390df63ab276cc981130a1a5c756cead23862fc2756c74325d60b741d381b1123939ae3e5804323fd38f600c943106ea2adc4d44dbb9332265c48f8993020224e46c6c5ef1a7134c66b5851f04c611da620c6c3159a2fdc3e58a33184750846184b19937e270436289c2959b308c4ed89e11d62331c2f78697133e19a44988bf70c7e39bc5b78a911631170615f8acd0b82104c6544c2393b627847588cc70bde1a5c4cf866912622fdc31f8e6f135e145649885150aca267c2878931008e1bbc48a8c470fff00f42af87fe97ef2fdc0148d8d1b762fdc0148cc718824a7c39d85ef0d76015c8d486690c7e201436386db0db222a443388e9199a2664495803d255e308c71e8e73128a06bc24089a90aca14e4698855f014a25741998dc501f61fe40bc87ee98832fdc0148cc713b21aec02b91a91882161c7de92fa98831cec7354bf7a3522fdc4ec89c10e762014728878897ef3ab46dd91a90cd231044e389df17ee24bc4ce929f1cde26b4761c92f138e3dc47548948988336ec3348c411d8624aa620d1a918821c4c2f78da7136131066208ed9133131067568c4123523b72787c93b18de241276ec6c311ce1f3c31f8edd1e1e26c47b8911b24953c3e3f180331d52429a76ec9c31cde26a475492af1289310662086c7136e331c39d8eea988331046634ead9d5a275473fce7f13b13ab66dd91a90cd2321476e92031d5a3c36772902d1e0f163477cc9b11ee224f277bc97f0b1a262a772d203173240b2642c9df230a321276ecdbb0cd23ace759892f1d87248c40b89249d6746a44028e41133a29a44c54e419c8216344bf8a69132139067598e4113013ace7598ec324223b6630689909d87242440b89069d67011c5c584c986d61322758d17713a53aa62b292809cdb2ec47244dbb9cda36e42e68ea91b7626fa754c6c51cfd3a9e4ca86c5132d39fe4e08817136939b621589e11b7200a44db858d100a46a48c287889cd720143c44dbb902e26ca6dcc9d113be1b144ec4d8d93b6331c4f38d8d188339b46204d8d9b1a00a402186bb00ae36c450d85349b6300a402191e49b1b00a466385870052276c0218c4113cd34c60148cc700860d4c35d84c70ede1db431f80570fae14d42ce918b034a34c48bb81770856274a698c9d51846277a0bbc17726553406a4189d095a745fc8f947df92523bcc4cb87df1219295634c83868337066c2a7856514aa26a456a8ad31b6529562a785650ad2025c6808a550e4a143c4674d01931e240c6e98ad512722b4e0528f2d13f5295601981a70879066e3c3856503510476698899e812f1e1c2b2929122f2025c97d86c7023a36ec2bd80410f0e4a4461e91d8812f1e1c2b28569012e36ec2bd804100b64a442c38033033647643a78611003d066e2b2805b14aa066c3728847202e062252ac56500b636e40c4849f15a5066e2fd863718e618d40f1853d25a2175a04bc7870b0e36ec04b857b00824a4402d81d323b20ffc3a79179033627ac97d419b9b7615ec02091d907fe1d3c02d86690ee6161c2fd92a10e62211c2bf857d26f2130425d80a1001e066c6808fbe812f016c334804506d21a143eb8d8d108e025c80b86258bf6383a308c5fb0e620a9c54a84c3093e36e473e411d8f0e15946dd805b0b0e15a40e98db10c4a0d4c02d82bf03a61fcc3eb9263040e04742f886110bfa4c4c2e28a549b631654490890512760cfc3c38fab0af627da52ac0990afd198e33191c10afe160c27c800e8cc704b452a45c187b6198c17942e385c61fe46d885c09cd309c45a04d03930a261c68189369cbb48444cb4e579282272c34c8cd09cab3cf4672c4af08e6123c6f88ce50a71390640b897e93f70afc4fd4e378d861c0474f863c9c1b3d246e44def8f821f0c2108c30858b0b1449b88fb128e24cc9a58917222624e2162c3751bde0b144a54e058e9e007a6fdc57b008137be47d8937127200a449e8def0aca44b449d4def928a00a449e876d0f9625246dfc58d24210b1647d89370f4e0b1448b8c25128936ce4db91a31999354e1de80331b7e0ef44d381f11369339665088bb257514b6837945b0a59051e0a381649973054c1cf4ca38e5a4d7c158895a99230a2c9444c8990a2249a62ec95b1ee2257261cc9b71ee2) (ReplayFast.packedGroup 6 0x1b144d942e38b9e30c43618def0f7a1cbc4738ad10f9636e452c8029074a0ef41ce822f0c42392479d88388393201461b81c90286392447d8937207e04147ae8916839316340788d9f028620142c681c903fb250c64e898483931cfc5cc41438212278401486c30076050c8d48c84834f0d947e441438f9628cc6a390b70ed21dac191814314ba065c3f98369130e0104214895d12560a1c29e863b139a1d445de41439a8e0fb451987cb003237bc6188417231904260e4810913be010c25687a701d200ec2dc8143034e17cc7be8a5d032e143402041a78f4e072408489df0076010c2568143235616e40d38973032e1d9c7be41a78f4e03a400c850d14ba47a20a1c1c90212277c02184ad0f4e00ec2dc814301d2201478e87d12441050e0e4810913be010c25687a701d220142dc8b1b039204244ef87a701d2010c256803b08562a5c7ac81a703ea25cc36182c718e6159452d80eb0b5e050c2a441a78076072408489df152e010c25687a701d2069c0cb80410b7214320d3c7a71efa072408489df008612b48d585171a1e3332084c1fd2356072466687a7034e3df4057810912ba0b8c2bd84ad1962376a171cccd12e20102084c1fd2356072466687a7034e3df4057878701d210ac171830b166e153c263810885c70b8c1ac81fd2356072466687a7034e3df4057857b095a0efc2a78ad4877f00ec3b742e383fa46ac0e48ccd0f4e069c7be8f59294a0ef44b9857b03e212b20d3c1c90f4e331c0fe91ab006633342158ddb0ab2120417184c706d220cc2568097034d0b8e3d38cc703fa46ac0e48ddb090227542f78787235200cc5b6860883fb1e9c01d81fd1eb207244ea8ccd11d2219c4548ab906460d641b2895d1efa0ac420386a283fb1e1c3d3803b086a027a0e4c7a7007607240fe82e3235612642b5876906e21f5a171c6c70a4207244ec87a7100a203c66c8cc6848b17f42ff807283fb1b1c0e489d90f4e07f47be8a410da61b5440282452356203c2aa8d9319360b8c1e083bf0d5a1362171cff3011637ec4da42458f4e07f47be8a410d8e07244ec842b0c2a0914494833f2352331c32c81b109d60efc4cb86c711ca218c45286d30daa02cc2df87ab0f522072122c7a7007608120fec7a7148207f47ac86c70392276401d83650ede153c77982451252233c26389b4848b07b43d38a411bb6199401e8244852f199414b86af17e109163638ef31bb600ec21587a7148207f47ac83650ede153c36187df095e123c31a8e290e5e17fc9898cc700e612048d541fd8d8e07243d3803b086a1f5c0fe8929048a3df43f993691849091636381fd12520724a5f89d883fb1e9c0e484350fae1b1c4ec842b00761a147be8c871e3a46aa0e4c043039207f425685b90d8e1e9c5208ddb0abe225a0fec043095a00ec0fe85b903923d64363880509320d7c44541fd808610ac0fe81c90d8e0b8a0fec043095a46ac0e48f590d8e1e9c52094492061072602184ad0f4e00ec7e38a5d06e23df452081c91ba646aa0e4c8d30077091428e86c717ee091426b8f59039200ec3d3842b198e15945488a4d12b63df43a7874303f91476122842b039200ec5fb84d71eb21e9c6638669100a275407485ef0aca2a445268f7d0e86328a26bc24509ae1b1c3d380e9086a2fdc02184ad100a16e4910824509ae1b1c21587a70cd203a40e4803b17ee010c2568cc70aca14747be8743260e2d0c8b285fd0c4603ac2a4451d832e07d402044d7848a10ac21a8bf7008612b42dc8b19100a03dc44541c997ee010c12284ad08561c5438e8517235607240fe8b1905c703dc82941fd8aca19a48af8a91149a311c982849f0c464a4a0e4c24517ee010c256851723561cac38e842b1bb61e9c66386690c7e201436386db0db222a443388e9199a24ac01e856509ae3df40d8833f03fa08041718f591522257420381c90a390b8e2dc855f052a0b8c80c8f0889af09145fb8043095a145c8d585b90aca1c740cb8041149a1432256c9b70d8e26d201dc245235600ec12287a708562fdc021874f01d21ea436389b5132e256c07b869d148100ee12291ab0f4e00ec7be8543048a10ac3348929132e135c486803d0ab21e9c663848117ee275431f86c3096212b438086f9091e2f342f592491c6e071c199834503f6256c7ac81a507b62fe22a1c245235600cc3d38cc717ee1b1c66689990ab212042a14b19936a16e454144d797ee065c02082450086006436389b509ae07d47ac44d7848a00643638bf701e21f44773403b848a46ac019842b0cd22fdc169876709ae2c643e8803a89af091421586690f4e135a58ccbf7008600ec6f483cb159b35f45ba403b848a10ac33491ab0ece1b1c49487a7198e265c005890d05a62fdc02180f700751d9e00c92548b671f2c021886d06d2309c56b8c05235e34c2122c245159a2fdc3618d47146630c420b8ad10f9637bc0208c41163216cc00c8f9d18de39243b38c8895a3261c4c286c5130529a63628929149e256a529cc25124d1d9e36293348b672fdc3618acd1a8e28cc618827d050e105c3e58def048a18fc022866f011239ac1b4821d034a16cc37dca53134916ce23e8b191a7e2a0223ecea7133109165fb86c3159a351c1f68a330f9619a46f78c3100823dcc1228999123e264c4bd8851127231bc6128902848b2fdc3618acd1466))) (q (q (ReplayFast.packedGroup 6 0x148c7498c210af6016c30891b6870b04cc4de8e5921fa2722001c003126224544cf855f13c2199428787251e79000e498899f122a00f42af8565000614342a480d3070a18c44c64385a19a16d42b2854901da267c2af8a8f06b21f4455c89e1027a143c33791170bf62f0c1c280eb215644bc2ef450d8006143424f80bf149604f2286c915133e24c44e986530a19000e2b28515000643342a4816d20de4ada001c51512622ddc4e48915133e00f40018fbd0b4e16744f389bd102e2782001c48f133e24542af80028a2b145428ec565219a15240b6852c8a2b24c45bb8915133e143601e855f091e3aec4f044d7a37620dc2538bd0895b02e429b448b84b61a3a23ec98d13ce24c44e481b111d51166346869109f61312214c39b083a106c00742e38af6418a0e4c97b156225420a1ce01197504f64ed89e1027a050c4f380271392205c4de84c71262267c32c91a4834f205c4de414393b6050c4d789e1004e0224498899f0392274c5b78a912462258a0a1c9af13b6050c33489c905c6069a0b0c7d106ca0f6c22c846102c228d40c342e3926227847b8894b16de29320d3c9e10286267c33489310c7e009c7974143804e234c10289e1126207244cf413d93b6050c09e81a71d4a148472c89e1004e267c1718915242226343e88ab516d50b8e4cf810522be24c40e4c8011319069e9a689e0827b276c4f0915b0279050e4ed89c90bde278434b814313b627844e486970cd253444e94143926239bc4cf413d8052010c4f340fb868a00f4332817d0abe143c07d8f3d242202945ea410986be126201dc72f0bfe17f40399312804f050c084803b004e0724191835906e20d941b78b6d027a3c742b287cf0fa211344ed8cc7133e279c48a8541129624c42af8df30a1e00f43f18041137a12bc24792be827b069c01381c906e200ec1ac836f06ca050c08486c3006636c458190df0782239c80480410fc604f20e4c03b1572009c7e381091f924792013c8050076009c55c8b310ed61dbc0e480290f9646a40a1854f1f5600cc171890512fa0bfe908898e85c71e2493f41fd8c6a12842a387c902d64f3a0e4c03b004e2ae40848b02804f11f421482e300520bfc7d581c903fa46a4744848b004e2a92245c9ad19a225f223ec369085200a41718eb302850bfe1718429005207240d3803b0d8631cc78e82ff0e5e17fc18880991b2201cc53b87bd126a2d04020847d09162fb44a48bb912c1122e9018f5488fb340c4c543118aca352c30e853885ff00ec21481c9034e1b0c63986350c6e0bfc53b85d118621cc42eb81db054e0dd217fc5650852069c01d86c318e64a4c0208637038e0b8c01481c9028607f4191880501a60c4423e8d9103ae0dd424582ff1316247434c8e4085ff0bfc4b089551b7e254217fc3ef05fd122e47e904d05ff0ae417f447d8aca069c01d86c318e6352c921853888530b8c0fe803b028604244f387d71e3a00cc9488b9885c707f40d38143021200ec36182e306a60da41e0899f16f2331c28a8b0287830c3c3e58a331a8e42dc579853d11110b8e01d81a705c60c3c8c185651cd50b8e01d810903fa050c4a58cc70d2e17bc4cf848b1ee224c41028bcd135d07260fe803b028604241b9836b0ad20724187894b12623dc44e441c986d6042440281c91cca252a0e4c37306d607f40a1802903923c3448e41c986e60dac0fe8143039225244978f71138d07260fe814300520dac1b981c912463c1c77241fd821200ec4ed8985005226d40fe836b0ad20c3c0e489d883fb04244ed8985034e1b0c402890d05c6250c0fe89d91a8e460c1f68f53008107f60148e5103f90b8e48681430212276c01489850d860da4494829b09ce0fb46a38e7e834f050c084803b0d863ac40d38db90f9628cc6a3876b07da0b8c36283c11bde30c4020841728422b44534836918a90f0608481431d62069c01d8db9077f1f2c185c5690ed10b8e08481431d621b0c0d38db9146616d401d87cb0ed200a44d982e30ad61bec776847c85c704240a18eb1034e00ec6dc87cb0d86351c1f6876b12160b8c568830b06d2294a185c10902863ac436181a71b721f2c6f7810902863ac436181a71b720b8c6a383ed231d0b8e6a38a33082e30c20d3c14302123ac4014803b0d861e1c18583bf05c6239c0d3885d00810efe0a181091d6200a4185803b0d8a0efc1e08429006612b40d38fde895b0efc0a186c515a200ec0848eb1078210a40148d5325b23922214c49900aa0dcc1af9468877f050c0848eb100520c2c361880511ce2b441df81430d8a00ec21492d9121910a6361810902863ac44738ad100521b141858e5c8783050c362890d02123ac4014830b0782397456843c18212050c7588029061600ec36188e7034e39b402042e393960b8c568810902863ac401486c50d320c2c4028c9d1c922a6467b896e85c7050c34c86c502123ac4014803b100a0b8c1e0836915722e2a1e0cad10212050c75880290616395a171cad1028604247588029061600ec40283c102861b144938ad102123ac4014830b100a10a41df8ad102861b141a982e317e62562214c1430d8a04247588029136600ec55c840780661f8a171c10902863ac43618ad10d8a242c171928f0f910b8e0a186990d8a04247588029061620145b882e30f1d0f0696c83bf993a3922185ce510b1a) (ReplayFast.packedGroup 6 0x181c47688e9043e012c034804d00ce012403284d903da2344535803311aa199418385ef1f9d19760fd860710c623b2303c341066a230415f88c483f707ec2a0c8ed00960134032806700d20124183865d0e6a208a0fdc04b009a0194033806900920c1c2a081a503f6181c70c41fb809601a402680670092019410f84d9060e021404381fb0c7e23a401386970e0d07ee025804d00ca019c0348049060e181c1918541034a07b4042808103f6071c44785ff0bfa07046f68511016e2a2c45c83331189223e191876f0a9e02040438639091e12bc468480991d2009c33288089117233441bc3bd111d150641b88c1111223b447487390a8120de41b88ed1113087c474804b00d20134033804900ca13640138085010e1c2434b88dc906f012c026806500ce01a40248307106e23c43998f831be920de41b8323068e0bcc1ed88cc90bb386c3c448239f06464a333c66711a1087e10f88f1010a01a40338065009a0124043804b11d20c1c35386590e191a9635281648c0f197c468454186822ce210fc8dd043e17ec2a088ed0c0e23344118339065a2172411c21f0a8223b430388cd11d2196404280831046065c464843f111e0fd41d291fb010a021ca298083010e1e8c3cf85870f96000c2dc85e4904723a432c81ed2269181e7e390bf026629741b888d511b223046e988b88a8323a432c87350a82233430391f306960cd41a088b9118a230441183db1d41181e2fd8607066a0d0442ec8c519c22302303c541119a1f3447a873511d219646c5454191d20d1c505421f843e2224476421f90ba181c19185fb03da0d1c1a583350682233445c88c511820f6c823907b057e0bcc5178c7716c6087c2a0862720f1222642e86070bf62224460888b19c22312445c1ed06660cb445c88cd20f628bc60248898c0e218e193833f118a03dc45c485d80960134032806700d20124183863f010a23c4474838511a1181e0f6883711da2344023860710ba218c439c5510abe23548e688b890c7153c52685510abe235426488b890bb07b431f91348c0f18fc04280811d3e23a4025804d00ca019c0348049060e18fc70c88d10bf60214040808715b212bc303848f0c7a1b0c383483780960134032806700d2012459e83068fbf17ec24f863d0a8a35e42a445418bf618f488b831c843f17ec31481e303ca02dc00784bf0d15047608e89c8834f06dc97b821e823b000c3ef89e480a70a9c0a24003800620dc71a89d3106e04740018205011215044e485ed034e014c9fa41a793c2000c41b89c90112069c4f34837823a000c4d78b55137a39644e490fd133d12a61b980c51e0a3fbc50285391ed246e21c2c6a717e1047650d811d133e26bc1c289af0ba24a4496f411d823a15a441b411d8ad2267c4d78003122a4a5402d89e10952047241bc915133e000c41b896303a6016c94a4837922a26340be8bb912f215ec72c811c8f17130c36742f791c61e2a130c2bf117e32cc77f40538052000c263805310ba15ac2cf854113c2272415089d313ce1a9c68484730c820bdc8e785ed213e098436c824d106d2176014858705ee014c42e89e1122a15944cf8a630abe143c7dd485d8052000c71a8053805227844e485870066014c09989e70ba232b2029c85d0052016c2bd897905ee161c7a4898d122a26bc4f08f5300a52176014812b0005206e84f91cb1d022ebc53b42f78052000c4e489e1103619a402d859f13ce150435382f7058e20de58a935085ef00a4001881b0cd2016c39883110052000c1ae84c7103619a402d909f07620bdc4a5859f13ce16742c3852f237e4ea45d8897885ef06f415f82f7103b38b4039481b8052000c263881b0052000c02d85fb03ba18ec24f8638903700a400184c713c20d744e485870b3e16744f3876b0fae4ea458a8c10901f1f5c34245078a0e16dc2ef47df988a267a3c7c78f13c9086610c89e513c21e3e4cf87678cc2420a395c99f188a2722392c9e514da2782125c5bb04951c5629b85391446121a1e1d4030f3900763fb804f10361fb400e83c28243055c0a981210986028a37dd34526220c6a36dc923127a32dc4b546d9817214e2351c0170c06116234ec59f0f45194e93c933e8c7702fc3984621825e160c9f886628c3b10cc2a185b922d6056c4d945f396e62dd22e8d0630af62c522a1c5b9136d14364a78f671b91135e367873085c714dc29a80c3145e42c209ec2e31c5d000e001850d135e04f407b847d8cde042209ec963008e000c28689af0dde252c4cf893108fa279c8af89e1131a199414d813d13a627240e58327237904f6498915f131a278414d813d0dde252c4b1832709ae0104296cf492515135e2fd915f0ad2207c949824d093e43345b08d1502da1d8c0a6886f023221040618a2e88fb011c001850d135e1bbc4a5893112c60c9c39f84d708fa26344f089c90d4e37cc02087bf10e511f602380030a1a26bc377894b086a1e1c23e896289af011c001850d135e1bbc4a5893112c6267c4e98653139206c42f684d68a2b03fc5f5450d939214842869291133e145402d852c8a2b24c45bb85210a1a4a4401987251c8627244f3899f0a2a14b687e89bc8a2b15ec30892690081143629080031262457c09e898d0156258c196850d1cb215ec02d8611008242644a583a71b8d143609e85210066267c2a889c90e4a)) (q (ReplayFast.packedGroup 6 0x7f6a058546805b0f6c092802d1651046e3a9875b150a24ac42689c280630f6c83d93ee805f1dcc8fb402d88c2098c092402b915200ac45688910aba198416f402b8062223413c8879005a21f41a28891113a197c017802b03f900b6018827910f2046c4508209112200ac01686850cd2074c4408f1d053222bc44a4031823622841048abd11222274015803110fa197c146854f0aca3c8c44a428d8412224444e865f04f221e45738881067e203213cc11b11420824448889d01ee15a4637888511020a3443e832704f10a36334877084f3197c4064209913a046c450802f005608243e888a9111a224432b827901ee041444291e710f909e6454889d1122195c14688788413227445882090aca22542ca827900522264454877719b109e645888950b2a174466c88a8841322a408d88a1041221f413c88990a5622c213cc029099e1f5a104c8b1113a046c450865904f222343e788b511220c1c43c852b1132070c1c383c11b3a08221c3c89d0d4e0e1c452452b902e22721e0c7cf116a046c45085fb11621dcc44e86a70e761e242958587112a0e1606f8fbc860f2244146c55f05bd09e644e88b10d4e1cec21a87d70052369c44c41298abe18c208dc27902521d44442889d051a21f4323811b06460d4c4068880823709e4094874d116a00a444c811b156e22542c490fd11210a3613c812902361d444428ec500620d744548ab718f622442878cc1112909e645680ad04f21c4c448864f274d09e645688910ece22a20ffc3c505822a1c13c8c3083af0d6c503411b9152075c08d88ad1122157416f41d78236075c45641fd985e22a20ebc64f1121046e08d88b50e9a04a644e802f0062184c32288908237227401487cb113222c440b88a8810f13f45c184a2810b382c3c289ba810708fc11b8129023e12e4031408180f201ec2148e3880d3046c2b9406799b22422032c96119b2255a026c6690bf61b849508f4f15f218dc0eb85fb0dc218d401483c118e630c4885914903fa29642168569008249f47d587750ef2496c64d9246809730c446b4049810607fc4768081117a01241b48373118222e402588f10112016c14688d88097020445e81ff11da01241b488c106461784445404983fe23b404088bd010a01a40338065009a012402580871572022431f88f111a20c1c1c288e8810f020c0ff88ed11aa016c46c8589010e23422f0c06500ce012c0348049009a020c42f81ff11da020445e836f0bc223d43e7830711a2191455b88d50902154456c45e18bc223c4474806500ce012c0348049009a020c42f815b11b9178604088bd03fe23b4044813322be23a446a88d9117249cc46840838bc2020c46a45e18cba1e9c04088bd03fe38d447640838106020445e81ff11da20cc2a788e900d2019c032804d0092012c18388d10902195c56c40838cba020445e81ff11da0214041832306de0d7446685e11189197604088bd03fe23b433488f523f6197447887cb1ca6305445c88c11e3a0a3232ec65d119a199c0ff88ed010222f41918369106e2302333c8d123f6163433388d5010f020c0438c648ccf07fc4768081117a19a455c465d91ea07fc47680811e9e22f2303c36f1f9117861fd843e8a83048c03144d98ef61ec20ffc8e91f0607fc8c9873511b907fe33088d0810302042a041fb858e42ba0fbc2bf07b646220b1c2bf11e502060fd88d10102235402d88d90aa216240fb408191a2020447888e903da058c53588b90aca293407d88cc82c7230426c81ed008e0194033804b00d2012402681fb10be020447888e90c9a457c0a681ff118905362b58f1313d2058c0a644d991a20194033804b00d2012402681fb10be23a432688b90abe159426c428d80663bc446a421b8b7228f2040c8e900ca019c0258069009201340fd885f0c9a020446d88f481030204460878703da1e9c8fd858d03ee23440238872810307b402388e905a60194033804b00d2012402681fb10be19340ff88c501020a3476b806500ce012c0348049009a07ec42f88e90c9a07fc462828d0102020c043821b1e2214d42da85870bc90a360328067009601a4024804d03f6217c474864d01022344169808311720a3446a855f09b3325456c428d815e2caa040c0810106153c2b485651172235419f8d5083ff0194033804b00d2012402681fb10be0214040832703fd087e0ca81c083f72344474866503f6230430387e483f7087c0fd88ed101223420fdc1fb057e231416088c90c0e0214041828d10c62332146c28d06c6199c0fd82bf118a0b04464804b00d20134033804900ca087c26c865d11e20f6c2f083ed07fe23d456b87cd15f917860568085010e0f6c2f0879f0d2a1c3447445e18f9a23d44f588e8851b07ec15f88c5058223240258069009a019c0248065043e13642f0870911e2208c47680ad111223343e688f5051a23a2444c1fb0582232415f88c50c0e0214041886387de10fa411c0430fa21f2c46c88cd11ea1d3c0fa4709809601a402680670092019410f84d9010a021c41188e9004e1a6438445e18c0e222447688e90bc223c43998b388bc3222445c886303f60a9c303872f0bc1218e4768561117117860408083010e03e4069849f1d3215349dd85b50b0e1782411c8ed0cbb1ccc33391f30c0f07ec32e88c1057e231430383331171181e0fd865d1182) (ReplayFast.packedGroup 6 0x26ea303c6bf0cc224f445e89b30cd2181a45ec9b713621a9c35f893d02b6000c3e78c4e902715947de87459be216c235fc2b5134226c41b489910d7e02242b28ab9137626dc41989b302b6000c3e7897f2422241c264913b018a2dfc10b84db0b62055c17d46bf856a35344d042b5856a241c4db8991136215a46678c5f091e365215ac6bf127a204c4dd89b7117a0ad43a248bd9366204c4dd89b713621afc49e8741132212046848695180a48444bf4813932226dc4d886a70f0e148445389b31ff648447a7897e8d7f02bc4d88c5b1321181e4d889b70d4e346c66880030c0e25fa23fc40508fd0abe23582ae8b83248c22d8990828726cc3a6814288f71b34400445b936a26dc013866523490f961ff8cba855f126c9ad420b882a334c5478d47186214fc14482ae824b26e44db88f71bd2392c00184df19020fb420489550e9e04944f589b4824b392c6f484df190210244aa8197079642fc75086b909c60544092837121b904363ce879f02ae35c41f2825b05a21162054ce7d0d9d00863e680211ee62bcc847944d0f89008601087cd0f421e7c01480a9082e04348478b7d1afa27b45ba410d8f9a1e7c3d080210152106420a8417211e2df42a68513019b03bca2d843681531f3455189d713ba273c36285f50152251c1a6836112be2f2449640a98f9a2a8c26f89c5139e1a546be86bf04c60434054818706da5092054d4391e7e1f1a010c7cd0f42161c3cf86951d223a844e281510042251c05489f3135603346c28ba4819b00a44dc851708b6273c2f68d39175624b41b6891081531f346888497081e513427c84fd0415008601489b90f9a3a444d585170f423a840aa813b138a161c3cf869513ba008498689ce804326ac01985ed0c82182423d848314fe069417d836306c20334488892d0a4e02a4010421382aa0f8c17a41d18cce204c0e8416186a607dc3e881610426170245cc9610e7e24ca45acd0517d5226644c89129163301c52b8ece915f267439f8938825300f409448ad8e7600a47088993006615949409211130122a605f80eb1fc9229674b8bea9143136c44ec8590a39225e2b291be8e271c4c7cf889691331cec4844897937e1cec4e84895806615ac901836b018a126444a85370a72136c44c90d5112e34aa44cd2030066031444a856b0a6e14e426d8fff0e620b041b58499140a21f42d8907f112f0544a0748958066480c1b588938cde1262439c0411ea20fd443948918f8a20963748c308d6b1b0c3668d470005122e24590548ca7194c41286b4911f1a5c4c0485f8fa23b0442f488d9f5a174a445cd2314ed22262e78546910b03146b5879906cd220656b87cd060a34c243ec061235921e64c98743127121ce3a1893690c73ffc2d3853690bf058458582631ad521360dc9266906f0f6c05d87a290470afc539436786ce40ca406c0730a6d1ff62fd87fc90134614319c0330e7618ca3fec6e30d251fe64ef873f12891ece3d989448fef1e5470b8a2e84d71e8c1358d6a8cc324f43a189b08c672604484892501f6264a237c6951781117602083f51eee33f2228c5b50b72306c4dc440d884a2e821e3d39f0eba2d14330892a86ab1f34549879f0b4e299a195c16d0a250c4e3a98b810eb908b6709875c83c3338476a87c906420d3c31781e88243009c31940f380fa0d542f88b24819701e40968121002e03cc06582c126fe05bc2c2846f0e61032e0798121002e04b406587870b3e010c2bf80f503c1032e079812d00f2032c42391d52199032e07980cb024204b403c88470afe16148ea858708de2d0c03c8847005245bc9018aad0a8a038c2a7940524dd03ce09080f309861804116909f046e4a5c1348fac84af161c42e40cb825a0c4c2e491d50196057c2a6417193ae250c195895a819710344b2812d0b9215fc2ce8bff2702095c18980290b3e45bc901807b0b0a34cc1e385870242005c0b8845d08ae0c8c08380cb0a9e1d942284107820e03fc29c445190ba1142189c40d024204b4261822d20ca427c11b8bfe824304b4090857f0d9e4e04740831302d60934051852f0a8d048618986cf02de05b48e5812104590c4e367807b062605bc09683a3185a16ba319c63313ad0486096839d1d0212ec6d0812100c51fbe3a68dcf0639172e07285cb211d1f9609785828fc33a2c496945512bd0eee449868c84a30bc4176822682f70eec0bd41b59b6e2692024c4811502182412881b4803b012400e402b8056012471841ab809206aa09fc02b027d12560158049092906d602481b48fbb00ac972400580560124002450b80560124285429d80920a72149c02b00920a4a1dac04900560ed2010c02b00920082059c02b009202ca3b8c02b1e0101ae015806a8eb700ac3f0472580561f72384c02b00922862333c02b00921ff232ec04900561fe2329c0490fed013e024804e8c8f012451f463180921fba2f9c653008117869cc89cb0c96265a2b9cc07008114ae0998a5f18d1133e6ef8f1912490f065f384d50d450e1e34984f91f010c1e39289c885bf0b7c4ba894d12f225bc4b6897312361b3486c42df93e61d744ee89cf13ca257c36683ff20cd0a361468de315dd0a3634984f90ba63e0403c801703cd06ce01483db0f9a17ca0c1c95312d233ac6034085810a06ca089c18301c6044a13cc1650a91082605b940b0225))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48e4960418f8b3e28249a793ef0976299a0a1d0bf170104ee2d38d6b0b3e42cc8568cca810b169c6b5859f046a1a8a024c6030db100764d880491246050c4db818f12fe0a6c00e89b5004e312200ec049031e038404289bb0f9600746fe881f127a2e1c020401d936e0124491818f12fe0a6c070808513761f2c0e0879f0f422dd435c8155003a24f40cb89fb1c4601044aa836b07de139c483401d810a26ec07087cb03821e845ba814b02761e7c34a89a1136e0124491818f12fe050c4d8885703620ce427583a70772010457b89550c3e313441d801c83830124491818f12fe02144dd814313620e940e086950d6e3abc49e81b1067213aa0e0c0491246063c4bf80e1010a26ec3e584d114c204dc4d981c1127a065c0208a4f03fd07064d880e1010a26ec3e584d114c204dc4d985ed074a26dc0c7897f0286012449181c103ff35244aa41c186720a6c7cf843907da1ad20c7c0e1104e012449189b101c202144dd818f187224f20d4cacd0f3d063e602885f005a06ca042c9b701c226c43c3873b0d4e06a40ff8fab010a24f40ad8b92810b1e1c0ff8fab134226dc4d8818f010a33620c7c18f01c206a44db8049124607044d841ff831e03840d487cf136e012449189b11d82241c754893d067e37cc02081c191ce1b8466e89b2835325fc0248923136226dc14d86a702862fc44c8418f809217020adc3650f9e07fa0a1c049124626c432f8990827b0d6456484090d4a4462070c0030092248c4d8804f1342038440290631d0a42fc4db819712fe3d3449e81b1027a26cc9a4895508fa050a09ece85032e201440f90bf0e2201245ac818f1ad61e543cc823710820f0415581c104d5038607089b6822f1cec35840e1936203844dd811712fe288409e893c822f26c407089bb0d4e04f45188049124626c400180e11376056c4d98f4d009e26844c8850f022e17ec3988b4309ae06a4483803d0abe12bc79e848f08e602a425c88128353000c4d889bb02b626cc2fd8049009e26842b58f47093e1f7c86681518c520a3209ec9910092011c00180e11376013c4d089b10d4e01247a6892310ae1bbc0598906824b1b4c38440b38abe00f428784af17820a5c75b848f09da2b1405941178092116c49140e1809e268407087d1217e26d457180491df2248a070c0491e9a013c4d08923136225fc0928955027a03840cb893d0362045c0a1c90715ea264208bc04f134201242b58116827b012449183450672241c535893c81c3000c020812512aa25fc0708c031365038600190b900820124491897f05360384945893c81c3013c4d080491246038409e412592fe000c02789a10092248c1fd81250cc229ac09ecc25120d0496024800305fa248c4bf832d02861d3c4d883fb1f2e26d42fd829b009e26840928d6b0d72309421c8907074a29ac36d9097046e210483b82ab043e09aa092c0490006248c4bf832d07f625fc0248923000626c47cb89b50536013c4d08c250872241c1d2856b1c2e4fba027c0030092248c290804f12aa04f44db81510b0e04940cb804107fe0c24016897f184a329c48383a506d61e8c9f786b90182388a092c9b10e82161c0c789b7009225543a78923127a1b6c193812512fe380414d8b2d0bb210fa0c7c9b700923d344aa892313621c847428197024a24f44bf81b10536345c1d28e1c82a326c40a8872306010546001813d136e013c4aa874f0a4201240d4819700820c24016897f031e0f942b492d91c7a15142da8092805b1f441b283db005a3edc0a88b74861326dc4d889b5004e43b44c843019ab6264216acf4b060106a6001813d0092013c4aa874f13621d0436d81251c0225540248923127a0c9c15885211d9215a486f41258ea61f44092413d9376148409e8fab136233644db404f8a42013c0d442b5833649420d5cbb31bc9013e001804f0356457c17041ab832e01041a989b7031e25fc0b08fc6831f241c024900d1245029e2aa87f4809f24f44c885210092248c4d8800b120e457c055404993221afc4db8049056a161c4d8804f0f96013430380271979013e460897f000626dc18489a1056a164c2cb89b110ae013c015c5bd0b7e00aa027c8c112fe01243348f63120e05f418489a10aa22c7c4db40498d7e26dc4d889b30c8217b4460897f0612268401982b50b0e07b442b89910902143c2cb85930aa20b543e580030d9a32f434a86ab03561e8c02783a50fda2a0466784b11afe063c249803f0092029c39242d58d7e26c418489a1090226dc01982b50b0e0b543ce48c18d7e26dc18489a1056a161c4d887d11c0626d461a89908d7f0c247d582b486130c2448389b7054226cc4d888c10006056c35f48c18612241c03889b7136218fc4c891af0f9626ec3538bc10612241c8d787cb056a0a842c386c3004e22f67de8d4b17d6037c47091f48ccf00fc3f6866686130c2489f88bc8c0f26c434a86a70f3a26ea184c0f10c0e24f41b48045117a2304334910f06122e1413e935c918326c44d982b50b0e02247de89bb136e11cc69b48bd81e20ad42c388bd116b3ef445a8d4a917b181c137893c8c0f0ad42c380890aca3ef46a589bb08e6029430389b3136e26c43a186a71a11181e59b883312aa0c8c1b7902312fd0ad615a89a10c0e22f44bf836f156d22f615a89a10c0e46bc6de4607856a268430386bf8112) (ReplayFast.packedGroup 6 0x79480187df16d10b762fe892f007a4d940e383de8397104447f85f10dc638520e1c049133a350c4ef8f37125e159448981c306ca1ffc077c5450a9205b407741c3925e01244b0813713ce1d3c4ce89df1e6e1594901921f0386032c0e5851d0a9216748378d4a8397244c2af8ace838725241589203138e48f4497804912260ccc4ef8049122604dc4ce82dd22d602946a581878b0e3ad2079d2cb00e501c609b8cfb009204dc2b2807100ae19bc64c40578aca131c1028c4b0762070c30b8057114a121442c9043110e061c0798e44838715947de8b8f0b3a0afc0a24071826e274402489df138e279c45a859d1e421472024c56b039601c415081c30612131c71687311eb60122184c13719f5070e0e582a1026e33ec0e58071133a0a8431f813713a21cbc4e38d0113be37fc2b584c703862bec24785451c8a36ac23792e683f32b9478841cb83f2072c22a8eca83f3072c07b81cb021218fc765835f138e04dc4f38dff13a234046618c9f057e03147828ded1ae62e243f741cb925e271c09b89e712c207e44e881cb1afe277a146c2331f0107e65359203026e279c4b0874f03f2007c4bb84590ad61d4c39b87bf20c645ac3d686c302424a4c184849f051a15120fcc96114d62524497832713be271c91e9203026e279c3a7856b1316397c90f85fb09ae07e40e387de88b315ac3b48f4708ab04dc3eb4453922625844a4832925ea133456d444f826e26b402d8ff8889b3fe44d6443f898a1a3a1fec28115dd0826104860119ed0f962f68f9e832306440f4436d883e1af2077c0ef28b6144209bc99d138e0db430a81370f9e209c8d483dd114e26b21eecab71e3a0dbc3374137805204dc1f2836d0c2a277c4ce89c70cae350c1c2870301bf159401486952352037c37386e9001e30c445290cd1f7a2e3c5e9900b10fa38cc67b905a81bf46a434a8029117a037c2b283dc87cb3eac9094385804e1b0c0148565117a21f4a3f838507bb136c26a8b8f0a721a2c719860100e50e1601386c30052037e4098fff01bd0db64ef899d138e195c6a1836d004e0f721b6c3e50b0e27441b685fb0dc20e121f2c3e513b20db409b89df07fa484a209c6ed1e3a30c431390cc87fb27447a78ec287cb04dc413921287bf24bc4a4923d0e1d0db64ce81371226157c01480331f5649fc4d64137826e387c4c54137933a00a409b80331f5626b42a8927e826f04dc4e8836d133a277c3258d43004e277c1eed1a90e050db609b8307860e0c44300860301710c1e18380df114a486a183c02910263ef403084d528fe1a2c97386e71862003c0718a76826f277c21a899d1a860c1c150856b125e011c4e38b79099225247b889d90bf61b8406f8d190d2a04dc7de802909aa1d12184d12b25250c1e4ce89ad0aa200a47d5803324fd0b9603c842326fd0b7e5c88630852f15ec12ccf15202d08d67929110844b05240b24147874a0eb44fd8041083e2bdc0a38ac6843f2f745e0891e83d7261c198895c828742fc7488a43052e0f6c15581430f2a28bc35b86b9018e411c0f590c1006107ae063866b008a087c29d8ff7090e119423380170d820d840a2823508aa089441681ea846b05646978baf1b5a4a142a6421f9c56031c90b82fb0a760a9c191836108a611940ac82df175e20620a1c29705560f6c0a18a43217e1a743d1821f1ad60b9412c81f705de0c1c66f823506d90c1e715830685df0d8c43842e5852e0f6c3d18d6b14860bbc39782a70d1a1a4496b846709f6003c8d092f704fe0bac172853908ae159c43242ef852e0f6c3d185a71ad616a452182ab0d3a087c0428143217e45ec0a2830905de411c1ee83df19be08d611a854287bf2f6c4f243dd86da27944f089d325864c221b6ce2b0b0e0db44ee899b122211d44dc436da3261cd497142ef80e61804346869125ae13ec0c3800f25ee09fc177845686130f6c3d1808514863a442238b6700e618043468691234240ea155c3db14863a4485f82c107720aac8b68d6b046e373474e844716262d9a155c2c11d2228bc35b8e75018e05142238bd716c6366214bca43217e476c184829707960ee4155905f07b90aae155836d0286464a1dcc59f27de049c766878b0cc50a5e184836d148642fc8ed814307720f7c14b84e887bf3a148ed83dd93ba273c77e89b887730c240c7804506da42fc0a1859f07721e8c0e08695232627744cd8dc3139d0ee6748879900a2299c22683df148642fc8ed866b097641941c18b0d1dd2070400f92231402505a1c1c3dd089e11348144309948642fc4f289e112961ce4184436da17e063c7154309948642fc3c742978e7224f47bf8e3e846b1b345bd421f9d463a144bc418f9d22290c85f85670fee087c11a8d6b0b4e167c3cc8301031e0aac1849227052e18ea184d0211776161c00f922312ce285c6454301846e4a5c22c9049097e22342a242aba17e070214bd22723b6127c50942359d221fdc52190bf0f4645b4222844d0286063c1c183fd244e070400f418f843e063c3d185350a6e299c24284d301723324348418f86da087c0c78a431d2235ac2d380850f320a9411a8533017209ac14b800f0ba64684973942f209203f42a5429799c6104c168426b8936363a11ac36d0d36044c11a846514260b4211ad40b08b208c40078c430a8d087e300860303ff02e443186d88383)) (q (ReplayFast.packedGroup 6 0x20ba14bc7770b2a1cf42f685170e5a0ac414b425983e204fc0cd804f005200743bb85170e7a092c4ab92cd124a359c4e088271b0a260452780411bde1ba4600424b809e00a400e85170b2a205c00c8ee083e301bc027802903e200720f7c06f009e00a400e81ef03e326fc40b89cc83df013c0cd8029003a1d4412f413f809e00a400e85170b2a24fc6ad893880cf1654033406f80de013c026825880df013c037882705b901be0278029003a092c1c3804f027e00a400e87770dc201bc3b181f1075501be02786e1033604fc0f786350a7a01bc8a443bb8fc626121c3c04f0b2a1cf49868df91ac907be0cd81ef027e1dbc1ba8a9514960b7209fc04f005200743bb85950e7a04fa0f7c04f005200743bb85950e7a07bc3e783870cd21d8c42e83ab0dc20eea1c3c04f089e00a416e86e10bf645246398c31251a0e1a227c44f1ec6013c0f7819b0f761ef4227806f04b1114e70d8da680df17ec8f68637223a01bc52d444f809e07bc3dd87cf005200743bb85950e7a19a43b183ab10ba0eee2fd81f18eee165439e81f10f12493417b83a50d2a0b041dd444d843e1a9c4c98801124907be0278e1f1ca6013c00c930d1c36009c5b6821e833707bc07b81ef009e100c200819b07521f3c3e34403986630c20cdc521009e07bc1ef8029080243a40cd44018dd61bb4875800f1f5201fc307854c87bf43cc61886f5081a1bac1d4c40d06f7128447f854c865f333463189868613261c40b898085ef1ddc6d3878d193a3e348e841ef809e0c245f482f7005200743bb85170b2a14841d581ef154a0602184c2f7009e00a400e87770a2e165439e8787065e1f3c1d4837b06120eac0a3945f0f250eae2ca92b5130d0c260278029003a148418481808753148415f8aa5248d0dee027832f0f9e00a400e87770b2a1cf41bd841f24990dee1978765009e00a400e87770b2a1cf418d831901da14fc0ec800f22022172197c04f1a920962184c04f0052007428b85950a422a9217bc04f0ad220a4072835f0a423b140558a13010e3c4216ec04f04b300a400e824b8eee165439e885c83df013c01482590039066e2ca873d241d05e607b81d2827f17ec42e404f827e000c3c385210ba2165412582d3009e016c00e85b9033616ac02086df1da615440f788310802100c62f85e318a619744338ccd138605e431886b3114d066e02d819b1f5d013e09f824b00061e1c29085d10b2a0c3407b8c7b009e0b7400e819b15d21f5c2ef926307da1ec43da80e90df23fca16ec13f0a421e1c18685d10b2a1cf4164404f827e14843c3824b061a000c2e885950e7a16e402782c98c22217214fc939015e240a125c24b027e1e1c29085d10b2a1cf442e85fb168606860d080408497148402d801d0006092c4cc80030a42016c00e85b90b2a08d662f8db2827f08d409f801c852f254487e8956827f000c3c38a6504a6205c09f42538e7a037209fc0030b2a1cf43c385210ba21e3468d82531326216c4ab8551027d08d614f80030f0e14842e885950af60a5c1648037004e33649cb403780b6184402d85fb0af600dc39882a7046a19c2164c5210af6010414b8ec70f0e14842e8859519b2251214bc5210af601043c382971d8e24fa14bc0030af601044ab8c070b6a016c50e82970c490a7e2ca82c9053e013a164c0030f0e14842e885950b724db487e81c8853f1cf43c385210ba215ec926425f92ba205c4ab4259828e07c20fdc8e70f9e0d6403681fb159214046ec424b8b2216e4a6585b90eee2c1a0e5d45b224d00162908c7b000a162428b81c3933233a44e14005865e14841f78f87009231ec7a981811f6200144ca86850f9606265588002800b213c0be832f07de0ae42c4852100661d446af81cf039a0c0c21d824b0a0e03541d483ab0009060649c893b1aaa24fa09ecc7b027a24e449d90db1aba24fa09ec13d02db31ec48189051212448c6ae413d874e0dec6a7889f22e104de61483cb027901c63618b35004d012609b8049133a01c40e14153857e499c5fc815327a603867f0843680e3012402d813700e205b407080f7201105b62bd805b06ba06040c481dd0cd23d5c78185fb254209645a587d702da0bdc00d40e180e20afc024805b026e279c8548f030c2101c60388569138e01244d6896101c224bc4899187129204dc4f381cb00b6184485440e1933a012409b80e1038711344ef40e18092070c0708045026e06042bd92a1108e097c407877484bf01240c085fb0e6204dc4f3857b2546010433489610e9e26b41b78297054e114a0e1c56900e301c407081c304be24ba0e1c049038615ec0e5c9df026e2674024844c8387070c0f6813713ce25843a7804900660104169801e83870384038894906d61dbc0e189bb009207b430884bc838704dc02489df133a15bc22640e1809226b44ce8551009226b409b805b01c2145c4e3899d1f5633a2038c13712260a7c4ce89df00e20dbc0248833089d01c64ce89c713be195c02489ad0ab240dc497803d1a8612c2024c13700e20124064c669019101262b28049026e070c14f898b13be3cdc49785650092244c4e38137133a1f5c57a8ae92479070e03881c306b22ae40e5849f040e18ac05f8318839704dc0248071038605dc1ac8ab90aca2a3c489899d13be3cdc4e385450a9205b40e582c901d617f416e800f0ba6) (ReplayFast.packedGroup 6 0x3b46544275869a4e8a09dc5a90275097e0a48d1284b305a417242539eca1512125c03f0eb61faa112c351159652a45eb4209858e10a40f8c225074507be145816f0a02003a041c23d046e020c00784b51af61502085c40b021507462048aaf079e0594514415f869a0afc2f884571952057c2e141a3957e20320a8cc45136104ae2ae8b52821b0fe438440fb844a0e6a067c2cd034502ce40f859f021a1b3c310402f854e2e72005c5ed0c2609d40e84007800e258405989630052097c4aa40078166258c3e58007001600bc67840b3801625743d3829701662584003859f000e002c06740b380164b144ac40078016001c1258950800f002c0178953009e2584059894f000e016c64689550a2e21b4a2140b392a6001c47e855512ba002c02d8c8d1ed62542005c02f1232001c47e895112ba255c00580a712a5002e4a8802f12322574005894f000e03ec47e400b805e246400388fd12a200f42af800b0fa225844ae804f0cca143c4a9856501663394258400b92ae25744a8802f001602cc4a9804f186a25844ad81330059002e0958951005e246400388fd1266002c4a98b9f12ba143c2af81511be601040658df912aa233c4b1412b92ba001c47e812b03de254c0278961026632342aa8fa712a2258c287825883df25440178919000e257433288fd007a157c2878f3d095e11cc2478565223e15220a8c93312ba00bc48c89610fa23a444ad8f7112ad02ce1b2802f1232199400388fd1086159469d8aa712ae258c4b086a7016504ae095895312ba00bc48c894f000e23f407d89508257255c4ae802f1232001c47e80a712a104362cf83b90f2e19c2017c02f021a258c026802712ba25444ad90ed12ad04364ae87a7005e19a41028953009e25840869359129d04363d3802f0cd208144a9804f12c2001c47e810d126625449088587191a010c95088471f1648a42bf410d800e23f421a802f0cd208144a989570aaa02bc4a884810a4a32342bd894d1e923d4a067c007116900be086802f12c2255c0f7895c805f033c2b2802e821b0224067c95112a6016c64680cf129e2574003921111f9033e4a9804f12c225644ab80cf12a2229c4138fd6819f2544044824a805f0dbc69d81f0800f04ac2b58007021a1d8c0678933005e253c553805502a220cc41a4151800e033c499802f129e2574095810d0ec615ac553896112ae1a9c1048151145908264ab80cf24ed054600380cf126600bc4a7895d021a1d8c095856b154e2584104805512c63f3402a856b25261efc24f87df02a21512104c12b019e24cc017894f000e015408687630ad607c65538834819f04ac535812b12ae0314003810d0ec618fc2b5883312ba25642f68fef0a722214239881112c100be21a812b005e255c4ae81ef01122582017c10d12ae033c4b0802f12b90436095856b04a61dba067c919000e255c62e82d31f2210d44ae829b0f96082432c812b0ad62544337850f0bf61c2c36190971ad60b8c26b402f805e2882003c12b1d8215ac5978933235e24643b480cf12c2001c4ae866f12ae3dc44ad881f0bf618b4821810c819f033c095856b0ed246bc33740cf805e04ac2b58b2f12663b044a780cf1442255a095c1f11b82254c027896112ba1f2c095805b052f47844aa412b92a6013c4b087cb12c625744a8850f0aa204ac64682599146177a095c953009e25843e8894f12ae15ec021894d0256184448c89331a9e3e44690424b92c6254c4ae805b191a4bb20f8c95712a6013c4b081f10f96092c1b8894f12ba0dcc48c836b12660c8c0d8865904b225341d384eb0d2a44f212cc953009e25840f887cb06e60c2c8c1866e83e3254c125837106e60dac1918963114607c44a84209929e0824499424b86e2253c4ae837312320a6c1b58933064600a4125425386d6094c4b088b9052e09642c38371129e0dac49983bd005e1e3214bc36b12660dc44a7825312c200bc4aa83bd11722a72129c56b0ed20a5c2cf8252852f15ac3b4836b12660dcc48c895718ba0a5c16e856b0ed21e641d2837312320dac49981b10646025405282d685bb15ac187895506d624cc1b9891912ae31744ae91e10f4602142d38d6b0ad60c3c2fd873106024de424386d8852f15ac3fb42598ad61da41b880290fae094e2b5853700520dac02187f70ce202e4126852a83e3253c4ae8919053624cc29081f1191a092e2bd82098a5a25320f8cc5f12b907be3c381ef106a00a440b895483df2544353894f009e254c0178787102e007401487d703de23f407d89190d0a287a0f7c04f12a600bc1508a6b144224ca0d5c2bf149500d69cf80348337269402789d10f963e742b48aa0827f003c2e9854720de2ebc29b85391ac64702037caab131a00a4184801c80cf08fc6cd8a450d4501962ff85fd016e4c4a027c065009e00a4129801c80cb013c014801d0eee165439e81ef104e1834926850f0aa2013c014801d027e01941b4877703de209c1d580670ad2165439e85e902e608245d990d280cf1ddc2ca806724221832032c04f03de209c09f806f033600a400e87770b2a1cf43c383ab0cde4b645da806700ca399c0d5804083df013c014801d0eee16548ad8cd9138104fe0278029003a04fc0f787cf0496165439e82f7130107be09f819b009e00a400e81ef03e2096414b8993138635b44e088271f3a))) (q (q (ReplayFast.packedGroup 6 0x2cc349846b097e43342e9800d88461084006406d8d9e135c05e8689074201b440f90b30f32134c7de406d8aca1b3c26b80bd0d120e84067806d00ce04fc5228421186241242a240bd89ae02f409d87bd0622364453b413b817a04ec6f7419f8f96207a05ec13b09ae1b3c0678011046604fc92c8d6b033e003c0b59141017a28bc9f783890d1d067e14191c110921a3a09fc0cf002208cc367806d00ce067c2b2842d027d067e367801101720344051887d02d6074463a413b89ae17ec06780110166108c96b40cf8276033c2228443156d04ee2078003217e0124085806d00ce00747168601097e0e4c3488695214e0b3a067c10b0d9e135c1d082370cfe1a240678310826f159495b40cf817a36440318a7709e613f4067852f2575033e2708531257501b61608e2d00da0f140a0929c80db0b047168011049a33dc0a080a302d601b405980cf046e0e2441c40cf9ef61a3c8458fda8167486c7cd406d8d123dec7ed84d509a614ea033c0110052032c036843100ce0a0c7bd8fdb09764192036c10b299a13042ce909f0b0a0f2411b81ef07421cbca1b4067849a032c014801108623e6c03385830986135c06885fb002222d2033c0290006093405980490ee6161c84f93bf033e429c5d94011858e004403380cb00da38b41d8812f167e2b0a036c06700860b1c0088731019e0d641af835300da39a4188406d819e0d4c033835f058e004439880cb0836003c0368271062101b60218049214e201403640cf858e019c008873115723d6c7de80cf0c461732067c01100ce032c72290cd083644a2036c2571e35019e16380cf083e019c1ae8e0729920c6c036937f02ca03d602e8149238d01b6067841f058e019c1ae838b0635019e067841f00220b1c03380f5026e1f2c6a3806d1ad6207c280825907a608bc006413781ea019c067841f03f60b1c43e813702ae07441398ac702ca0e8c14081e914964dfa09bc41f058e129457b814b02ca0c8414081e91496090a07ac067019e107c0fd8011058e04ec43e80f5026e07140e88af7148e052c68941d182ae0faa0e2c0cf083e0b1c13981c5158d03d66cd8603047e29f2033c0cf083e07ec16380f503e207441b68d9b1b4208fc90d814922a22b1c9b9806683a3004406782c703e238b407a841f03f60344525945f03a107c600882c705421cc40f880eb08d23ef20f8c0cf00220b1c07a841f03f62b1c0f8831a8543033c20f82c7026e0a8419081df1b5237ac0a48a471a250a8606780f5083e07ec00882c7038a231c13981f186be07467348d4a838b06640f88da8826f0b1c52d40f5883e00443e58d4708260dca068c56b09590276150809c819f004416380cf0e6203442fe8b590aca03ac53b854901ea201a068c0110aca034402480110112034402480cf002219bc084838100220b1c39881970c0a11a45c740cfa2ca004406880490112074400882c701a2012409d8137032e000c00e80cf0b720e1c4c189bf0722249a067c0cf22a6404c0e24391939a009c6f389ca870f0074001877d0e9a0e1a067c603019d0e1ea478a3c83a30b1c8b440d181a20744853801d0b1a0e1a1c5c2c71c5a0934075438786b22b2420480030efa0b1c42e8e2d0f1a0e946cd93032231034600880d10f0e1f5c2b28f1d189619ba184cfdb1641051e64e806e81a300740688147214e369a0a3c78700220d4c0e8889681a32d6470d401187160344024804f00220b1c0a3897d06b22d0c5258386828f10d40688049028e000c027857b1f560c2406881470af60ad615a8048828f0344024804f0af607ec7d5897d009e00743bb8033193a1e340a3893a87170344024804f135215ec02789a7080e0072184cd35127501b63e5806c84ab145c2dc8c5f1b2e24e210dc6010cfe048c1d040d180220b1c10d8a4b01a219bc1d5421b802204dc05581970af60074402830904aa000c8e4821a8613065c008857b061103460cb8b43002204dc055857b058e292c1c0824d0c020e1c3b280eb0f3e13441ea8a6101a2028c1c58391064221a434743ab968615ec16383ab07721e5428f81a916ea19fc75543b9858e0ee41e18a4b0eca0e021dcc011026e02ac0cb857b07720c268c1830900050ee640281970af600741b990e500061d3410d43ab968600442bd82c70ed61e5c1d58a01070e35f40b283a1238244c21d5c7cb0006065c008857b058e292c184c30928b90e1e12682958c0222a2008c57b06ba381c1858197026e138c0bc8373052a0f0c1c387611ec601141d593ef0f460174008902887570f4c61f9028870f0c2c271817906e615ec14a83819686093430080eb261632aa1b9c7cb07860952185c049009e268c4d486a70af600743bb8b8c852b007400185b9052a269c65a89a4852b000c00e85b9004e1df46078294861314840278049032e00740bc80f7030249541848dd300390c264158908852b16e42c48ed2826f1f4409b42558f9634f2115c04112e908a600189e4835f08ac38486470d4208a40d7829504a908ae1f8822b07010c0615f831d0fce3f9217bd40b16c10b9606291f0841b127c31e8c73041a475a171cf7318610b763e68f7315e2389a00dc5fb03ba28e42f8901d003602fc076911722550b5e39c8766859b1f34048cd851b0602420a8c5870a6a3eaa00ec991003a05444dc4297857e0d341658aaf08ae) (ReplayFast.packedGroup 6 0x2f609f808900ce0034263801d0092386c05e88951b4d02f609f8089001a131c00e8049029602f49018899115a461205ec13f0112012400684c70179052e006802700ce20140088003239e33b209fc13f1346019c4d2898f0c8a00340138147935247e4927413f8af60074033800d004e04fc4e089d50b12178487e8100827f00340138067027e26fc12389cc827f013c02484e3032e15ec00e8011000e04fc3e58f9d0f420e940c0801d167605b209fc57b003a048e1208002823f31ec0248fab009e22ca03dc69506f9019e033807b0d2a00344028011000e386c02480430f3e009c00e87cb000616e480a4067801a01ec70d80490d2a019c85985a70f3a004400387cb00061d3c4028027008633b400e407b823e01ec006802716da36ec5e08122827715ac5078f46824725144ea89c31b1a24aa08fc07b0022019c53582c10e62091407f407b80ce09bc03d409fa2ce260203dc06700f619a4591407b80f6047c0338669013d047e03d8049001a00a400e90a708a503fe2b28137113a14e2068c5df0bc6143c77740bd88a6007203dc08900cf019c02780492306019c02780490af6003403d80a98fa20f2c0d4407b8022001c001874f0af6007400688051fa5019e2bd801d0022001c033897d031201ec8c1804880cf02a403380028153103c3e78b5a80cf0034013857b100a0044003874f19d61eb2006c067001a0c2a03dc9a90af64ba400e400d80ce15ec00e800d00061df400880070e9e02a403d8de9017a03fc3d184e301a103fe05e80670af6007400680030efa0044003874f00f637a407f84d70bf6349a07fd0b30c0212e41c6873081a3349c3d685fb10821b0c26b81e7225500363e58def001a224205ec7530b6a034405e822881a3019c2bd85b90039033e2c4897c817b28cc3e5800d0f8901ee0548849145e03fc3988a2f017a0f0c0a588490022033c33e839f05160034068807b0a0213fc05940d18cf61b3c03387290ded0036373800c819f1b3c00880a91092019c05e83c309c628bc0a580d101fe37bc89580ce81a30ff488e839e819f1b3c03380bd0786138c0548849145e03fc0cb80111832033c235866f0d261da41c985690a060dd2067c0670af60044068811f16ae033a08fc5d301650346033857b00221b3c0548849145e03fc25f86930726033e28180d0817b02a44248a2f01fe019c08f86cf0246033c03e80bc8247047c36780670af61f2c00887d10cf61ca4068411f8152212451781078e6203fe397821a819f02a403380cf047a135c05ec7d10f9615ec00880d1093e02f2068c01d000616e400e877d000e1d3c69340cf80ce15ec3e5801110923e04446869308d61cc40679229073d033e0088b57016502f67048634816715142a685690a2502a6033857b0022005c301823f015221245178d9b1906052c08f83c31c961f2c059828c8153019c2bd823f003a0f043ce87cb000616e4033857b003a08fc1e0879d0f96000c3be8011000e1d3ca474099805204fa036c5370a7212142d8406780da019c008824d01a202640548123019d02a62b28df100be180423384650a3a4b9c2a48545141230ac07185010ba50266068824d00da019c05e8063026e026405480cf8d9e31c426b40a9849a034405e8063026e026403686c30022001c7168601090a12e41608fbd015209ac9739065194235ac007801d0092038c3bb8a770b6a209400190a10f59026604c8e2d0c0212e49ba40bd81a209342b28067046e02f429a8d4b019e1cbc3678467252d02f6033856501a203f41e9823700c202f474086cf147616c205ec0670aca034407e83d3046e0184126838f017a16c207ec23707360e7c39786cf252e28ec235827881a3159403680670cf2067c33e867b20861cc467b84d7073e03440318a2f04c6012407e858701fe02a429c849f04e20c1c43e800319aa15dc3b98a77028e041c9a940ff8aca11942a2857710f903f62b285351a96119413885490a8a03fc07e882528e21db2068c05d1bae2182036c06700221af4036823702760074068872f05821b3c2b281570d2a067c0318df108ca147406180951ad601240e2d2031b4d067e26f821482af1a2c3af84b91be2018a09fcda70039034603386bd002238b439885fb027e034445a413f80ce1af4036813b003a08dc6b580490eee04fc1ce815700c6161c1d287310bf638b409b81411682239c64d8cd4827f01b403386bd1c5a08dc0918099026e018a09dc23d046e032c868909f001e13e478d87e5073238b2036c0670d7a01b405e872f293a1b3a05ece2d025e0e8a036c0670d7a01b405e80cf9c5a02641d140bd817a01b4033872f05821b3c34984670a6a15ac6508271197102f603680671bae02f40678a2f0b61033e35e8b1d0d1a3f6c85983c90e5e180404c8b4080db033c03680bd89be1354347406d80ce033c6eb806d09ae41e447085b10a7501b603380630e5e37342d880ce80cf00440338395072e059c716824d025e0264091806d0166033c05e819f145e169c119843e817b019c1cb824d072a38b404c801102ce01b405980cf024604bc05e85b1096a422c34740cfa44a14ea05ec06d0022019c1ca8e2d049a04bc02487310bf6001c0068003239e1874554406d80ce0e541268e2d025e048c04c90bf1a9604dc2d84067849a019c00880cf00da38b43008393085a)) (q (ReplayFast.packedGroup 6 0x376006836b01ba039c26484990ad6031409c87cb008e085c077c2fb23621c52073c0dd179e00cc0068041005208ca06ec00d0082000c3bf809714e200742dc82e11c9d03468d7888516fd025e006809701ce074c33480d118de177407b87cb01de001c001801d0e9e16e474340d1812e039c0e98669004e06bc06880dc83a71b0c01385fb18e6383a0c0c01d0b7200345e340e7812e039c00c8181035f159404492cb02ee03fc623849f00e5060604b80e70032003402080dd0d0a074c3e580071e92000c3bf8dc881bb025c4d4803301de037400e40ef8c22010a073c097001a01040778c6f01ee039a077c0ef012e0034020821f100a010c1238b6d04de06a41d28eaf099645cc0c081af04f208bc021801d1f622424876890c84f30bfc48241af803a16ec2db85890b1e3f742b88853124206bc4d3426f8086007400680410f9645cc12cc8df0005091e04b800d00821a140e980e78f96039a10fc00d0082087c0e9804d01cf039c003421f812e03bc068cc7b0c22007410f87cb000616e4068421f8c220074986800302ea16e443b41e78a8a0cac2a440ef812e02242b285dd01de079c2fd81ab0e62311c3158a9481df025c07787cb000602242ee804303f700742dc818196da087c080850f0e16470c34b8a8281df17742b28ab715d207ea073cc3d0005025e1238669008e039c410809702ee0f7a04bc2470cd2011c073882104b20d4c024800d00821de415a87d715d22adc04b82c881cf091c334800d008201243bc80e70fae31bc0778259249a161c0c0861126ad06060068a9e81df001c001874f001a01043bc801d0302163494340e7848e19a40238049009e003407784c901cd03be0248029003a16341238669001a01043bc80ef03e61d8c4c3930d0c662172077c2470cd22ed412b85651c7a03ba123c049009e003402092d904de091c1b48ab919ad09be96c83530fe62ae41ef87d6848f4b640248bb5048e00a400e8257157207cc12c826f04e717ec54a8a4a84df0eec4c34259901201220f9c049000e003402083ad1d2a23e40f98df684af0124027800d00822f145cd42478092013c00680410fae1da478e80970066507a119c0491f56013ca0f40d190ee1624068422f82022b02032c72f00c9086e2f385e30b12477a10ac40308020ea43e441fb81fe0b9c0f8c2450e61079e2b285fb0fbe383a0e8c089112d073660380068327381400141298aca2e3c06a8beb000e034c03780d5000e01ec4958ccd0252266208fc3231fc6224c055407b808e01ec0a68cf10f96064a03dc029031231ac055811f0f963524013807b032f003489e4193809231ac1c2844c80df00a400e893700de01243e58cf11e8a374c4be413f857e0d4c635800d0082064c4958987027e33344cc817d0abe00f40cb800301b20e945fc81a51089065e0c98987199a05f44cc813f1256065c21d83ed158e034c094419386a6011c4108193039a00a47dc81d1023d07364bd8003039a07463378ab8839b25f402d8e790039064e0c4800d0082064c0e68c0300050736023882111f2247c014801d1f7236fc0244193808e20840c487530326240c23d822900523ee408f8385053604420cbc00d00820eb47dc804883270a6c00680410ea6309445b83ed07ea0e941d6827304522fe402481910512351a0c4c047139a06240cb81931281065e4938983001a01041d383391df62fec67c890a832706244ca89271306011c41083531216342c1a2817d0abe00f48a34189939a249c4c1800d00824c9c337829b001a01046a284e712824b644854181930210cc049415b981a000a0a5c029214a0072074c0e90ff24c1a09fcccd068a24aa09dc9171aee24da06bc2b907fe3b2206ac2fd017b02f4033c029001a209c2b280670112035445a887d01fe51fc0aa85330b622e3c26a8e330282180482d40d581120c1a065c565156e3e741b480cb11422e3a05ec13f0aca02f40448aa08197159429b8fbd0a2a22d205ec029003a012404f80490b1a02f204fc029003a26144c38699013d02f6024800d008246a454c40a9839a073c325875101aa035c24a8c8e80cf1594337830f15720c1c07f837528220502008c193258d0036054800d004e02f40338011000e31ac0a580cb13060f9448e40cb801a04ec0248043003a00440038189017a04ec024806701961594550414b801a02f40338011000e27044e18925246226fa09dc00d004e02f403388050022001c3c3813b005200740a589c1138624944df8da50c9a1c4a0a5c00d1c361cec04c813b801a02a40338011000e000c8e788ef1ced032e054800d004e02f403380110276052c0278049032e0dd460c87cb0195052e4d4892113463ce44be413b8af60074019800d100a006409d8049009e36944d3413b8032003405e819722c602f40088067001a20140cb80330af6007428b80190152009c69f80070196066c156813b122e453c6c3893e82771d4462b40cb8af6052c00e40a9801a20140658565006615ec0548c67009102a62bd800d0151032e033800d0196010c1e587d107ba06a2065c0bd00ce012402780cb135239344d289211346056c99240cb8302000c00691a90d7601240a5801d0196220c09d92032035032e06581d100ce004445a8a631036171408541d180ce004416086cf0a2615242328b8e8303019c09fc7cf07b9) (ReplayFast.packedGroup 6 0x1ee036800700f6185406a808501121f5c0654085801a0104036800700f6185406a80030efe0fbc2b280051a9e4d2c764407b80da001c002800d008201ec4a080850112041402482991cce23ea042c005127225140368007001a01049a582c5122e021c0248ca7074a025c2fd873105a2024c0618a2f27de021404d4097800a25140138800810f01b4003800d00820fbc00292bd18a101ee002800d00da353c0038041074e0c9403d8087124a4bac05280938aca01b4002800d062204dc29c8d41090d021e0368007064a003402083a707de15940028d4f0ea6022402492030ef23b240a5822880f701b4003800d008201eca278ccc80f701b4003800d24f60102037c06d000e003402083ef000a013c4d4893b0d062482036c06d0a42029c02d801d0b1200143a980870156024c12a822900f601ba049c06d0a42021c0538005023e00cc00680970081021e0368521014e016c00e8589001a01043c280930ad2006478880870b6a000c769874d0d9a07e2049c06d009e01241ae8521014e016c002800d01261f2c09440d198461f02053c06d02f203dc002800d0082034406e8939122e24fc05388fa81bf0074014822881bb0034020800500da03dc0bc8fe30566037448089091a4223e206ec00d00820acc002806d0a4203dc0bc8fe3006602bc16d83a7130225ec862891c81a325141599430812f33344a2943d015e339a036c005001a010404b80d100da24ec4be89a5074e03dc0bc92ee80db01b410a806d01a2025c002800d008225044c183a701ba242c0be833b01be2fea06ec109010e19ba036c0d1012e0034001806d25fe0374084835f03a219ba06ec005001a463a036c003000a0034020806d01ee3f8c06e8049257a04ec836845d2475037607b806d0006159406e810f004e07ea087c5650bf6292c31d849f0fbe0c542a440dd800a1754248905c81a3025c002800d0082261c4e68945135201b449588511385025e002800d0082034406e8029003a025ca1e89a9011201243fc90a4812f03740688615000a037c49d809712f9037e002808700520074044804901be071204bc0970a1e185406880dd010e00a4482810f0f963eac3cd410f800a0374014800d1346043c094c1971a921462087c0491f56341a043c35d01ca15a45098f11010e1db206ec0d106ba18540068041000607443a6897d00b607d400e40d1800a025c30a800d008231ac02380d100061d345a78565029a2e3c23980dd0d9a143c7da8901267a247206ec005001a01044c38ccd1eee2512068c615000a01bc03d8019025226a204bc0970c2a1d4c3a6822901ba0014068897a81bb025c38c80051272263c4bd8999011203740244097800a0034020898f012e01243bc893912f6266406eca211325034603d8998813b22bc00f40978112159430a8aa1000a003402080030efe007c3d9887315bd01b6002809c8087386c3c84005800a01b404b805b003a027c013800d008245cc12c8bcf0085027e0198eeb009101b6021836b099212642b580c5140a011c10b80d109520bec1538f6900d9010e0028097001a01040218369098e007404980dd0112012406f809f0b1a2a6206ec043000a131c00e8097004e043c06e85b70b7604fc2c48fdd0b1e26944c789a710a626a4322850a827f025c002810f0fe2010c00284c7003a025c63d810f01ba16d40198369012634fc013804f0a2e01243e58a331f8230540d49439051618fc5888153034a070c28b813f020233a49088908827f2f043058992821f260c4bd897d130a26044c38697114d0376021809706d2024c00284c718f603743e58c150c7e0074013810f0b0e16243ce91f91f4626a2087c005004e31ec021809706d2024c26380dd0f96305431f81471da6043c0808c5f065d04060808998821f043c6318902821f229c5e089c281bb01247d5804f021d024e0e88092817b00a400e4043808601240278005100a025c006802718d61c1405e80030fae15945748e0d000d02f60218049012e013c0028c6b0e0a04fc05e4043800a201404b800d0082010c06e8007176a0ae40c0818901aa00cc10d8c7925a9086e006804105720fbc6ac8043003a248447c891f1f6224aa0c0c00d01ba001c0028027100a383400140e78b0e484206ec005004e010c04b8fb9000606043a6818880cf000c7a491cf1565001604b806700b6007407385170b12037463d8005035f25ec6748980800b025c06e806700b600740d7821b01ce00cc002421b82da0072002c007001a010428b82b90f0a00140c48751265a1cb2073c06701ba025c02d81af000e00743a9897d120a26a44c78ab10452039c90841f38092095c0278cc483a716e400141af801a010404b806700b600743c2803301ba024c0738d490f96493402440e78b0e519c7d5409380b6007400180930b7231ec2c480cf120a26a40be821a8127016c00e80030b720034020878501261e0c7694093934a25f43a6809280cf037404b8067011238cc337945f01fe2ae4a08807280cf039c006804100921de406e80970aca2adc574836900ce000c7a481f30a19039e3eb809701ce0d4c03340e7812e039c2b2800d0ede19bc0de81b901de14e429b849109b651fc91a40ef85d62072073c565012e003407780e717f2019a09cc7b92435039e0638029001a46c417483e71c5a3f6412d86a300e5)))) (q (q (q (ReplayFast.packedGroup 6 0xaec15e8d9304ee1254005402d800a00e400c83650059009e002803900320d94013802d8fa22ada013c5b50006001401c801906ca003455c815d0c390066016800522be00b400c8049009e268c3538039000a008c00680411c3e000c03680f7000e30f40138037171500b600280390086013c024802d104e06ca016c0050086013c0248133005a3f742198070805b00e40028043009e012452e80030266007428b80010c7e0f6c3e88c7b06ca230c2f685ef0b7200b42c481751da500b60028133007227344ea93590059016e7398023001a01041da87b0808700cc01c80050ea626a402182290052007441389a70fc6012402a85b2808700e4002800d008601240998a5d02c2060a021c7a718f610f402d8787000226a40028039006e0adc4d38a55124100e6021803300720004002800d008201bc001807b02661f449ac801d22be007c5dd874f000e0d6454b863f1cf224ec49089a3120a47ac19f803d0e3e1d2410082d90d2a0a3c1d2806680f7010c024804f135224ec00680412552268a037c043007200147a7807b000e0214024804f12762484193806e810b00e402a800480f700143e780290072105424b807b00aa012203dc0430066008c3c38c6680cf11dc3d24043800a159402180491522001c01c805500061d3c006804107fe42fc0138133003a008c3db405585c60b72021c005214e010c014801d104e114a021c0390006429c006804100021e1c064801f0e9e001c07b8b4d16da03a42878043255224242af8565000200f472a4043801a01043c389252122022a01cc039001a00a4001805b008605744238055000a04cc011806719be015c0728bde808700e40148003000a04cc02d800d0085015601c802900060014099805b001a16d40ae8043957208141ac85f2807300143a9801d00aa010c01c85b50b7208a43e78827013e2df41058a331c3e50e405980cd0a99010e02a80050a9e31ec1b88aa71f56012403d893b0086209c7264043801a01041d980330046010a01cc07b00aa24ec019800500460034020803900923eac1d98085104e010a042c07b00aa10f40244039800200143e8915f1352241401c81871c0500e64d2801d134e048c4d48039004e269c002915f120a00048fc87d1134a268c32281b510a600cc10580070ea22e8c490836f010a323c0008645094e1822042c3290ea20004322800d00820acc0028d610e0e02a4147830301f20fb475f4055800a159402a8a91003a01242c6800d034101560068007003a015400185b90ae501562b2800500aa2fa45c788a1116901ee03d80010aa200742c480050a4200cc28b85230902149c49f8e1f015e05b203dc01d0b12000400185b9046901c60008c5f1385000603889390002263c0278049000a04cc00e87d11d364a92038c0050002263c027804902661f4452e83db00e22654334802d035101c60028001131e013c024899900e2000c099801d119600343a68be480e30014000898f009e012441381b3000a209c000898f009e01ec481800d008201c415c804902661f440198939053e0ca416d83a5035101ee70f800480e30014000898f009e012400387d1041501be0068049009e27da036c049009e3932033d20319aa0124001800d0082007c5dd874d255226fa000c0050aca000441389970f9e4a04014801d1332019c44582e307b9019e0118049115e3692000c565000a000c0008a4d0dbe01b4002800300020d9455c8565149a008c00680410cd2019c48f81771206001c19980d680db000c000874f0e9a001c4ca830d02ed0006002800d008224e400087d1009222bc4cc806d157201bc00380710e9a265407b81791326240c902891e80e300340208bad0dbd01be00680410e9e3ca45d6899480db00340208005086a0c8c4588ef48003003402089390aca00145478ab7000e0dbc3a788790001019e002800d008201542ee809c809b00a440b801c8057001c00685728047003402087530f0a1dfc06f4005804618540368005005601343e58067183219bc1df837480cf01340158b5100f6008c30a805b003a31ec033897d18f2033c0d74067800a0034036804100f6008c30a805b027a0072026c00d00f6008c30a805b000a012495e8d2880570034020807b0046185402d801d0f0a01b4033402380f60014011805b134a439400e85890336074c769402380f600cc011802b00da001c002800d03260102015c02300f600ac98687cb0092013c037897c805700a400e807b000a0034042809e804701ec0198005001a01b40038041009a3d240828c7b0532526496e802b109624dc4bd8901090202bca5085291676008c2c98771075e0b7a015c00d00820014036800700f601340018f49020a2e5c96e94990efe01c441f893911f6484459685970b2600aa038c00d00820014036807b009a000c7a48105172e4b74a4c86691ea6240c03680070e9e00340208fb51e9601c2026c07b00da0134043810503e5021e014807b000a0034042c7cb23fd01ee002800d008201ec6498937010a260c04380890cd2012410292bd00523bdc64d408780f6001449b806d000e0034020891d064e021c0248df31301021e043800500f624dc0428983130e1f2c9869408810f01b4003800500f624dc48e8327001a010464985651a9e056a042c07b130e01b4003800d0082185406a8f290005) (ReplayFast.packedGroup 6 0x151c27b80850916398c0e680b706cd09be13c826e85072db48c94279881a1bac201837a84ef025c046869700b501962ff85fd057e0d449c990d700c909be12d82bf04d7100c71d87c9208212cc007426182561d6212fc58b0b1e0a4a12dc071027625143b3893884b330c407691fc84af27f4049832d0151095645f82870595055e300815683431f340d042498ade16b2009c56f002500562b78014848f15bc26241358ade04d200ec583003908fe2be801c847315fc00e412f825e007211ac575003908ce2ce801c845f168400e42218b4a007210fc5790039049e093801c825b04b400e421b8b3e007210cc4b70039085e2d1801c841b172400e420b89820072104c5c500390816261801c840312ec00e41fb8f0e001451041f38e7e1e1c0028dca83df17f400b849f1a2907ae3c385f883cb17f410641df8aae1b5a0ebcb4700b5074e07a8cae83a303d46c041cd86a20982040c221010107165a4806c838701841e641c1882240420dac60104d506be2fe912a83530d3c68f41a187b62a320cec51f1545066e1448fd0832f1f34182419389a639ea0c6c3611a5506262fd8bfc830f1d0ca58415d86b605720c1d3e30111020e11f8082830307ac046417fa7f602220bcd3ff00e105de9c8808682eb4a6402d4171a71e01ea0b7d209045105b6863809682cb384c02d41618c9202a2095c12b067a1ce44c3876712f50576072815c82b7160400e412b827e3a3449b834911f624e419180e502ba4fb40ad8161212a02fc16380ad025600cc64b84ef1e250586746813f03b20c8c49b834911f603940ae93ed02c205940b784fd146d0586746813f064603940ae816127d9056e191813f1d1a24dc1a488fb01ca05749f6893902b60c7c0b6817102c331f40b04171827e02fc163872f12720c8c7468937069223ec07281d702ba4fb4327848f09362f4c20692f315d6250c72d8dac82db0c8c09f8e8d126e0d2447d80e502ba4fb40f781659e260586019812a82bb077486b831f0e5e02fc24f912b03de15320adc0e506b60c720a6c72f0bfe07942fe814c82a7039451341518cda053a0a6c0eb0641052e6038092800300044014147800205c209fc00113e904f600087e0827700040e0413780021142010c001004104ce00085ca8253000424641238002202a08fc0011701043e00082488213000443d41058002442207fc001276503ee00090f081f300048f140f780024dc207ac001236903a6000922681bf000491f40dd8002476a06bc001236503560009222819f00048b640cd80022a6a065c001076d03260008e2a8187000476840b380020dda055c00106f102a6000892c814f0004435409f8002262204ec0010fb1025e00089d6812700044af408d80022772045c0010fa5022600089e2810f00044cd4085800215b203dc001135501c6000894680df0004488406d8002273a033c0010cd5016e00089c480af0004339404f800227ca024cbdf08222abc00f40299c6600a41a782bf1c5a03ac0a080a306360bd40b39138808727fc8ac404198623e943e440038006451201cc9810cb625ea01bc981188a25ea016c0012192257c0bf8988805700cc6924027883e0b1c014802700f200ac19081df050207941cd83a3086e052400a402b8002009c03e923f083e0b1c014800504120a041428239118e43a40758a1501ca2d0c29f846900560544016885d000248fc1638913174e262c65f8c7e805b0004191923f069e4562015c001005248fc00e89e30d3e369a013c2c70052107c016802b185a009a015d37f005603ea016c41f058e00a4190802d03ba07549bf8a47086e03d400a402d858e107c1908731033a07a43178c3121d100ae9bf824300ba0592013d1510736097c1d1402380021f6a003c0ed243500160008007003a1ddc002401980020632003c001005208643b98006801b11c424f82ae80170d2448a4007800200164f193fb1fea00044f1855d1339000e89d84db05ca02348608fdb21010006002803900320d9400680410aca2ae49408a4d0006009c0008a050b9a19bc02b8e33000e03fc0398c3d0d863d0a000c00b004e273400280390032159452680490046000400e858d006e00b489d802a806f009c002803900321594526836515720f5c43e8fef116a50fc337402d804e002c0028039003215945268049139a0004940800306ca2ae431f8d691396003401685330cde124418882c328fe416a016c005007200642b28a4d0092002c013858d139a008c0008fef00573ad44854027800a00e400c85652502000c011800d00823f540bb81cc80470064002803906ca00342da85651572433494080030b72007471e815c8017185400581ed0cde001401c801906ca2ae2005c615000a00e400c8365001600ac2b28ae7149a1dbc57680c510fe04dc023821721aa0bba005c019000a00e41b29181005a24ac005871d0c2a008c0018027160900b6005871d0e4e03c430a80010056000c013802d009200dc00e858d1d6a008c01c8005003200041b28ab90c7e1b74433805b138500de00c80030c2a008c006805719bd00ae00280391d520062005c005007200641b291810c2a001401c801906ca2ae4337800500720d9400c861501e2000c0168ab90c7e0124013874d0002008c00680410abe00ac17e8057003a163475a8867138646142f686dd0e5a)) (q (ReplayFast.packedGroup 6 0xd845b18f7a82130a9c85e807281b7421407d82fa8163007411f81691a39023e10286010d1501e603c8e8301e101e63978601025e0e82035c08b0402416c00e823f02d208ea028c14902de01ac0bb808d00a201e413c813f011e01ec06d80cf0162038e747822a81b701ac0bb808f00f602340a4816f01d201e409f821b0b723074058c18f012d023e0a4816f02ee0234058806b010e39e404780e302ee04fc0288279010e39e410b822100c617ec04580f10456036c61e40f1846e4a5c085821f17fd036e0bb80871cf204f409f821714ce08840318051054a06dc04585fb0aa2148428780790d861a2c3468205046a08c400780db0212043c278854c811f02c40a4806b00a204fc047814902de05dc046808701c7051c09090ed00b5023e29080cf0116023c3d18a67040213840c9848881630524074816f00d605dc043808d00a204fc036819b04560f2c0f9803302e2033c3c3817700e2029c03c80f104f204f40f6813f086a161c12386cd0c96143c127811104d21544071851b0bee02c40ba81ad08f2092c25842698d9a3ff2123c6cd0c9619d413b8bc083e705dc0368051027e050c3d18247028d038e2a886cd0c96146c293872718be16fc071419b82ee01b4794827882eb0a743688652829302f40bb806b00a204fc1aa8171024b162404385510a2e33a402d406b82ee02240468175009a01aa071c5f70c3618640e7849480d703a40b78177000a023413c807100f204fc03580e30b7e16f4092847f0e1104960bb80710112001404680a70292166c2cc8124829305dc03880892406001404680a70f121ab435781f30c8d038e04680870a1e022400280a703e617942cc80e3024b142432340e3811a001407141178daa0492071c47f1b8a04943d6406b811207cc044808d01e210d407185bf0b7a01ac36a84051ba9038e002808d01e210d423f8dc50f5a1b4c035408b8bf61b8c143407d8d160804031405180a201e613c8fcb033601c2028c69502ee0234043811f04d205bc028812117810146028826901d205bc08f8177010e02340ba869504f204f40f6813f0516023403880a7086a143c2a8870d00f6063c002808908c6045c0f9829c80a309a4074816f023e05dc043808d02ea09e409e813f06460144002808900f2040c2b3807a80a305dc043808d027e04f413c826902de03a4287811f01e21a540f6805105122f046e286d3024219740c787e9021e4f0203cc08d0a1e03c40f6800501121aec06b808b0bf601e403e800f01c609b40ed86e502e618f424784af0cee3714333407d80fa1284146854481c7003c151814880f301e40718547051b233c106423b801e08ec0c4428b8512001423f428980a211fa134c0bd02ee09e403882b102ea04fc13481710512015407c88ab059a025a144c08d000a040c04442698ace02d404480bd033f205c04640b58042067c53340518ef61dfc3be8097045628bc02881850442049c6418159016a081400e4177a75a04ec3b3817682930014230845f0a3e09a41f6810b0f620fa42da85b9029208e213cc27912b90a1e105868a850b049c11c4281840208fa13cc17701260b5c499426f824e0072135c2d3068205820cdc32900dd02fe05f80eb207230c42a6413382663c4a068c7cd19a61054068819b1029094663e92f91e25081e13c826a840703a41ab8c7d1e26081c10142478482086a116cf77045502061108080844b3ed41154081842e018a008c07900220202032c2bf00c908361068209001d07a615f83ed07ea443c165809f069a2abc7d0827483c306c477180868333145c094c5890251062e6e9806e82cf027c7a98851028301bc0ae80a88253356c0434101867e01ba032c5b50e624b2c2fe806501d604a207fc5f11b6903ce2b3854d04e2127c07940fb847e4ab400e40859e6634cc99b823880ff17fc949405d81ba03a45a180ff0bfa17fc0a685af001d01061638a1301ca28345a1400784de013c34a825b057e001c12a804100b209dc02e82891e2e0c8c03f890f139a270c2b0864280ff09dc505822c80bb1a54020805904ee095421290fb009e1f0c3e6805d273e43fa02cc42521f601e403e82bf017a1ba495c87310c0203ac454832105023664347824700be135409a87a305da028a020c42521f601e403e869523521ba46a492b90046058c1a6829500b1001e137825b186201048d48d49004603ec0038afe808330c434a82bf19a6004c02e827700821bcc27f84f509f601fc04287310a8a032408081411ad64eac27084850a62181442683c682830404064827700ba1a541f080e1078d02160198277009e31ec8c9407f89fe09dc02780e51e26152c2a789ee80831a540098277186201047898150808330c406886950026334c15f807f069e03843cc83e3187e02143988067008a094488181a90a7601042328604810b0afc04293d310990216398860508da021461540e1869e0afc3d192f105ea084c0dc81bd1ad6038203fccd304ee01fc02e413998f627ba03fc10101920f1a02ec987111e2612009cc31057e02f46a480131c5a0ec40a080eb014607842a68167081a107c3dd84f7026a017473140139a9230c466982bf017a0a14373921b0f7601fc41e80ed06360d3c0c881e9044a005c30181990d22091c02f818b002604e2142cc310f92103487482bf07621cc430080eb0a9a) (ReplayFast.packedGroup 6 0x1bc11583a7056604ec16d80a5012a1a6c03f85a71ffe350203fc69b18760252025c55d13250106000807f103e093402580410ace1fdc05580b9162e11942e781fc8173159c17b8545104a1d7a055c567103e1fdc1268f0b0db237c46b58799036a377407e4041800201fc025805d011a021c08f809f000e096c05e80c900de02ac07c809300b601b42f6813b0082061c0be850f014e02fc0428647019a04340e78f34809702e452586e10d9e296463981af00ae076c02581ca80ff017408f814900ba0004046805b000e096c04b8f710152048c13b811f0276012c06480d88097159c02586ed03b606bc03f81ff2525036612d809f010e029c03780bd17821b24365817d0a1e010463080cd817e179c3238168817f163c7d940ab883e2d0c163824d071638b476a83210156076405f8c31145643a205cc2c7040d017608f8007027604ac8f940418d522f6201bc1270739000608e8001008200dc02d8007013e08ac02e81f501ba01c404f822b10a202a40ae8f7700dd01762dc805c806f00dc0008041015a02e40fa89668173001c09d812b1ae901763be81d080830004003804100ba01bc04f822d00e10176000805d0083086c04a8f0b0053124407d4001823a02e4000801584ee00a2000c05d0ace005405680010efa1ec41f680cd16863c4c509804121950336000877d002a4db462281c880bb001c095813b01921d6200ac5b900030474003821b0026083405c82090b6a005402e80970ef61eb43d8800107da036407b40b9813a207a00ac0150ef6265c62289c0802b001c10d80130b6a03342a780c90a6e14d400a90b3090a02e403f82510e2d03660a68b428027004c11c823f0ace09c409e40cd800e04ec13040b38a76124400e4013895608fa003c0071d5e169c00940858a0a16dc2f34011802214da039d02b0ff901667f3875d22b21cd40b2401181f6021429a4007802635ac008800700b203144118171099e00dc8f98d0d0e6a264a02cc007002203241894013823e0044003914521fd0046003809f002201cc6fe80b3074a0f443cc879700b20afc525801280b308ac114914501b201ba009c059002502ce0088073011a021c411806f057e027c71680e70f464fbc42a80c70a7501ce00882bf00be047c103814880bf09dc11480298242017a008c0111bfa027401491451ad6169c3ca913b0ace1244243846525b630aa014c09f00e6161c0378029011901ce008809f000e01cc115809307de01bc0be8add27de1e8c063853b1fee21542328731016616d42a68baf16ca144a059c08d010e143c06485e680e70f441608b0f27de1adc18480c701660dfc0dc8106802309dc04f80111ad601cc0628171011a02a414d8b6d17e2021a039c06f0022161c046809f005348440434011a28a027c037817d000e00a456e80110452023413b87a3010e047c0a48bc10d8601cc39882c1054e31cc24f80cd22ae015a066cc3121de3dbc3e440739fee091429d405f811a00ee043811f178100a66d18093013e0fb41f7822b07a20b04587839b0e620974031908b023e09140a440118126027c0088ab104350046008809f228a024c1fd80f5012e13645588c1f026e08e40368baf0a8e1244079853a8023025c049809f07f603d42da84d8800f0334191816f002201cc01a8109057e1cc42f5806105a6001c103811f00521bc487d8e2d055205b401d81a501da336c1a4890880530044039803502de033402281090b4e0c8c15f820700ce06a405e841f084e1094014805f2206051c18b912681470afc0dc816a80bf017c15f884d0a76121407586f10146497409a4109819a169c191816f002201cc01a82bf0e62005404e879d21160bc4122810882eb0f4400a4109808a019c01d822303b230fa076c98717de2602066c01102de0afc1918eaf10460bd417980c700c606f401a4073818a05bc4118a4904ca35ac04a403b808a019c1134011802200ec05490c102de004401d80a9023e02f404f82bf06460114103817500ce0a440398e2d029100ee05e809f02de0d1403780c502e9004602d809f02de0afc19180110e620334054803b14020d14072806e819b086c0b782bf06464304022801507a23abc066853b109a124424280eb047e0c740ec820c819b0afc3a580fb02d608640394015813a1e82008c16f010e027c15f832302ea031c062806f008a0d1405480ed1ad603341e88d571c4a0bcc9f7810919fe004400a40ed87c250fa066c09f045205bc0ba80c500de0d1405480c7057e0c8c07693ef0212025c2dc8193019a0c6476f8c91035e03740ef40cd838e05dc0664193857e388418e806d038e05de3228be081db027c0b78175018a01bc1a280a904520afc1918eaf0e9605dc0b5807301da388418e806d038e19145f08e2d012d03b60548229057e03b40c9831921f6071c066800f0c8a2f840da809683270c5c938842e82d707540b58ba882ef0afc298848503461bc40ea816b863a08740b5827d085d05d615f8323241a0bd413283d11d5e0f8c6b580950a6e14ec0378485068a02a442686f101d61bf409a80a282e30f841b3416f805a43040b74037806e027a0b7c25713fe027a0b4c5bb0e1104361fb810c8293023404b827700da2fd40434147813610da09fc06100be4fbc51785fb079601aa09ec4910a750446105823e821f0f1416082f905ea))) (q (q (ReplayFast.packedGroup 6 0x2039c363030a030408c402f869a0afc03980ca80530bbc8bd81950d81007600083db06c2112471988370e6200bc2d385a9093e063429781e6802300443954013843601e40008143005217ec09f8a6700261e8c9f7820d0a7a1cc4168801d0dca304a06cc00100ae050c0f785fb09ad020e33680828117133c8f9408393e227ba015c09d0442022a008c0110fa9009608f9192803f000400d81428023000400f83db002203640128b6d0056059407a890880eb09ec87a402b8192009439a8282804b020c0088001003e07dc82381b900ea059401289bf138200040fb81b907b650fc82382bf0382090c025802b006635ac0709261048203ea03ac0830002004400f904703ee06e432a8025000207dc69f83db034a31640704025804a443c710807503ba155c1f68d891b221274537863c8107007c076808302ca24240798b6d01eb2f8c49240f3803e03b404181650022000482383db287e006c4df8a250066031c6b593ee81e32d8c05b81bf0c0201843488249040903be12a8191117d01ce03985f10df503b600083db002203664118150810719540088001003e07dc1ed808301960362073c00107b6031c10d93ee81b304e4069c1430001032e1a682bf00e617c40af934521e901ce2fd8b631d0601cc36040838caa004400f8001208e07dc0dc80ef0271012e00084091d79007e00880ad000204ec0698083198625b400f815d009e012c8c940838196034c09d8011015a020c3bf801f02ba10ac05685630a9e07e2041c13b01061d9c4b340cb8196034a041c0d30022330c000405d80020f2c204889b058e366c6e68ebd047a020c0968127025e003c51780630c021a2c280805c81a7034c0b28909164e24fa069c6550276029e0649192810b00045ac814280231f540698011143a004404280d91326029c2ae814e81b30214065c001031e0542008c1510196021406981d30b720042065c08501960544053c00107b645ec0a180a700023a440a18885106d004610d85670021034e042800101a6270c06c88831e55036606980511386047c2e340d38002021406780d302761d9c4c940d3810a000406580cf91060542065c0511415022e51780010bf6033c045821701e2018a04dc20d013502ee2fd8731014f015c58040a180020f2c16080cd013a088410b8063046e37347bd84471f11026e0888239025a003a006c0010bf602ec41b917d0e620034153403f8002380c1c187a2801b0814006401d8d720004050809b007e00740ac820d0d0219ec2258fc480f3027400083cb0442085c5178063046e0a940db8078813b00041e587a327de09bc102820b0d021b3c0858ebc810b032404240298a6a00a429b4085823e1f5473892370eb901fe9c581608057013c8c94001810a00ac00080bc806f00dc19893c480fb16d402e403f80ba08e41108062806f154c4a940018002049403d402b807e037401b811d00fa33bc042803f01ba00dc04f811d044a00ac04e80e680fb00fc04280dd006e027c015811d0b6a16e47da822b00ba01f4110828480fb42cc015809d1d41017610b8280807f021401585fb006e016c04f809d023a000401f87b5172a0fb407b822b058e01f43d6877d00ba1b94371800f025a0e741d190b30d0e085c00e407d80f61c7409480e6807f00fc01585fb006e021402d809f013a047400085b50b72029c03f877f00ba08ac06c807c814f021408e85b9013e00ac04e83f501ce08aa03fc5b900f61ebc07a80e700e208ac7a9806f02ba01fa01fc037010a047404e802b019a16e404f8b95233e08aa01bc08500b6023408e86cd01da00dc038806d013e0144065833b028100de08e809d00560214361808d0d9a01b42fd805d00e2000403d809f006600fc01b405d8efa1dfc069822a806f00ac042808d023a1b3403685fb0d86000403d809f165a024c05383ed07ea08ac1638199212e01741ea8036814f021404f811d165a024c000807b0f621c740948085005602740738167045500fe038808d0daa1b4c05385b90f5216fc3d580e7022e197411587e9074e3d4c65b803f087210ec0bd87dd0dfe1c042ed84830962021a076c02b010a047404f809d019a0234366806d156206ac04940e787860366110821721663a82069d09700ba08841e140cd9f6e088410b8eaf1d41021600081508057017c04289f1000200aa042c001019a04740428553029d033604e800101a602fc06640d3800235f406683d1058205d426f8063208a4b2c39880410bfa02da066c0330cda098205fc3d10f3d02e6198896281570cc481a40959e5201b2042c0ad23564e6a03fc22b00e20e9c1598b33015101f637286e3001e04b40ad82010cf642d202eca2f00f901069e994a919fd001e09087b48003025402e80070002096c04f804106720cec054813300dd010602e808d00fe0254003800104b6027c020822b074e02f40558d4907e602142b38f1318fa09443fb882508da2f4c53d8156810b01bc0be80a7010e0324042817d2422097c22040ab80ba01fc0278148812b017403f80070002096c04f804104560e9c028809301f20fbc04a82d116ba3784069806f16c2159c44484a2812b025c13b809f07de016c03683a7014e013c04686c507e610e40bd84e51db60a4a03fc007000201fc10a805080ff000410a805d000e096c04f804104560e9c04983ef1bc2) (ReplayFast.packedGroup 6 0x7e0008041005e007c05e4031902e016a017c00100b9009620a901c8003000402880108003000410a80ad004a0164017805104d64ebc03f402f804a04ec0454025800204ec008805102ba03240124001827600f404d802f000200c204dc03d0276026c4a081790261026e01e809b0686243c48580c91405026e04d803d038a04ec508409b807a1fec487403d8276026c04e803d005e09ac328409d8136096c135809c8137026c070409d93e236ba04dc09b012d00c65128030813710549e48c970019025e08e804f00aa157403e4095a71604040384009883a0022049c22f0466018a009c013017a0044048c05b033e010203ccd851bde3774412807880270044038805b0082004c04f81fb0119007e0cf805a8027047c008805b011a01740388065002602a400f8041045202343538091045617ec6d38095047a062410284d68027019402d805d012208ac020808d0d4e08a404981210025024e02086a70452024c04acd1b1b4e161c04d409383b61b94205823d1f85024602092a9011900160028b08800300040c140278002009a00cc001003102260028102810b00045764081800249aa03ec0010dbd01e6000810480eb00140f5406f800205fa036c0011c9901a6002924c80cf00043aa40658002037a02ec00101ad0166000920a80ab00047fa404b800a0742024c00112c101060008088807f00044c5403d80022522011c001004500ee0008912806700044d640318002277a017c00113a100ae00089e6804300044e3401d800224ba008c00101be047c8f9400f80022b4a006c001000a054402d8089011a1a9c03d80df1795001e0278c6c800b0014000c0110002003c00e80e9208e0afc06e81f1001e02b4008801d01d20afc006800103ee2d8c025822b045203740f483db004200bc00780ad0022007400382288043003c008801d01d2019406e401582421c0a007c0110042007400a800f045200ac2dc807d026e039c10d93ab040a43da015c011004200740008015001e08a4155822b0056052a00ac011003a0034007808d16da09dc04b82290d8e0052010c00f0056004401d8031045600041ed8021045202340498095001a02ea018c03b0022003400082c10062033404e80a10f2a020411083631cc206ec0788b66806300440078001007601ec019800d0b12145c01e80a50a4e31ec018907b1cc228bc124874701e100f600083db004208a42dc877d00f61624034810e8077004400e800f0246025c13b805b0056024c0088229011a038c0068b6d006600041ed82c10c16069473082f305f252a4565844716e6010405f4011800200443e68091019601c400680970152016c7b8808c8057003c00680a916da016c015801d027601c40d880f304ee048c305402b801e0034000822900220f6c0fb802b0242025c69683ed052e01d413a402b80220afc006800103ee0d341ed802f01a603bc18083b12241007e7b88096803b003c00083db0041003600680ad0002023400e80dd01d208a400d812104ee00ea00ec00d0002030402a80f8802b003c04680139782021a006c00f001a000400983db0042017a006c013000200340a190c10002006c00e400d801e004c03d800d001e016c03685ed011a00041ed802104521b340278361010e019c65e8695002a0afca30401580020f6c3d183611cf2020415281bd034d0036007800100f6004c1ed8021045202340438e790019004e00780010022015403687cd0122025c05e87810bea01c40608093056204ec0098a7900f5004e00080110f9a024402a800f06aa008405a8d7d14ce147c2b380fa8023003c11480150022003c038813b0026007c03d802b0e36003c03d80a903c2016a015c00f00e2000406a8cc30316017200fc0130276004400780710002063c04280d501ba17ec2ad849f015201bc19f805b03622db40438057007a2d7c31c4013801e0044054805b045202340498013001e08a4008813b01d2035406c807b011a007c0154013a69201b2008c00f011a08a40008013003601b436680dd002200cc02d804f0bda016402e822b007e0394024820d10e900fe007801100f601c403780af0452004c000801b00da016c04686cd010e019c0228cbd0d2a521c01f4059801e33cc0464013801e03a40498013001e0234114806d19e601e4794822a802701440088012803f39e404340138bf6003c049807b0452023402d80871cf201e416a822a802300040a1800f0002063c00f809301d219d40618229011a021c00980c90a1e1df42dc85fb0002179c3d687b1180e05cc36183ed04560f2c0f284d6801f032c00080110f9a003c04881b2801f003c00080110196065c068832300b20004068834d15122b5c6b5826704c60f6c3e68f7305ba4b2c79f886f0e5e091417c400f8002004406581a115ae02f41b080d10492000400880cb15ae1f345448361033a105c20c800f081e0f6c10981550e5e4c846be8c4324361f02068c00111022a22065c0f50002004406580ed01ee04ec12d80d101fa09ac63d811a81fb00043e684150f8650e466980d10a021bcc13f83551afa03fc533851f01f7137429d88bb1942051a07bc01101da03060008cd30f9a10543e18501018203dca1c86f302a60a8c5db94d51ba103de00087cd1a9103d600880f3859a0002076c0cb01c3013c028813b23e5032e00880c180aa)) (q (ReplayFast.packedGroup 5 0x4c021800700f2005a021c013009e02f4636806c80270044399800b003e000c0098042800309cc000404b83e20002024d2cb0001011e0298000807f33dc000403d80ee000201dc145000100e641e8000806f070c0004035a3320002016c8bf000100a60638000804b0bac000401f8582000200ec3610001006e1a88000802f386c0328da680230004067800b8016006c00b8011007e0d2401d401b803a004400b80590017005c032801b0015007600e8011002e01a40c0803903ae1a9c008801700d2019404c800a803b05440008017057e000a00bc01d0022005c035873301920a0a00bc01f003a004400b8028803f0074005801f099e00440248066803f007c000401d82a2004400e8025246e27e403880c9182d009600080c5001600441918567228a44ec02884db054e43540c6846505de06140398c2b0422105c22b401d8002002c15f8025009e0044191841517522efc57f82590a9e015200bc00114a2002e0088323003a002c01a89ff002e000415f803c802f004400e800b002e27fa005c0010022007401b802d0016443c7108edf19220132005c00b01020d2404240378096004400e804700d2060408f81d7006e39c2025c011003a011c0258060808f05740238082800f001c036404780020afc00e8002805300a40238cf500cf247c19a8950808f1d5c490402992ba0cd4495401d803a0542002c5b50009007603f801d099e0324033401d800201fc0088323008e03142b39145227604542c3849109b6039486a8fff003a00a4177908500e9021e00080c5002b000403b85fb005e05140c6822f002901fe032811f014e025c008832302a200040628567228a44ec028811309b61cbc153825321aa063424f820f030a503a024c55d00a900e60558038803b007419a804880e3012419b803a807b3bfc12a8edf1ade039455d803c80d700741a5803a80d300fc198804880970004008802d13fe000c2b3913b054e11942a285b50095018605c898c8017002c4c64059807e0d1c00e40178002004401a81cd04aa0b2c00b8edf1ade0394570400380060002028c0010ace05147f784db22750136000834f03ba38840ae81af008a028c075401580020a9c102801507b202c201ec001059622fc0f18a75016e4972017c5fb00c208cc035401b803602f200fc16315fe00040628b89240d006e2c68068802b000410280da802700040778a488003005404680410002027c0098070802b00040958010802707ec02d400180020234020805b009a00041148041011a016c353800d003e004c0288087023e143c01780950152006c00a402f803e004c02880010276080c0ae8cc301a9) (q (ReplayFast.packedGroup 3 0x2c00e8087007a0054022802f005200ec0238063004a023c15280350c52089a008c08900f5003e997809e801700240018005001600c405e400b80060172004c003011900160208003823e000c0024007803e00fc02580490bfa04bc003400581920152001c00500de0014001801100d2003a001c005002201940018013000a00cc002800b00220024015802102ba329403e400380ca00140088003002701648f94009804e107c01c921b003100160a880050e66004400189ff0115001e01b80930165000e008800b003e000a002c0070036002c00f802d1dfe039400485d707da107c2a680050239001e00880230016) (ReplayFast.packedGroup 1 0x30012001401880bd0002000c02f4001800e015c0058001000f000c04880090006001402d80110016001c00680050012000c115805b001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474100 : (runProg 6 (evenMask 217) (s2474100,get4 s2474100 0) p2474100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h64 h100 h105 h107 h112 h114 h120 h122 h123 h125 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2474100 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3390,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z977 u148 148),Z1549,(R u121 Z2531 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3947,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1148 71),Z1707,Z2736⟩,⟨⟨Z557,Z4019,Z557,Z557⟩,(R Z1344 u155 155),(R u71 Z2004 71),Z2869⟩,⟨⟨Z768,(R Z4095 u114 114),Z768,Z768⟩,(R Z1452 u157 157),(R Z2326 u125 125),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3756,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1000,Z1575,Z2621⟩,⟨⟨(R u65 Z411 65),Z3967,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1191,(R u107 Z1789 107),Z2760⟩,⟨⟨Z610,Z4037,Z610,Z610⟩,(R Z1374 u123 123),Z2117,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z837 65),Z4114,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1479 u125 125),Z2362,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z163,Z3908,Z163,Z163⟩,(R Z1051 u69 69),(R (R Z1613 u64 64) u160 160),Z2648⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,(R u121 Z1249 121),Z1892,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u6 Z648 6),Z4057,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R u107 Z2205 107),(R u57 Z2954 57)⟩,⟨⟨(R Z895 u114 114),(R Z4148 u114 114),(R Z895 u114 114),(R Z895 u114 114)⟩,Z1500,Z2396,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3928,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),Z1639,Z2664⟩,⟨⟨Z506,Z4003,Z506,Z506⟩,(R Z1295 u154 154),Z1952,Z2843⟩,⟨⟨(R u71 Z720 71),Z4075,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1412,(R u48 Z2242 48),Z3095⟩,⟨⟨Z937,(R Z4164 u120 120),Z937,Z937⟩,Z1525,(R (R u48 Z2457 48) u176 176),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,Z981,Z1561,(R Z2562 u178 178)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3951,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1155 71),(R (R Z1743 u100 100) u114 114),Z2745⟩,⟨⟨Z564,(R Z4025 u114 114),Z564,Z564⟩,(R Z1348 u155 155),(R u48 Z2022 48),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R Z789 u112 112),Z4099,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1456,(R u48 Z2330 48),(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3854,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1013,Z1581,Z2627⟩,⟨⟨Z425,(R Z3971 u120 120),Z425,Z425⟩,(R Z1213 u120 120),(R Z1820 u164 164),Z2765⟩,⟨⟨Z618,Z4043,Z618,Z618⟩,Z1378,(R Z2141 u170 170),(R u57 Z2927 57)⟩,⟨⟨Z849,(R Z4119 u120 120),Z849,Z849⟩,Z1483,Z2374,Z3228⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3912,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1056 u69 69),Z1622,Z2652⟩,⟨⟨Z468,Z3987,Z468,Z468⟩,(R u121 Z1257 121),(R Z1902 u69 69),Z2809⟩,⟨⟨(R u70 Z667 70),Z4061,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u57 Z3001 57)⟩,⟨⟨Z900,(R Z4152 u114 114),Z900,Z900⟩,Z1510,(R u107 Z2421 107),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3932 u120 120),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1103 70),(R u65 Z1676 65),Z2682⟩,⟨⟨(R u107 Z513 107),(R Z4007 u120 120),(R u107 Z513 107),(R u107 Z513 107)⟩,Z1301,(R u7 Z1968 7),Z2847⟩,⟨⟨(R u71 Z727 71),Z4079,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1416,(R u107 Z2259 107),(R (R Z3099 u122 122) u123 123)⟩,⟨Z947,Z1532,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,Z989,Z1565,(R Z2566 u178 178)⟩,⟨⟨Z368,(R Z3955 u100 100),Z368,Z368⟩,Z1170,Z1747,(R Z2751 u125 125)⟩,⟨⟨Z575,Z4029,Z575,Z575⟩,Z1356,(R (R Z2061 u112 112) u120 120),(R u57 Z2915 57)⟩,⟨⟨(R u65 Z821 65),(R Z4104 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1462,Z2335,(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1034,Z1585,Z2636⟩,⟨⟨Z440,Z3975,Z440,Z440⟩,(R u57 Z1220 57),(R Z1825 u164 164),Z2770⟩,⟨⟨(R Z627 u69 69),Z4047,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1382,Z2158,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z860,(R Z4133 u114 114),Z860,Z860⟩,Z1487,(R Z2379 u112 112),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3916 u100 100),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1076 6),Z1629,Z2656⟩,⟨⟨Z473,(R Z3991 u100 100),Z473,Z473⟩,Z1263,(R u70 Z1935 70),Z2813⟩,⟨⟨(R u70 Z674 70),(R Z4065 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1404,(R u48 Z2234 48),(R u57 Z3014 57)⟩,⟨⟨Z919,Z4156,Z919,Z919⟩,Z1514,(R u107 Z2427 107),Z3303⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3936,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1126 7),(R Z1687 u105 105),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z527,Z4011,Z527,Z527⟩,Z1312,(R u71 Z1988 71),(R Z2854 u120 120)⟩,⟨⟨Z735,Z4085,Z735,Z735⟩,Z1420,Z2280,(R Z3104 u122 122)⟩,⟨Z958,Z1536,(R u57 Z2496 57),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3546,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,Z1570,(R Z2615 u179 179)⟩,⟨⟨(R u65 Z399 65),Z3961,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1178,(R Z1772 u43 43),Z2755⟩,⟨⟨Z579,Z4033,Z579,Z579⟩,(R Z1370 u123 123),(R u57 Z2072 57),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z830 65),(R (R Z4109 u100 100) u120 120),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1471,(R u48 Z2343 48),Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3904,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,(R (R Z1609 u64 64) u160 160),(R Z2644 u123 123)⟩,⟨⟨Z451,Z3979,Z451,Z451⟩,(R u57 Z1229 57),Z1884,Z2788⟩,⟨⟨(R Z632 u69 69),(R Z4051 u100 100),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1386,(R (R Z2167 u105 105) u122 122),(R u57 Z2950 57)⟩,⟨⟨Z873,Z4137,Z873,Z873⟩,Z1492,(R u48 Z2385 48),Z3245⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3922,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1089 70),Z1635,Z2660⟩,⟨⟨(R Z496 u43 43),Z3997,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1291 u154 154),(R u70 Z1946 70),Z2820⟩,⟨⟨Z682,Z4071,Z682,Z682⟩,Z1408,Z2238,(R (R Z3075 u64 64) u188 188)⟩,⟨⟨Z929,Z4160,Z929,Z929⟩,Z1519,(R u48 Z2439 48),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3943,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),Z1698,Z2727⟩,⟨⟨(R Z552 u140 140),Z4015,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1320 u122 122),(R u71 Z1999 71),Z2862⟩,⟨⟨(R u48 Z752 48),Z4089,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1427,Z2311,(R u57 Z3112 57)⟩,⟨(R Z973 u148 148),Z1540,Z2511,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,Z978,Z1550,(R u121 Z2532 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3948,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1150 71),Z1710,Z2738⟩,⟨⟨Z560,(R Z4020 u100 100),Z560,Z560⟩,(R Z1345 u155 155),Z2005,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z771,Z4096,Z771,Z771⟩,(R Z1453 u157 157),(R (R Z2327 u105 105) u125 125),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3773,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1001,Z1576,Z2623⟩,⟨⟨(R Z417 u105 105),Z3968,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1194,(R Z1795 u100 100),Z2761⟩,⟨⟨Z612,Z4039,Z612,Z612⟩,Z1375,(R Z2138 u170 170),(R u57 Z2924 57)⟩,⟨⟨Z840,(R Z4116 u114 114),Z840,Z840⟩,(R Z1480 u125 125),Z2363,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z164,Z3909,Z164,Z164⟩,(R Z1053 u69 69),Z1614,Z2649⟩,⟨⟨Z460,Z3984,Z460,Z460⟩,(R u121 Z1251 121),Z1895,Z2806⟩,⟨⟨(R u6 Z653 6),Z4058,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,(R u107 Z2214 107),(R u57 Z2955 57)⟩,⟨⟨(R Z896 u114 114),(R (R Z4149 u114 114) u120 120),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1505,Z2398,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3929,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1099 70),(R u1 Z1644 1),Z2665⟩,⟨⟨(R u107 Z507 107),Z4004,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1296,Z1958,Z2844⟩,⟨⟨(R u71 Z721 71),Z4076,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1413,Z2243,Z3096⟩,⟨⟨Z939,Z4165,Z939,Z939⟩,Z1526,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,Z984,Z1562,(R Z2563 u178 178)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3952,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1156 71),(R Z1744 u114 114),(R Z2747 u125 125)⟩,⟨⟨Z566,Z4026,Z566,Z566⟩,Z1351,Z2023,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z791 u112 112),Z4100,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1457,(R u48 Z2331 48),(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1019,Z1582,Z2630⟩,⟨⟨Z431,(R Z3972 u120 120),Z431,Z431⟩,(R Z1214 u120 120),(R Z1821 u164 164),Z2766⟩,⟨⟨Z619,(R Z4044 u120 120),Z619,Z619⟩,Z1379,(R Z2143 u170 170),(R u57 Z2928 57)⟩,⟨⟨Z854,Z4120,Z854,Z854⟩,Z1484,(R Z2376 u112 112),Z3231⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3913,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1057,Z1623,Z2653⟩,⟨⟨Z469,Z3988,Z469,Z469⟩,(R u121 Z1258 121),Z1905,Z2810⟩,⟨⟨(R u70 Z668 70),Z4062,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R (R u107 Z2221 107) u123 123),(R u57 Z3003 57)⟩,⟨⟨Z907,Z4153,Z907,Z907⟩,Z1511,Z2422,Z3291⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3933,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1105,(R u65 Z1679 65),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨⟨(R u107 Z516 107),(R Z4008 u120 120),(R u107 Z516 107),(R u107 Z516 107)⟩,Z1303,(R u7 Z1976 7),Z2849⟩,⟨⟨(R u71 Z729 71),Z4081,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,Z2265,(R (R Z3100 u122 122) u123 123)⟩,⟨Z950,Z1533,Z2488,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,Z1566,(R Z2567 u178 178)⟩,⟨⟨(R u1 Z373 1),(R Z3956 u100 100),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1172,Z1749,(R Z2752 u125 125)⟩,⟨⟨Z576,Z4030,Z576,Z576⟩,Z1360,(R (R (R Z2062 u100 100) u112 112) u120 120),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z824 65),(R (R Z4106 u100 100) u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1465,(R u48 Z2340 48),(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3901,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1035,Z1586,Z2639⟩,⟨⟨Z443,Z3976,Z443,Z443⟩,(R u57 Z1223 57),Z1880,Z2771⟩,⟨⟨(R Z628 u69 69),Z4048,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1383,Z2161,(R u57 Z2947 57)⟩,⟨⟨Z863,Z4134,Z863,Z863⟩,Z1488,(R Z2381 u112 112),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3917,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1077 6),Z1632,Z2657⟩,⟨⟨Z474,(R Z3992 u100 100),Z474,Z474⟩,Z1269,(R u70 Z1938 70),Z2814⟩,⟨⟨(R u70 Z676 70),Z4066,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1405,(R u48 Z2235 48),Z3052⟩,⟨⟨Z921,Z4157,Z921,Z921⟩,Z1516,(R Z2432 u112 112),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3937,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),Z1693,(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,⟨⟨Z534,Z4012,Z534,Z534⟩,(R Z1317 u122 122),(R u71 Z1993 71),(R Z2855 u120 120)⟩,⟨⟨Z739,(R Z4086 u120 120),Z739,Z739⟩,Z1421,(R Z2299 u173 173),(R u57 Z3106 57)⟩,⟨Z962,Z1537,(R u57 Z2497 57),Z3375⟩⟩⟩,⟨⟨⟨⟨Z35,Z3603,Z35,Z35⟩,Z996,Z1571,(R Z2616 u179 179)⟩,⟨⟨(R u65 Z402 65),Z3962,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1181,(R u107 Z1783 107),Z2756⟩,⟨⟨Z580,Z4034,Z580,Z580⟩,(R Z1371 u123 123),(R u57 Z2074 57),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z832 65),(R Z4110 u100 100),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1476 u125 125),(R u48 Z2345 48),Z3204⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,Z1043,(R (R Z1610 u64 64) u160 160),(R Z2645 u123 123)⟩,⟨⟨Z453,Z3980,Z453,Z453⟩,(R u57 Z1234 57),Z1886,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z633,Z4052,Z633,Z633⟩,Z1387,(R (R Z2168 u105 105) u122 122),(R u57 Z2951 57)⟩,⟨⟨Z876,Z4138,Z876,Z876⟩,Z1493,(R u48 Z2386 48),Z3246⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3925 u114 114),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1091 70),Z1636,Z2661⟩,⟨⟨Z501,Z3998,Z501,Z501⟩,(R Z1292 u154 154),(R u70 Z1949 70),Z2821⟩,⟨⟨(R u7 Z706 7),Z4072,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,Z2239,(R Z3076 u188 188)⟩,⟨⟨Z931,Z4161,Z931,Z931⟩,Z1520,(R u48 Z2442 48),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3944,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),Z1701,Z2729⟩,⟨⟨(R Z553 u140 140),Z4016,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2863⟩,⟨⟨(R u48 Z755 48),(R Z4090 u100 100),(R u48 Z755 48),(R u48 Z755 48)⟩,Z1428,Z2317,(R u57 Z3116 57)⟩,⟨(R Z974 u148 148),Z1541,(R u121 Z2525 121),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3425,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z979,Z1552,(R Z2537 u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3949,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1152 71),Z1724,Z2739⟩,⟨⟨Z562,Z4021,Z562,Z562⟩,(R Z1346 u155 155),(R u48 Z2016 48),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z777,Z4097,Z777,Z777⟩,(R Z1454 u157 157),(R (R Z2328 u105 105) u125 125),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3816,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1002,Z1578,Z2624⟩,⟨⟨Z421,Z3969,Z421,Z421⟩,Z1200,Z1800,Z2762⟩,⟨⟨Z613,(R Z4041 u114 114),Z613,Z613⟩,Z1376,(R Z2139 u170 170),(R u57 Z2925 57)⟩,⟨⟨Z845,Z4117,Z845,Z845⟩,Z1481,Z2365,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3910,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1054 u69 69),Z1617,Z2650⟩,⟨⟨Z463,Z3985,Z463,Z463⟩,(R u121 Z1252 121),(R Z1900 u69 69),Z2807⟩,⟨⟨(R u70 Z661 70),(R Z4059 u120 120),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u57 Z2956 57)⟩,⟨⟨(R Z897 u114 114),(R Z4150 u114 114),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1508,(R u107 Z2419 107),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3930,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1100 70),(R u65 Z1670 65),Z2666⟩,⟨⟨(R u107 Z510 107),Z4005,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1297,(R u7 Z1965 7),Z2845⟩,⟨⟨(R u71 Z723 71),Z4077,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1414,(R u107 Z2252 107),Z3097⟩,⟨⟨Z942,Z4166,Z942,Z942⟩,Z1528,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R u65 Z25 65),(R u65 Z25 65)⟩,Z986,Z1563,(R Z2564 u178 178)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3953,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1158,(R (R Z1745 u100 100) u114 114),(R Z2748 u125 125)⟩,⟨⟨Z568,Z4027,Z568,Z568⟩,Z1353,(R u48 Z2025 48),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z792,Z4101,Z792,Z792⟩,Z1459,(R u48 Z2332 48),(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1027 u5 5),Z1583,Z2632⟩,⟨⟨Z433,Z3973,Z433,Z433⟩,(R Z1215 u120 120),(R Z1823 u164 164),Z2767⟩,⟨⟨Z622,Z4045,Z622,Z622⟩,Z1380,Z2154,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z856,Z4121,Z856,Z856⟩,Z1485,(R Z2377 u112 112),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3914,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1065 6),Z1626,Z2654⟩,⟨⟨Z471,Z3989,Z471,Z471⟩,(R u121 Z1260 121),(R u6 Z1924 6),Z2811⟩,⟨⟨(R u70 Z670 70),Z4063,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1402,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u57 Z3010 57)⟩,⟨⟨Z913,(R Z4154 u120 120),Z913,Z913⟩,Z1512,Z2424,Z3294⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3934,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1110,(R u65 Z1682 65),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨(R u107 Z519 107),Z4009,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1307,(R u7 Z1977 7),Z2850⟩,⟨⟨(R u71 Z730 71),(R Z4083 u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1418,(R (R Z2275 u100 100) u112 112),(R (R Z3101 u122 122) u123 123)⟩,⟨Z951,Z1534,(R u57 Z2490 57),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,Z1567,Z2594⟩,⟨⟨(R u1 Z377 1),Z3957,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1174,Z1752,Z2753⟩,⟨⟨Z577,Z4031,Z577,Z577⟩,Z1362,(R (R (R Z2063 u100 100) u112 112) u120 120),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z826 65),(R Z4107 u100 100),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1466,(R u48 Z2341 48),Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3902,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1037,Z1587,(R Z2641 u123 123)⟩,⟨⟨Z448,Z3977,Z448,Z448⟩,(R u57 Z1225 57),Z1881,Z2778⟩,⟨⟨(R Z630 u69 69),Z4049,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1384,(R (R Z2164 u105 105) u122 122),(R u57 Z2948 57)⟩,⟨⟨Z866,Z4135,Z866,Z866⟩,Z1490,Z2382,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3918,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1079 u150 150),Z1633,Z2658⟩,⟨⟨Z477,Z3993,Z477,Z477⟩,Z1286,(R u70 Z1940 70),Z2815⟩,⟨⟨(R u70 Z677 70),Z4068,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1406,(R u48 Z2236 48),(R (R Z3073 u64 64) u188 188)⟩,⟨⟨Z926,(R Z4158 u120 120),Z926,Z926⟩,Z1517,(R u48 Z2436 48),(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3938,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),Z1694,Z2700⟩,⟨⟨(R Z550 u140 140),Z4013,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1318 u122 122),(R u71 Z1994 71),(R Z2856 u120 120)⟩,⟨⟨(R u48 Z746 48),Z4087,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1422,Z2304,(R u57 Z3110 57)⟩,⟨Z965,Z1538,(R u57 Z2499 57),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3645,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,Z1572,(R Z2618 u179 179)⟩,⟨⟨(R u65 Z405 65),(R Z3965 u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1184,Z1784,Z2757⟩,⟨⟨(R Z602 u5 5),Z4035,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1372 u123 123),(R u57 Z2081 57),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z834 65),(R Z4111 u100 100),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1477 u125 125),Z2360,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3906,Z161,Z161⟩,Z1045,(R (R Z1611 u64 64) u160 160),(R Z2646 u123 123)⟩,⟨⟨Z454,Z3981,Z454,Z454⟩,(R u57 Z1235 57),Z1889,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u6 Z635 6),Z4054,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1388,(R u107 Z2201 107),(R u57 Z2952 57)⟩,⟨⟨Z882,Z4139,Z882,Z882⟩,Z1494,(R u48 Z2390 48),Z3247⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3926 u114 114),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),Z1637,Z2662⟩,⟨⟨Z503,(R Z4001 u114 114),Z503,Z503⟩,(R Z1293 u154 154),(R u70 Z1950 70),Z2823⟩,⟨⟨(R u71 Z714 71),(R Z4073 u120 120),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,(R u48 Z2240 48),(R (R Z3077 u64 64) u188 188)⟩,⟨⟨Z933,(R Z4162 u120 120),Z933,Z933⟩,Z1522,(R u48 Z2448 48),Z3317⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3945,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),Z1704,Z2730⟩,⟨⟨Z554,Z4017,Z554,Z554⟩,Z1322,(R u71 Z2002 71),Z2865⟩,⟨⟨(R u48 Z758 48),Z4091,(R u48 Z758 48),(R u48 Z758 48)⟩,(R Z1450 u157 157),(R (R Z2323 u105 105) u125 125),(R u57 Z3117 57)⟩,⟨(R Z975 u148 148),Z1544,(R u121 Z2528 121),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,Z1553,Z2560⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3950,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1153 71),(R (R Z1742 u100 100) u114 114),Z2742⟩,⟨⟨Z563,Z4023,Z563,Z563⟩,(R Z1347 u155 155),(R u48 Z2019 48),(R Z2882 u184 184)⟩,⟨⟨(R Z787 u112 112),(R Z4098 u120 120),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1455,Z2329,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3823,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1003,Z1579,Z2626⟩,⟨⟨Z424,Z3970,Z424,Z424⟩,(R Z1212 u120 120),Z1803,Z2764⟩,⟨⟨Z616,Z4042,Z616,Z616⟩,Z1377,(R Z2140 u170 170),(R u57 Z2926 57)⟩,⟨⟨Z847,Z4118,Z847,Z847⟩,Z1482,Z2372,Z3211⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3911,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1055 u69 69),Z1620,Z2651⟩,⟨⟨Z466,Z3986,Z466,Z466⟩,(R u121 Z1255 121),(R Z1901 u69 69),Z2808⟩,⟨⟨(R u70 Z664 70),Z4060,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u57 Z3000 57)⟩,⟨⟨Z898,(R Z4151 u114 114),Z898,Z898⟩,Z1509,(R u107 Z2420 107),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3931 u120 120),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1102 70),(R u65 Z1673 65),Z2667⟩,⟨⟨Z512,Z4006,Z512,Z512⟩,Z1298,(R u7 Z1967 7),Z2846⟩,⟨⟨(R u71 Z726 71),(R Z4078 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,(R u107 Z2253 107),Z3098⟩,⟨⟨Z945,Z4167,Z945,Z945⟩,Z1531,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,Z987,Z1564,(R Z2565 u178 178)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3954,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,Z1746,(R Z2750 u125 125)⟩,⟨⟨Z574,(R Z4028 u120 120),Z574,Z574⟩,Z1354,(R u48 Z2028 48),(R u57 Z2914 57)⟩,⟨⟨(R u1 Z795 1),(R Z4102 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,(R u48 Z2333 48),(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z1584,Z2633⟩,⟨⟨Z437,Z3974,Z437,Z437⟩,Z1216,(R Z1824 u164 164),Z2768⟩,⟨⟨Z625,Z4046,Z625,Z625⟩,Z1381,Z2156,(R u121 Z2943 121)⟩,⟨⟨Z858,Z4122,Z858,Z858⟩,Z1486,(R Z2378 u112 112),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3915 u100 100),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1073 6),Z1628,Z2655⟩,⟨⟨Z472,Z3990,Z472,Z472⟩,(R u121 Z1261 121),(R u6 Z1925 6),Z2812⟩,⟨⟨(R u70 Z673 70),Z4064,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1403,Z2223,(R u57 Z3012 57)⟩,⟨⟨Z916,Z4155,Z916,Z916⟩,Z1513,(R u107 Z2425 107),Z3297⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3935,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1120 7),(R u65 Z1685 65),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,⟨⟨Z521,Z4010,Z521,Z521⟩,Z1309,(R u7 Z1978 7),(R Z2853 u120 120)⟩,⟨⟨(R u71 Z732 71),Z4084,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1419,Z2276,(R (R Z3102 u122 122) u123 123)⟩,⟨Z952,Z1535,(R u57 Z2493 57),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,Z993,Z1569,Z2613⟩,⟨⟨(R u65 Z396 65),Z3958,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1176,(R Z1768 u43 43),Z2754⟩,⟨⟨Z578,Z4032,Z578,Z578⟩,Z1365,(R u57 Z2070 57),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z828 65),(R Z4108 u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1468,(R u48 Z2342 48),Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3903,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1039,(R Z1608 u160 160),(R Z2642 u123 123)⟩,⟨⟨Z450,Z3978,Z450,Z450⟩,(R u57 Z1226 57),Z1883,Z2787⟩,⟨⟨(R Z631 u69 69),Z4050,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1385,(R (R Z2166 u105 105) u122 122),(R u57 Z2949 57)⟩,⟨⟨Z872,(R Z4136 u120 120),Z872,Z872⟩,Z1491,(R u48 Z2384 48),(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3921,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1086 70),Z1634,Z2659⟩,⟨⟨Z480,Z3994,Z480,Z480⟩,(R Z1290 u154 154),(R u70 Z1941 70),Z2817⟩,⟨⟨(R u70 Z679 70),(R Z4070 u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1407,Z2237,(R (R Z3074 u64 64) u188 188)⟩,⟨⟨Z928,Z4159,Z928,Z928⟩,Z1518,(R u48 Z2437 48),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3942,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1130 7),Z1695,Z2707⟩,⟨⟨(R Z551 u140 140),Z4014,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1319 u122 122),(R u71 Z1997 71),(R Z2857 u120 120)⟩,⟨⟨(R u48 Z749 48),Z4088,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1426,Z2306,(R u57 Z3111 57)⟩,⟨Z966,Z1539,(R u57 Z2503 57),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3651,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z999,Z1573,(R Z2619 u179 179)⟩,⟨⟨(R u65 Z408 65),(R Z3966 u114 114),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1190,(R u107 Z1786 107),Z2758⟩,⟨⟨Z609,(R Z4036 u100 100),Z609,Z609⟩,(R Z1373 u123 123),(R u57 Z2083 57),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z835 65),(R Z4112 u100 100),(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1478 u125 125),Z2361,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z162,Z3907,Z162,Z162⟩,Z1048,(R (R Z1612 u64 64) u160 160),Z2647⟩,⟨⟨Z457,Z3982,Z457,Z457⟩,(R u121 Z1246 121),Z1890,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u6 Z647 6),(R Z4056 u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R u107 Z2203 107),(R u57 Z2953 57)⟩,⟨⟨(R Z894 u114 114),(R Z4147 u114 114),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1499,(R u48 Z2392 48),Z3257⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3927,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),Z1638,Z2663⟩,⟨⟨(R u107 Z504 107),(R Z4002 u114 114),(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1294 u154 154),(R u70 Z1951 70),Z2824⟩,⟨⟨(R u71 Z717 71),Z4074,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,(R u48 Z2241 48),(R (R Z3078 u64 64) u188 188)⟩,⟨⟨Z935,(R Z4163 u120 120),Z935,Z935⟩,Z1523,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3318⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3946,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1146 71),Z1705,Z2733⟩,⟨⟨Z556,Z4018,Z556,Z556⟩,(R Z1343 u155 155),(R u71 Z2003 71),Z2866⟩,⟨⟨Z760,Z4093,Z760,Z760⟩,(R Z1451 u157 157),(R (R Z2325 u105 105) u125 125),(R u57 Z3118 57)⟩,⟨(R Z976 u148 148),Z1547,(R u121 Z2529 121),Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474100 ok2474100)
