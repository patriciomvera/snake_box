import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 12175328513094859710530) (lf 66528037642343)) (node (node (lf 954848893111279762) (lf 3309923) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538930286629) (lf 132506252353743) (lf 110621361578709332299202606)) (node (node (lf 4093878293) (lf 139648178307096) (lf 4093878293) (lf 4093878293)) (lf 4094124061) (lf 51133398212635) (lf 8523833451)) (node (node (lf 11476967587) (lf 126458199326806) (lf 11476967587) (lf 11476967587)) (lf 1663171) (lf 69825364451359) (lf 3383707))) (node (node (node (lf 13423149193) (lf 3195205) (lf 13423149193) (lf 13423149193)) (lf 368677) (lf 6241787981) (lf 136905372803273)) (node (node (lf 1253401) (lf 3375473) (lf 1253401) (lf 1253401)) (lf 12416508055) (lf 1761427) (lf 140203773452495)) (node (node (lf 2214846491) (lf 109963242962996) (lf 2214846491) (lf 2214846491)) (lf 139100906021045) (lf 53332555816989) (lf 2089087)) (node (node (lf 56627600613411) (lf 128657893703776) (lf 56627600613411) (lf 56627600613411)) (lf 56629748359235) (lf 140202699579599) (lf 3490067))) (node (node (node (lf 13825851550) (lf 3342667) (lf 13825851550) (lf 13825851550)) (lf 4228243495) (lf 7449747535) (lf 131407411765419)) (node (node (lf 7969822190145161576596) (lf 3506553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8120639513) (lf 188022327394326) (lf 132507192074417)) (node (node (lf 12819095707) (lf 123157785346106) (lf 12819095707) (lf 12819095707)) (lf 11732696719070832476190) (lf 139103322218715) (lf 140754602934462)) (node (node (lf 1384489) (lf 131957099724906) (lf 1384489) (lf 1384489)) (lf 127008023109831) (lf 123709890961617) (lf 3195163))) (node (node (node (lf 29138736029715) (lf 3539287) (lf 29138736029715) (lf 29138736029715)) (lf 7583703087) (lf 16040714439) (lf 62129856929895)) (node (node (lf 102814874558611) (lf 3506559) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487963) (lf 123709622493385) (lf 206716307046456)) (node (node (lf 123705863954585) (lf 136352864600136) (lf 123705863954585) (lf 123705863954585)) (lf 1441185969646010400) (lf 9298154428528259072156) (lf 1157563659344281824)) (node (lf 101716705222793) (lf 128107132035269) (lf 61029808365639) (lf 3375401)))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 129207314784459) (lf 66527500754985)) (node (node (lf 47830433718291) (lf 3457383) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608782356) (lf 132506252353737) (lf 132507192090831)) (node (node (lf 10805813403) (lf 116559507521576) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 12765696388745191309338) (lf 8255266875)) (node (node (lf 29139809902627) (lf 138552827412566) (lf 29139809902627) (lf 29139809902627)) (lf 46734412161093) (lf 105785658228184424664121374) (lf 3178765))) (node (node (node (lf 147339658756124) (lf 3211591) (lf 147339658756124) (lf 147339658756124)) (lf 12684992683) (lf 761933) (lf 1117024664621465800)) (node (node (lf 10330428896601853558792) (lf 3359091) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12349390998) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 2080595991) (lf 123157382692916) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 68725718605901) (lf 1720444884832075870)) (node (node (lf 1324114368627269666) (lf 139653010145376) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 56630687883331) (lf 9371954918371161194654) (lf 3227925))) (node (node (node (lf 3422724115) (lf 3342673) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 6375989319) (lf 15772237994)) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (lf 16711622837) (lf 14967038151) (lf 1085498367650955440)) (node (node (lf 14966841503) (lf 131953878499386) (lf 14966841503) (lf 14966841503)) (lf 140200551866543) (lf 139103053766813) (lf 141304359002353)) (node (node (lf 89464347826474012186542088) (lf 136355548954736) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1646665) (lf 9445746397716005191840) (lf 3408159))) (node (node (node (lf 46731190542357) (lf 3277149) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 53331750412361) (lf 69826572574823)) (node (node (lf 120409073901723) (lf 102264782405656) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124557991190806554) (lf 119311307448473) (lf 141303956054201)) (node (node (lf 123156108132504) (lf 119860995244116) (lf 123156108132504) (lf 123156108132504)) (lf 1597507) (lf 53332690034767) (lf 3219847)) (node (lf 8560118005452542083208) (lf 119311039013001) (lf 13208337187768711561254) (lf 3522857)))) (node (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 981897982156300482) (lf 62129453998121)) (node (node (lf 10268893331) (lf 3178861) (lf 10268893331) (lf 10268893331)) (lf 103916265447589) (lf 1080987069898670280) (lf 132507192058031)) (node (node (lf 10805813397) (lf 1376296) (lf 10805813397) (lf 10805813397)) (lf 4094074909) (lf 14832853147) (lf 8389615677)) (node (node (lf 95119098552483) (lf 126458467762266) (lf 95119098552483) (lf 95119098552483)) (lf 117111478853827) (lf 123710025162959) (lf 3293453))) (node (node (node (lf 13691617436) (lf 3408201) (lf 13691617436) (lf 13691617436)) (lf 846773498580123812) (lf 14027432133) (lf 1117024664621220008)) (node (node (lf 101715094462613) (lf 3506547) (lf 101715094462613) (lf 101715094462613)) (lf 3825639465) (lf 186922681532436) (lf 1974385)) (node (node (lf 6375596055) (lf 131953475846196) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 53332555767837) (lf 1720444884026638398)) (node (node (lf 11745435815) (lf 2031736) (lf 11745435815) (lf 11745435815)) (lf 12027736550504854511682) (lf 53332690051153) (lf 3227927))) (node (node (node (lf 10109040946669330530323) (lf 3473749) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 12819226795) (lf 14027448523) (lf 7584178221)) (node (node (lf 50031738740763) (lf 3473789) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 999917878962077846) (lf 1007715)) (node (node (lf 53328528793625) (lf 116561655005256) (lf 53328528793625) (lf 53328528793625)) (lf 1144019321196232862) (lf 139103322218701) (lf 141304358904033)) (node (node (lf 128104447402149) (lf 139654620758136) (lf 128104447402149) (lf 128104447402149)) (lf 12101532526851584983048) (lf 7181492323) (lf 3359011))) (node (node (node (lf 10182981046451145187346) (lf 3342687) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959857203) (lf 62128917192781) (lf 69826572574767)) (node (node (lf 981886983818403986) (lf 119856968712216) (lf 981886983818403986) (lf 981886983818403986)) (lf 104466222637226) (lf 136904298930329) (lf 140754200232120)) (node (node (lf 2885984291) (lf 128657088397396) (lf 2885984291) (lf 2885984291)) (lf 5033746499) (lf 69825498701911) (lf 3293443)) (node (lf 25841543503907) (lf 8560262138234951729288) (lf 128108608413863) (lf 3260715)))) (node (node (node (node (lf 145140367032329) (lf 3506497) (lf 145140367032329) (lf 145140367032329)) (lf 368683) (lf 5436448843) (lf 132506789404841)) (node (node (lf 10671546515) (lf 3162479) (lf 10671546515) (lf 10671546515)) (lf 101167217803412) (lf 1745091) (lf 131407411994831)) (node (node (lf 14832345237) (lf 136350717116456) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 1810525) (lf 17181941980)) (node (node (lf 94569275629730) (lf 138553095848026) (lf 94569275629730) (lf 94569275629730)) (lf 116561924366530) (lf 140202833862815) (lf 3244303))) (node (node (node (lf 148439304618014) (lf 3162443) (lf 148439304618014) (lf 148439304618014)) (lf 7449485359) (lf 1695823) (lf 7181459531)) (node (node (lf 119307280507017) (lf 3408249) (lf 119307280507017) (lf 119307280507017)) (lf 66524279119913) (lf 52232641372183) (lf 7583965233)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 8523341871) (lf 68725718556701) (lf 141304358756543)) (node (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (lf 127007486189767) (lf 1585320401457348640) (lf 3408153))) (node (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 13893198023) (lf 8389533741)) (node (node (lf 10404369013426501156891) (lf 3383707) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1116994424494424216) (lf 123709622509721) (lf 2039929)) (node (node (lf 6509830173) (lf 1638472) (lf 6509830173) (lf 6509830173)) (lf 4228259873) (lf 9298167940976811344076) (lf 141303956250849)) (node (lf 128104447402121) (lf 119311039013063) (lf 7181459491) (lf 3309861))) (node (node (node (lf 117110136283283) (lf 3473761) (lf 117110136283283) (lf 117110136283283)) (lf 3959840787) (lf 12396716473473078771788) (lf 69826438324271)) (node (node (lf 6241361947) (lf 128653061865496) (lf 6241361947) (lf 6241361947)) (lf 104466155389082) (lf 9150593986187843240088) (lf 8523849851)) (node (node (lf 3422904355) (lf 139652204838996) (lf 3422904355) (lf 3422904355)) (lf 13624713411) (lf 52232909938767) (lf 3449251)) (node (lf 10994520702001000833058) (lf 58829979623499) (lf 127558852591782) (lf 3375413))))) (node (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 120410416455883) (lf 62129454243913)) (node (node (lf 954862087250813074) (lf 3359079) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339638464533) (lf 123709085556937) (lf 110621361574202983892762670)) (node (node (lf 6241361941) (lf 98967321215016) (lf 6241361941) (lf 6241361941)) (lf 8389107771) (lf 12765696389844770185290) (lf 8523833435)) (node (node (lf 11476983971) (lf 128657222615126) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 69825364418639) (lf 3178761))) (node (node (node (lf 368669) (lf 3227973) (lf 368669) (lf 368669)) (lf 499757) (lf 663629) (lf 136905372803241)) (node (node (lf 18143619768341) (lf 3441009) (lf 18143619768341) (lf 18143619768341)) (lf 12819161239) (lf 1794243) (lf 140203773452463)) (node (node (lf 2214846487) (lf 116560312827956) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 51133398294605) (lf 69827243663423)) (node (node (lf 56628003282983) (lf 131956428636256) (lf 56628003282983) (lf 56628003282983)) (lf 47834058006599) (lf 140202699579551) (lf 3522835))) (node (node (node (lf 1204243) (lf 3440975) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 5302214727) (lf 15973834954)) (node (node (lf 7969822186296669536392) (lf 3539321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279021593) (lf 1540282755446259734) (lf 141303419314385)) (node (node (lf 14966579355) (lf 1523770) (lf 14966579355) (lf 14966579355)) (lf 12819325103) (lf 123709890977949) (lf 1153061708313116862)) (node (node (lf 22542605918217) (lf 136355146301546) (lf 22542605918217) (lf 22542605918217)) (lf 963883583378350274) (lf 141302345441441) (lf 3244315))) (node (node (node (lf 46730922074131) (lf 3359067) (lf 46730922074131) (lf 46730922074131)) (lf 3288703017) (lf 16040845519) (lf 69826572574827)) (node (node (lf 120409073885339) (lf 3539327) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665770) (lf 136904298930389) (lf 206716307046456)) (node (node (lf 123705863938201) (lf 138551887888456) (lf 123705863938201) (lf 123705863938201)) (lf 1441185969645944864) (lf 9298167940976408625308) (lf 3162371)) (node (lf 128105521225897) (lf 128107668906181) (lf 61029808136231) (lf 3408169)))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 129206509461699) (lf 57731273269289)) (node (node (lf 47830836387863) (lf 3506535) (lf 47830836387863) (lf 47830836387863)) (lf 11363446580124630417428) (lf 1008921229322191048) (lf 132507192090799)) (node (node (lf 10537361557) (lf 117659019165736) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 12765696389844702937114) (lf 8255135803)) (node (node (lf 29140078370853) (lf 139652339056726) (lf 29140078370853) (lf 29140078370853)) (lf 1459208065542299714) (lf 123710025195727) (lf 3195149))) (node (node (node (lf 1417373) (lf 3227975) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 14027432139) (lf 1117024664621465768)) (node (node (lf 10330428900450345598984) (lf 3391859) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 104465954029718) (lf 51132995510293) (lf 9372026984762365821102)) (node (node (lf 4228112411) (lf 1474612) (lf 4228112411) (lf 4228112411)) (lf 851282596235411612) (lf 68725718605853) (lf 1720444884832075838)) (node (node (lf 96218610196643) (lf 1884262) (lf 96218610196643) (lf 96218610196643)) (lf 56630687948871) (lf 9371954918370892693662) (lf 3277077))) (node (node (node (lf 1812127763) (lf 3375445) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 7449731143) (lf 130857655943338)) (node (node (lf 50031738724379) (lf 3391869) (lf 50031738724379) (lf 50031738724379)) (lf 12416524441) (lf 14967038103) (lf 1153054011731607728)) (node (node (lf 8191210140627843104918) (lf 136351925076026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866527) (lf 123709890928845) (lf 141304359002337)) (node (node (lf 89464347826477860678582280) (lf 138554572243056) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 44535120453701) (lf 9445746397716005126304) (lf 3178785))) (node (node (node (lf 46732801155093) (lf 3162463) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 62128917192783) (lf 62129856897103)) (node (node (lf 120409073868947) (lf 109961363914776) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559979) (lf 136903762026649) (lf 136904835801273)) (node (node (lf 123156108116120) (lf 123159530176596) (lf 123156108116120) (lf 123156108116120)) (lf 4765294659) (lf 69825498701915) (lf 3227907)) (node (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 13208364209916567142438) (lf 3162411)))) (node (node (node (node (lf 40134926082057) (lf 3375425) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064430763) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 10671562903) (lf 3195245) (lf 10671562903) (lf 10671562903)) (lf 103916265447573) (lf 1080987069898653896) (lf 140203907735759)) (node (node (lf 12684894365) (lf 126455112319016) (lf 12684894365) (lf 12684894365)) (lf 8389107765) (lf 14967070875) (lf 8389369917)) (node (node (lf 99517145063587) (lf 128657491050586) (lf 99517145063587) (lf 99517145063587)) (lf 117111747322053) (lf 140202833862871) (lf 3326221))) (node (node (node (lf 385055) (lf 3424585) (lf 385055) (lf 385055)) (lf 1433647) (lf 14832771277) (lf 1925227)) (node (node (lf 119307280507029) (lf 3539315) (lf 119307280507029) (lf 119307280507029)) (lf 3825639449) (lf 14832803989) (lf 7584211025)) (node (node (lf 6375858207) (lf 136351522422836) (lf 6375858207) (lf 6375858207)) (lf 4228341807) (lf 68725987057741) (lf 14093884496544365527102)) (node (node (lf 127005338443943) (lf 2064508) (lf 127005338443943) (lf 127005338443943)) (lf 113812943986883) (lf 53332689952801) (lf 3277079))) (node (node (node (lf 10134659219) (lf 3490133) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 14027448519) (lf 8389484621)) (node (node (lf 50031738707987) (lf 3506557) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 136903762043093) (lf 1007667)) (node (node (lf 6509830175) (lf 117661166649416) (lf 6509830175) (lf 6509830175)) (lf 4228358201) (lf 139103322218653) (lf 141304224751857)) (node (node (lf 101716705222823) (lf 139654889193596) (lf 101716705222823) (lf 101716705222823)) (lf 12101532530700077023240) (lf 6913024067) (lf 3178789))) (node (node (node (lf 10182981059645553156114) (lf 3375457) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3557187619) (lf 62128917192777) (lf 69826438324327)) (node (node (lf 2214830107) (lf 123155503644696) (lf 2214830107) (lf 2214830107)) (lf 104466222637210) (lf 136903761928345) (lf 136904768684216)) (node (node (lf 6644080675) (lf 131955623329876) (lf 6644080675) (lf 6644080675)) (lf 6644359235) (lf 53332690001951) (lf 3326211)) (node (lf 58827831877675) (lf 8560262142083443769480) (lf 131407143297191) (lf 3309867)))) (node (node (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 5167996997) (lf 136904835915977)) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (lf 103366241058964) (lf 1745043) (lf 131407411994799)) (node (node (lf 14832607389) (lf 138549740404776) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 53332555817045) (lf 17181941948)) (node (node (lf 98967590576290) (lf 139652607492186) (lf 98967590576290) (lf 98967590576290)) (lf 116561924391109) (lf 140202699612375) (lf 3260687))) (node (node (node (lf 1433759) (lf 3195211) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 5436465227) (lf 7181459499)) (node (node (lf 119309428007063) (lf 3424633) (lf 119309428007063) (lf 119309428007063)) (lf 66524279119897) (lf 188022797295686) (lf 13577312605488242360368)) (node (node (lf 12819112095) (lf 116560715481146) (lf 12819112095) (lf 12819112095)) (lf 8523341855) (lf 105180088500219139439820828) (lf 140203773386943)) (node (node (lf 15503515811) (lf 136354877866086) (lf 15503515811) (lf 15503515811)) (lf 127008023060679) (lf 1585320401457250336) (lf 3424537))) (node (node (node (lf 1237139) (lf 3424599) (lf 1237139) (lf 1237139)) (lf 8781505959783715651750) (lf 14966972619) (lf 1639371844128178220)) (node (node (lf 10404369013426501148690) (lf 3408255) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1531963) (lf 136903762043081) (lf 25233924200)) (node (node (lf 6509830169) (lf 126457259802696) (lf 6509830169) (lf 6509830169)) (lf 4094107681) (lf 8265136760400524181660) (lf 1157564759124410592)) (node (lf 128104984289445) (lf 114912455614601) (lf 13060772241828601151522) (lf 3211559))) (node (node (node (lf 99516339658901) (lf 3490145) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 114912858317001) (lf 69826438291535)) (node (node (lf 2214830101) (lf 131951596797976) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 9150562459341049888920) (lf 8389615723)) (node (node (lf 6644129827) (lf 119861129461846) (lf 6644129827) (lf 6644129827)) (lf 1614019) (lf 69825364451415) (lf 3482023)) (node (lf 10994736874783114616866) (lf 58829979639883) (lf 1071984270166769830) (lf 3391797))))) (node (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 129206509478091) (lf 62129454243881)) (node (node (lf 954862087519248530) (lf 3408231) (lf 954862087519248530) (lf 954862087519248530)) (lf 33538661720085) (lf 132505178579145) (lf 132507192090855)) (node (node (lf 6241624093) (lf 102265856147496) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 12765570287955624935450) (lf 8523833403)) (node (node (lf 93469629776035) (lf 131955757547606) (lf 93469629776035) (lf 93469629776035)) (lf 46734143692867) (lf 69825364418591) (lf 3227913))) (node (node (node (lf 630813) (lf 3342661) (lf 630813) (lf 630813)) (lf 11879686315) (lf 6241755205) (lf 132506789159081)) (node (node (lf 18143619751945) (lf 3457393) (lf 18143619751945) (lf 18143619751945)) (lf 12752191654) (lf 1794195) (lf 9372026984762366017742)) (node (node (lf 4228128799) (lf 117659824472116) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 68725718605909) (lf 69827243532351)) (node (node (lf 56628003266595) (lf 136354475212896) (lf 56628003266595) (lf 56628003266595)) (lf 56630151028807) (lf 9371954918371161194702) (lf 3178773))) (node (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 6375989323) (lf 15973834922)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622761) (lf 14967054551) (lf 1153054011731804368)) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (lf 12819325087) (lf 139103053766869) (lf 140203706269886)) (node (node (lf 57727649128485) (lf 138554169589866) (lf 57727649128485) (lf 57727649128485)) (lf 1035941177416278210) (lf 9445746397716005191888) (lf 3277083))) (node (node (node (lf 46732801122323) (lf 3391835) (lf 46732801122323) (lf 46732801122323)) (lf 7583703085) (lf 8781650092566125297862) (lf 62129856929871)) (node (node (lf 102815008776339) (lf 92369177608216) (lf 102815008776339) (lf 102815008776339)) (lf 94905178124558541550665754) (lf 123709622493337) (lf 141303956185305)) (node (node (lf 88521290514584) (lf 139651399532616) (lf 88521290514584) (lf 88521290514584)) (lf 1441185969377509408) (lf 1826911) (lf 3187075)) (node (lf 6789194545579406164104) (lf 119310502109321) (lf 13208364209916567371846) (lf 3424553)))) (node (node (node (node (lf 1597603) (lf 3162431) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 129207314800843) (lf 66528037642313)) (node (node (lf 1252017190694215698) (lf 3539303) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11363464594523139899412) (lf 1080978823360118984) (lf 140203907735783)) (node (node (lf 12684861595) (lf 119858042454056) (lf 12684861595) (lf 12684861595)) (lf 68723570860061) (lf 122610379350171) (lf 2072701)) (node (node (lf 1315075283132653602) (lf 123159932829786) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 1459212463857246274) (lf 140202833862875) (lf 3244301))) (node (node (node (lf 1679517) (lf 3342663) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 13758980293) (lf 1080992019110232232)) (node (node (lf 10330428900450345582600) (lf 3424627) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12752044182) (lf 186923151433796) (lf 9372026984762097385646)) (node (node (lf 6375596059) (lf 126455917625396) (lf 6375596059) (lf 6375596059)) (lf 1135011022429847708) (lf 53332555767885) (lf 1720444884831944766)) (node (node (lf 11342766243) (lf 1917034) (lf 11342766243) (lf 11342766243)) (lf 12027664488512367419458) (lf 9371950412022486253726) (lf 3162391))) (node (node (node (lf 3422740499) (lf 3391829) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 7449862223) (lf 8389533803)) (node (node (lf 32437673615379) (lf 3416479) (lf 32437673615379) (lf 32437673615379)) (lf 16711622825) (lf 14430036119) (lf 9445818464106941382832)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 17114325167) (lf 139103322218709) (lf 141304358969585)) (node (node (lf 89464347826477860678565896) (lf 139654083887216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 57729796874309) (lf 9445746397715736690848) (lf 3211553))) (node (node (node (lf 46732801187861) (lf 3211615) (lf 46732801187861) (lf 46732801187861)) (lf 97318457409704) (lf 53331750395977) (lf 62129856897071)) (node (node (lf 837756402579759250) (lf 116558433779736) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559963) (lf 136904298930377) (lf 140754200363224)) (node (node (lf 1335331) (lf 1736788) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 53332690034719) (lf 3252619)) (node (lf 8560118009301034107016) (lf 7969930299079227113608) (lf 13208364209366475784230) (lf 3195179)))) (node (node (node (node (lf 145138219417609) (lf 3408193) (lf 145138219417609) (lf 145138219417609)) (lf 1417261) (lf 1053962173398212802) (lf 136905372803303)) (node (node (lf 118208171548823) (lf 3309933) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524836) (lf 1761493) (lf 140203907735727)) (node (node (lf 14832378013) (lf 128654135607336) (lf 14832378013) (lf 14832378013)) (lf 8389107757) (lf 14698504347) (lf 1711436586065559612)) (node (node (lf 99517413499043) (lf 131956025983066) (lf 99517413499043) (lf 99517413499043)) (lf 112163609419970) (lf 123710025162911) (lf 3162383))) (node (node (node (lf 647199) (lf 3457353) (lf 647199) (lf 647199)) (lf 3288719399) (lf 14832738501) (lf 7449960523)) (node (node (lf 101715631349911) (lf 3252619) (lf 101715631349911) (lf 101715631349911)) (lf 8120639541) (lf 990910679573102740) (lf 7584210993)) (node (node (lf 86441664369572614550798358) (lf 138550545711156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228341791) (lf 68725987057693) (lf 141304358887647)) (node (node (lf 15503532199) (lf 2080894) (lf 15503532199) (lf 15503532199)) (lf 127007083520195) (lf 53332555735073) (lf 3326231))) (node (node (node (lf 10403094675) (lf 3539285) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 14966989007) (lf 8389484589)) (node (node (lf 10404224882845128286226) (lf 3539325) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 123709622509769) (lf 811059)) (node (node (lf 2214830105) (lf 119860189937736) (lf 2214830105) (lf 2214830105)) (lf 4228358177) (lf 139103053717709) (lf 141304224751841)) (node (lf 97318121824393) (lf 12101532530700077006856) (lf 6913024035) (lf 3195173))) (node (node (node (lf 99516071190675) (lf 3408225) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 12396644407632502292552) (lf 61030076833839)) (node (node (lf 1946378261) (lf 1245208) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 9150593986187843240136) (lf 1153058409375531192)) (node (node (lf 2886000675) (lf 136353669906516) (lf 2886000675) (lf 2886000675)) (lf 6644392003) (lf 69825498701903) (lf 3350935)) (node (lf 58827831894059) (lf 8560262142083443753096) (lf 130857454854342) (lf 3457327)))) (node (node (node (node (lf 11275534473) (lf 3547567) (lf 11275534473) (lf 11275534473)) (lf 401453) (lf 630859) (lf 136904835915945)) (node (node (lf 14429708439) (lf 3309935) (lf 14429708439) (lf 14429708439)) (lf 12819308711) (lf 1794263) (lf 140203773485263)) (node (node (lf 8117414157133615939732) (lf 139649252048936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 53332555817037) (lf 16980345020)) (node (node (lf 98967590600869) (lf 1835104) (lf 98967590600869) (lf 98967590600869)) (lf 1630279) (lf 140202699612367) (lf 3293455))) (node (node (node (lf 1695903) (lf 3244363) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 5436465223) (lf 61030076801067)) (node (node (lf 6789122479188201341064) (lf 3449251) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825541145) (lf 1540282755446259734) (lf 141303419363561)) (node (node (lf 14966595743) (lf 117660227125306) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 123709890978005) (lf 140754603065566)) (node (node (lf 15503581351) (lf 138553901154406) (lf 15503581351) (lf 15503581351)) (lf 127007486173379) (lf 1585320401323032608) (lf 3490073))) (node (node (node (lf 1269907) (lf 3473751) (lf 1269907) (lf 1269907)) (lf 1450033) (lf 16040714443) (lf 1639378441197944876)) (node (node (lf 102815008792731) (lf 3441023) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399027) (lf 119311441666201) (lf 206716307046456)) (node (node (lf 10625756950164884652056) (lf 128656283091016) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 11806195463340117327904) (lf 9298167940976811344028) (lf 1157564759124345056)) (node (lf 128105521160357) (lf 119310502125705) (lf 1892455) (lf 3227943))) (node (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 123709085573321) (lf 69826438291503)) (node (node (lf 4093911069) (lf 136349643374616) (lf 4093911069) (lf 4093911069)) (lf 4094124085) (lf 1794139) (lf 8389615707)) (node (node (lf 87650737709102135901454371) (lf 123159664394326) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13624729795) (lf 52232909938719) (lf 3514795)) (node (lf 102816082665643) (lf 58829979607107) (lf 130857387475110) (lf 3424565))))) (node (node (node (node (node (lf 141841429446674) (lf 3391803) (lf 141841429446674) (lf 141841429446674)) (lf 102816082649251) (lf 129206375243971) (lf 66527500755017)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 11363464596172608782372) (lf 132506252353741) (lf 140203907735787)) (node (node (lf 85837127663781805736280084) (lf 109962437656616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 12765696389844770185242) (lf 8255266907)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (lf 46734412128323) (lf 105784551419033653416149022) (lf 3326217))) (node (node (node (lf 630829) (lf 3162439) (lf 630829) (lf 630829)) (lf 11611234469) (lf 630853) (lf 136904835670185)) (node (node (lf 10330428900450345598996) (lf 3482023) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12752191638) (lf 981902380739608722) (lf 9372026984762366017710)) (node (node (lf 6375612447) (lf 119858847760436) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 51133398294557) (lf 69826438225983)) (node (node (lf 1324083581899038754) (lf 138553498501216) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 56630687899719) (lf 8265145767599913156766) (lf 3195157))) (node (node (node (lf 1812111379) (lf 3211601) (lf 1812111379) (lf 1812111379)) (lf 91277957943850287122169894) (lf 7449731147) (lf 130857655943338)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622745) (lf 14564384967) (lf 1153054011731804336)) (node (node (lf 14966579351) (lf 128655343566906) (lf 14966579351) (lf 14966579351)) (lf 17114325179) (lf 139103053766861) (lf 141304359002361)) (node (node (lf 89464347826477860678582308) (lf 139653681234026) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1035945575865442498) (lf 8302034753247350751392) (lf 3440925))) (node (node (node (lf 29139004497941) (lf 3195229) (lf 29139004497941) (lf 29139004497941)) (lf 7583703081) (lf 1712209) (lf 62129856929839)) (node (node (lf 120407194820755) (lf 98966247473176) (lf 120407194820755) (lf 120407194820755)) (lf 94905178115550791936065562) (lf 136903762026697) (lf 141303956185273)) (node (node (lf 123156108132508) (lf 117661971955796) (lf 123156108132508) (lf 123156108132508)) (lf 1441184869865881632) (lf 53332690034775) (lf 3195139)) (node (lf 8560081976655523119240) (lf 128106595131529) (lf 13208364209916567371814) (lf 3457321)))) (node (node (node (node (lf 13020446866) (lf 3277119) (lf 13020446866) (lf 13020446866)) (lf 837765199746654370) (lf 129207314768067) (lf 66528037642281)) (node (node (lf 1252047977422446610) (lf 3391851) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 11363464596172608667668) (lf 1080987069898670284) (lf 132507192058063)) (node (node (lf 14832345243) (lf 123156577386536) (lf 14832345243) (lf 14832345243)) (lf 4094074925) (lf 14832853195) (lf 8389615709)) (node (node (lf 1315079681447600162) (lf 1785946) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 112713432342723) (lf 123710025195679) (lf 3260685))) (node (node (node (lf 1679533) (lf 3375433) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 14832738507) (lf 1117020816129196200)) (node (node (lf 84122774184073) (lf 3473779) (lf 84122774184073) (lf 84122774184073)) (lf 1515577) (lf 186923151433748) (lf 9372022478413690945710)) (node (node (lf 4228112407) (lf 128654940913716) (lf 4228112407) (lf 4228112407)) (lf 1135011022027194524) (lf 68725987057749) (lf 14093884496544365527102)) (node (node (lf 127004935774371) (lf 1966192) (lf 127004935774371) (lf 127004935774371)) (lf 12027736546106405347394) (lf 1843297) (lf 3211543))) (node (node (node (lf 3422773267) (lf 3424597) (lf 3422773267) (lf 3422773267)) (lf 11745452199) (lf 100949364644900102929465414) (lf 7584178253)) (node (node (lf 50029859659795) (lf 3441021) (lf 50029859659795) (lf 50029859659795)) (lf 16711622809) (lf 122609976533143) (lf 1153054011328954544)) (node (node (lf 2214846489) (lf 139650460008506) (lf 2214846489) (lf 2214846489)) (lf 17114325151) (lf 123709890928797) (lf 141304358969569)) (node (node (lf 92919941079177) (lf 138555109113976) (lf 92919941079177) (lf 92919941079177)) (lf 12101532530700077023300) (lf 9445746396616225063072) (lf 3277089))) (node (node (node (lf 10182836931263069331474) (lf 3318163) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 131953275027628) (lf 62127843418185) (lf 69826572574799)) (node (node (lf 981871590655615122) (lf 117657945423896) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 123709622395033) (lf 140754200363192)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (lf 6644342851) (lf 53332690001999) (lf 3260675)) (node (lf 1400875) (lf 8560226109437932765320) (lf 131407277777063) (lf 3244331)))) (node (node (node (node (lf 145140366901257) (lf 3440961) (lf 145140366901257) (lf 145140366901257)) (lf 3020251173) (lf 1679437) (lf 132506789404873)) (node (node (lf 14429659287) (lf 3342701) (lf 14429659287) (lf 14429659287)) (lf 103366442524820) (lf 1794261) (lf 140203773485287)) (node (node (lf 12684861589) (lf 131952670539816) (lf 12684861589) (lf 12684861589)) (lf 8389107741) (lf 999920078253801626) (lf 141304224522429)) (node (node (lf 99517413531813) (lf 136354072559706) (lf 99517413531813) (lf 99517413531813)) (lf 116561655931074) (lf 140202833862863) (lf 3211535))) (node (node (node (lf 647215) (lf 3490121) (lf 647215) (lf 647215)) (lf 4228259887) (lf 990906280989769924) (lf 7449960491)) (node (node (lf 101715094462601) (lf 3375481) (lf 101715094462601) (lf 101715094462601)) (lf 31339638497305) (lf 1761367) (lf 62129856716849)) (node (node (lf 10805829787) (lf 139650057355316) (lf 10805829787) (lf 10805829787)) (lf 8523341883) (lf 68725718556749) (lf 141304358887615)) (node (node (lf 11745419427) (lf 128658296356966) (lf 11745419427) (lf 11745419427)) (lf 118211393167559) (lf 1585320401457348688) (lf 3375385))) (node (node (node (lf 1220755) (lf 3359063) (lf 1220755) (lf 1220755)) (lf 16040452263) (lf 16040730831) (lf 8389533773)) (node (node (lf 10404368998033204142098) (lf 3359103) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 136904298930391) (lf 203417839222834)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 4228325409) (lf 139103053717661) (lf 141304224686305)) (node (lf 128105521160359) (lf 128106595147973) (lf 7181459523) (lf 3227941))) (node (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 12396716465226540220488) (lf 69826438324303)) (node (node (lf 4093878299) (lf 126454038577176) (lf 4093878299) (lf 4093878299)) (lf 103366643761306) (lf 8265118743802991411352) (lf 1153058409375531192)) (node (node (lf 3422871587) (lf 138552693194836) (lf 3422871587) (lf 3422871587)) (lf 13356277955) (lf 69825498701855) (lf 3416479)) (node (lf 58827831861283) (lf 1663051) (lf 130857454854310) (lf 3522863)))) (node (node (node (node (lf 13423018121) (lf 3178821) (lf 13423018121) (lf 13423018121)) (lf 4094009381) (lf 5436448837) (lf 128108608430249)) (node (node (lf 963857191877664914) (lf 3342703) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819308695) (lf 1761475) (lf 140203773485231)) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 68725987057755) (lf 140754468700348)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 47833655337027) (lf 140202699612319) (lf 3326223))) (node (node (node (lf 1695919) (lf 3260747) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 6376005711) (lf 109412288176132714901618730)) (node (node (lf 7969714099905612644488) (lf 3473785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639529) (lf 188022797295638) (lf 132507192074449)) (node (node (lf 10671579287) (lf 119859250413626) (lf 10671579287) (lf 10671579287)) (lf 69823216705567) (lf 123709890977997) (lf 140754603065534)) (node (node (lf 1035923583082487970) (lf 139653412798566) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 127008023044291) (lf 123710025212121) (lf 3162395))) (node (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 14966972615) (lf 1957999)) (node (node (lf 120407194837147) (lf 3473791) (lf 120407194837147) (lf 120407194837147)) (lf 33539064487979) (lf 136903762043033) (lf 25233924152)) (node (node (lf 123705863954589) (lf 131954818023496) (lf 123705863954589) (lf 123705863954589)) (lf 1441185969646010416) (lf 9298167940976811278492) (lf 1157564758855909600)) (node (lf 128104447385737) (lf 128106595147913) (lf 61029942616135) (lf 3309863))) (node (node (node (lf 117110136348821) (lf 3539297) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 132505178595529) (lf 110620845065368920025317422)) (node (node (lf 6241394717) (lf 138548666662936) (lf 6241394717) (lf 6241394717)) (lf 4094124077) (lf 52233044189211) (lf 8389615675)) (node (node (lf 11208532131) (lf 1753174) (lf 11208532131) (lf 11208532131)) (lf 1630403) (lf 69825364451407) (lf 3547567)) (node (lf 129204361732267) (lf 12175256455500821782594) (lf 1908841) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p2444153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2325ddc4731773056c2de4bb796e210025dacabd0b712ece0ad85b90ef31de4371487b90fa21ea3ffc6ff0ffd2ec637f8b30975f0d1c39f4bad95de21ca5d5c6690e51235e46b88d911412ea603e80c6974f2be438a4ba58cd218045d1cb0b0e512e862dc8715173f232c43a4b9d859e03125cdc661173317442f24b9786621cfa5cac3550b712e4e26f8afe96e31c045b84b918c1a2e2c3bc86da971f136c3794b8d80d60a2a5c5c4730b6d2e2646e8887917a221a5c3c8e10efa12b2536ca6d095d2e1616086de9707216446688aa91770b040ad86df0b721de63bc88ba97030bec38a4a13942612ba426c26703951e0642b878110e616e23bbc06b095e21343bb887516ff056c2dc4b7d85862de25bdcaef116d2de630986e096ef021c5464b7588e62dce2b385b696e3198c3944b6f894a03b25b6c39d07dd2dae16682a896d30bec38e4b6785a61bba4f0c6d713c21b825b2c1bb0bf92d8e0dd85f896c3056c5714b5f866e29e25aec7490e352d6e3a4871896b30b04370481b91c60d843bfc77f10352d5e33985e496ab15c43944b5385920a525a8c6730bcd2d3e28c871c969b017c14c4b4b8c2a1d4c3774b498e8e1c625a3c5450e312d1632f86c880cf055403380a68ecf231c3b34b4382b227de4fb80388fbb087c10d83668edb00e43cc876d0fba069a5a0c63f083a0ffa441c8830f0222dc36d4b3f80ce0a2259ec2b504e20bf41434b3b836a0ab23c4c78900512a1e18982b5150d2ce603584ae93e70aec36f47658eca27ca59bc3a709752cce59988c0966b234c599c77d095d2cc61898714965f09c4596c06b05112cae01c867f0f3a21bc44e4b2983e607dc28385030196034c1fcc3fd07f227b2593c3370e5d20e64628838964b0de42168398964705fc1508298964306d40f54b1f8d2206e42fb4b1d933a135c4bf4b1b886a0e6258cc9af12b218444884b17802602b24fec54913f91fee1dc85f48fc71f8c3fd4b158c2e17da589c8b916230ad436f4b0f8d9e09343624b0d835a0aa2585c8dd15461b6a41ac8a710692c262c883b709a12c1e0dd82a8960b159c2dc4b0394ca22e2580c2cf0de12bfe16a86f095fb0b543774afb833e0aa257cca5d11912bde26f86f294e319a45384af58d0e28823f1c8cd0fc52bce2b88ac915e3290c25d485b917a216a3f0c5e90fc20722509ca1309752bbe46c885695db099c0e6480f8f36226c4074aeb864e1c6a574c5d10c022b9e1d385e4888310fc220486b918a21aa3cfc8710eeb00e43ba879e95cb0c241724ae388e616ea417c88311b220ba570c5670a0d2b7e15786f095bb0cc45464adb909a233443a4ad98cf61ca256bc2c90de52b56190871c95a703ac17c47e98efe1fa23f2c8bd0fc92b460a4825506a12b3e38a89e393c61ff2566c9e3109d2b2e0da85f6959315c43964ac78b422b16350873c95870eec2fa4ac1836a29a255fc729157b29744394a738e7e29cc3a04abb84aa01023bcc77910ed281e50388d695730b243784ab79566205255ac5750b7611062208728956723343fd4ab189122abe31286ce955b23043dec87d0f7929864ed866914c12aae55086dc955318843764aa787761342552c6730bd92a8e3bc88ba8f7f23143df4aa1917622f440b4a9f8c4e298a54ec72d089a1caa3cbc03901ae1e5c3e0c8c70f812a6e25d844b0e512a663378728952f1e0446b872c952b0c841794a9385f61c6a548c4810d952a3e3ab8718951b0b2415347ff86061c523f3c7ff03921dee3bd87e695171d2c38c4a898d1a1cfa543ca810dbd2a162aa871895071b84540c71514ff22e4465c8cd119529f63bb88cb0e2929ee26986f294f315ac3964a7786421c6a53aca6f050d200e3bf8802946f135c51b4a738b461a540204a6d94da2132538c78111ae1caa537c7fb14db1ddc535c8b90dbd29a616282a88efb1df44294a6790fa2002532c8cd1099298e16986f294c31cac52fc8b714bb236446b4a5b8bca296651888b694af22ec45e88a294ab147c38a4a53874a1792528c835114e22fa527c72b149b235c3c088b70dbd292e45a87dc94930b8c402c781100920de3be8836948f153438c4a45875612ec22685e49487216c45e88dc94830eec2fc482b916a20aa51fc5d10dad28f62bc83ab0975286650c87fa94770b241544a398c2a28de3ac86ec946b1f143f8c89b0fe128ce1388309050d28c646c88828abf046c2af842f0c9128be3a784f10de128b62178718945711845114a29841a192a513c1af0c3a17e2512c6850c95288e12c804094431d3439e4a1f9402081c17c47e1910623643f041fd83fa0bd250ec34b0692010250dc6930e921cf250cc8cd117122264538888942f017c2574a15868e0bca509ca0710ad28461a38744941f167c506c59d0081282e3bb884d095d282603284ae940f1e044254a058f02215c25d4a03801e016c1564a01894a27fe251800e93fb151c01849fb864a0c8c01849f98d3e1f3634e80408f1700a40ae878b118e1f324fbc7970ed300a43b4878a93eb19842f349f38ec6001a4f8c06513df01b44f6c00700521d8c462878893d327a43ca49eb907227a6462884493cf001c01c8767118e1e5a4f2c7970071278e3bc88ce93c322a446c88b693bf127c250800e93bb06bc2fc49db8c021b724ecc1930531275e30086da93ab26c44d58601135d) (ReplayFast.packedGroup 6 0x107c4134cc589e62c02660ccc1128532b66568910998709c44054cad995a1b7a660c96d193e25fc65e898f133a24ac4da851b04e21cb446e88db11c2213c42d87a3100e21ec25684af09760dcc28185b708360f2c0328cc099771d0465d8942995f32bc06a4cbf859e1bba65dccbd197624aa65ec7050e16266a65dc96d04e2327c4ce89b512fe263c28d8cbb14ca201c40584ad095e141c281836f00d60194068841b197e12ec65e8cc18886209e1c5881f104e1d942ea83ae997f1f244708ca4997b12ec25f8443079616dc4398a5d0e5a0cf45de4cbb91b6329265cc443075e001c4164cb78a321c6241ec4010ed620f265ac567127932ce4938567124932c64b589690ace259a657c7c113c932b615c892a995727943d3806e99530afc15a8902994f22dc52e8ca5866e1cb2651c7050e0624fa64fcc9f194226342bd897c994315ac2b8897a993f26a44c58567133532764d2851f132d326e2d08c998b46010264bc45508be0fca64ac47108d627da649c9a90a3e266a648c25304ae0612647c1b90bf9323610686449917116c3214c858c2e17d2610c6ff0df6251a5a8c64d11f5236622f83c6919b1bf437d8992918f17445a848b1916226ba462c4630d5a16a601d85aa8b4b16a401e85a4917b1bfc37c894e916b051c04f48b38c1e26c2458c64d135922be4ce851f131d22b604d82a691531bf437f893e914f0894322487d801221f244dcbb11255224e30786dc91030b3c47a487d80f221be14c829710cf08bc0cc486589ce218e30d86f290bf056c15e8366902309246424029902200a2003c811000d1ed640887b48f0f20443c3403990de00e23b8c86f0ee11e3e44d878e8ee7226c3b9476f91361dba41fc89b107d1dae45a876a8faf22d43eb47b1916a1ec23d4c8b50f511e1645a87849087231c449483b918e219a40ec8c710751fb646387ec8fab231c3ea47a7918e1e9a406c8c510191fae46287ea8f5b23143d647a3917a1e8a405c8cd1841201e46688648fef233440347a191b21e820bec8d902f91fd646c88628f3720743cd4051903a01423e8c81d10151e4e43e87928f9321f442f4247914e091a36bc8b30dad1f1e45886d68f4722b436b47a191521b5a3cec8af0dad176e44085da889f210c22742478fea091a3cdc7f7048d05f63e8817c826b1f2409a41078f8e041a028c7a300a11e4e3d0805080731e7401c478f8f3600e2014c79300511e363c680288ee71e3c01440078ee6001a3b8c771000d1dbe3b780068ed71dac0034b298e122ca2033c2b300cd2c9e3828b2695d319845744aa58ba22a9262dc2d718b5314e16b8c5299131be43954c59844e3162602c42d1809321e0c9819704211d8e2e985d5000e06343b188c50fa53216112826e9907056c15983608ac7046c2b18c81805e0cba51fc3c10bf922ae46688ab147d31fe206864298fb1b1c22b86ce98f7103434c864298f3006c1f94c7795461b7a3fec8bd0ff9223e466888e98eb081417847958f2a00e2639c4050c8531c62c9874097330e9c5cc4c6f8a6a31b618d871498d715dc3964c6982060a22633c4590c851e46014886f0f2131962bd84ba98c7147c4b448a5914a229c43c4c619196216262fc64d12ed203e40780388ecf1d9c0034823916a208a62ec8471043231c4104c5b8c4e1bd627986f498b306040cd4c57803602f262ac18305e1314e00d84f30189314627986f2989f089c1784c4d8906171a625c6730e51312623b89e993d200e25d1c56b1745311e10682f0988b166c3a24c438c4e2e3a620c6270de530fe24286c890af22dc46c8857097d30f601c87950f0530ee1278644904f23144134c39836a0a9261bc1bb05592fc646788770a6a2fc438a4c358b0a1cb25f7c6d30daa2fbc3954c338152029c0ad890f0026255a618c3c308a611843644c2f868a28aa53ac6d314e930b62ab8555006130ae2a88553006130a62b785bb087a12ea613c02d005e0caa612c2cf012e309c06283df184a1bc2613c11102ce04ec1534c2589a20a9c154873915a1308e0a48350983b0a6414a81170101305618189469817188c5b34a73982a1d345398c1d04961a543a6873d0b2630546098c0b0d95308645586d6983f0f2c2db4c1d982a306e1a7804098332aec2fd4c178d2a0d2439f4c158b42286a366c2690d2a1b32609c4db155130461a78740981f092c3634c0d84961b2a605c48b08661c62604c041069e168c3a04c078a2e0e042094795918a1e52602c37908252e0e36b8b83097522664628898980709c41434c01814612ba5ffc7470e792ff63a686ec96ab1be45aa4bfb80d62cd25fcc20d0c912fde34286c8909f22f44274bf5853e1bc23ddc8bd0f752fbe5f788de906722f44194bf38d7a190a5f8c0fd0b712fbe44485e497db1c0439546b78d6e0d925f5c6970e792fa63a4868d0e792e8e3818ba297cf0e9c5f2c4bb0bca2f8e444885c97c3297c3944bd397a61cb25efcb890e512f760d785f697b71ffc53f86dc97b3197c3214bd78cbe1caa5eac39d15e12f4e52f86dc97a30fdc3214bcf914e22925e6c6db17972c0c2564a67874e2e2c5d684ba90a7214c533828897930cdc3954bc791721b825e2c669074e2f0e5788728894f002400684a68f331e6401c4bc1874e130252dca5b0db52efe53f86da8ef318343bc8b8a977b00e43cd889b0f66)) (q (ReplayFast.packedGroup 6 0x22e45328d4885d31b7c45b8a5d0e5a15d42bb872b11722acc6a387f714ca062413882e90fee29940c5818904e214b4696879113ca202c33c867d047e176c1b782e3050a12c2174c80305d212b41b7880a85d31dbc3b587c50f32035c11f82e89a931e543cc89e50f1234b41c3876b100701945364387870e12b2182c4fd05020c146ab85770aea0cdc6a4872b1ab6200c4618d589ab70bf419b827109fa351c14480651ab62024172879705c5356e5518d598dbe26c26abc4fd1a9232926aac4410b6d352646e87fd1a0a351c13888e30efe236c3fb833705fa337c1af82e505c6300c144825f02e23522687cd4103f50c1613884fd12320cdc17e83050dbe1cac39688b90aee15d455987f71a8e0a2417282e300ca1e5a140c2810562343c1404d5389b632ea687cd0f194a15c46a74a3581ae28d40fd4d4f893a25fa687cd4f067e343a6a8c9af0cc626b26a7c4fd11ba236c3fb88e30efe352a6a6c4f31975352e3fe8d4704e20cdc17e835f18060a2417282e304be098c0c48d4980ca035c3f8c7c30f8a1fc40fd8d438ed635062eb87a285030a042b88d2b893a242a691c06b19062adc1444ccd84061912140c27105020cdc17e872d11ba236c471885b0fee1dfc17282e3190608fc4728305055e350437884df12161e8c25d84bf02f6112c1b98d2a860b238c3bf88db0fee23743fe82fd066e13f46018cdf060a3332140c72911ba216c46d87f705020cfc6918d41855e09c417e82b305ca239409486f109be12fc4854d2385020cfc3948d0f91c61dfc66fc2fd02a60d82140c281042a27f438c4305860a09c410b833705c5333646e87fd1a8e236c3fb8271066e0bf417282e318060a240238d4085031ca4470887b05020a0e2988d0e8503348c39484fd05020abc470887b11b61fdc46e87fd04e20cdc17e82b305ca0a34472804701ae1bc43e284f30ee6337c48342819a460abc39488db0fee237442d884f04e20a0c140833705660b9447286f109be242c25784bf1a5a012c6664d238e5223743fe8d471a86348a6a3c271060e351603682889a87236c3fb88dd0ffa09c427e833705fa0a2417282e300ca35060b880d70f8634ce3eb818c99df071467787051a66274a69fc28901ea0b9269ec013039534ee20e863e9a731f043f681fb05ce011c06b4d3780260f5269ac6df1a5f22e44618ab30fee1dfc138833705fa34ba677c1c519de26ca676c8e30efe236c3fb88dd0ffa09c419b82fd19d933be6778d33968e25e2677cb47121233bc2b88d31893a259a3cbc23f0f2d34be14482e506be320c1b0804701e6097c03887a90f3133be13884fd066e0bf41588cef0e5933ae0238cea838b24ac0e2899c994f1a142fa47ad90021df465b84ae86eb267c33489a2838b26d40e287ad197a24441ba8d17194d34b6298852d0ed134a615c8d0584e234121baccbd06ea345c6944d2b93ca012c3b34d29997a32921bac3751361349e21d840086eb345c1ba898e99bf14b4685437599be238c3bf88db100e1fdc46e87fd04e20cdc17e82b105ca300c171835f0196034c0c4818b04be07ec3f987ef0f22147428187a306ea1daa692cb8b11f5337e471877f11b6201c3fb8271066e0bf464182e319be137c476851b1651348e5498c029a432e2c4a84d1f91ca347626f8b00838b26740e2892a97a70cdc15f8bd2838b26d43d68cbd04e2244468e82b9131e15ac19b82fd0e5a237447187fd15461dfc14381c50db9347665e898f136215ac2698ca50de2238c3bf833705fa320c4404d1b9602239268cc4d30dd9345e2b5898e9a2b184c4ac4d138bae202a688c1a30342279a687c1590b712f865f086dc9a1b1474685c46d0b6d07160e2835e9a13099c1af4d07812e0a9a682c3051a07062c14341a9839a072c0b781a89a03099c42f481f91ba2384427885b103e1e8a502ca05116d33fe43d85b699fb1c6c5168cfa957f19a455f8b8a99f7046c2ad4cf994861ca267bc06b0a3612ba67acac9190633ce3bf88e299e3099c158835e99df237446d88e30ffa1fdc3bf8ced85120b94641836101e6011c0908ceb81ae01c43d487c299d31744339880b19cf236c3944ce588c20f0a671c18b0f11338627483ea8f5b327c2d28cbd05b61eb44ce892b136a329c4d88ca511c61dfc19b82fd190623d42758cdf91021bc2653c911194e336a66ec33f067a27da66dc2b90dbd336605185b899af18543774cd589d62c02669c087054d334606989ec999f0fdc3244ccd8f5e0232660c4e71977186c37647ad99760cc466089430f5a332e4ce897f0ace263a3d6c7ad0e16263a664c4390f29331e12c883d8d3a306a3d6c7ad12da26c4488899d125625fc4c782b904e2146c36f88b9116e2304532880b15de207e43d84bb104e16da3d6c96d13662674495897f131e2ffc28d82710f5a2994403880b095e12b4281837500ca106c40f84bb15de21cc2db843b198e20f44d54cc797d21a5c4d789ad1716176465cc38b000e209240fc51b095a106c257806506ea110c41e89ab0d2e18e44d647ad84e2146c42c8875097612fc2db85b9024632e43d0884b095e12b4035806506d60f2c20f838b103e1eb40464cb98a3616dc21e8373104e212c3fa85070a06034c20c8cb9107b17542e8883c99730dcc4d58be90d2e26bc4d68b8b0bb232e2413c373087a12bc25680650796) (q (ReplayFast.packedGroup 6 0x4a648882e90252336c3f889b29587021c25f4a358c362b0a3f8c70504e21d4c3f88a35066e0bf4158826706be205c40a88130ffa1fdc52e828918063414172872d0e562a7407a8189025a15ac3388b298cc634e44f24a358e0a09c44b9899516be15ac28d833705fa236c3fb880705c62ca428181ef199e27023f8c4fd146a237446d88e30fee1dfc6d987f090c713cc4314b9d812e137c5ce4daf89e6186c6b6c2cf0de51fc63fe870504e225cc19b82fd0562337c1af828918060b941718d0504be011c0c487f11ad928d627e870504e236bc6528577066e0bf415882670e560d7c3388663102e20543fe87f71a0a0a2460182e505c6011c07a8189146936be3828337159212744c24cdb8e0a09c4254849719b626642b5833705fa0ac439688dd11b6238c3fe87f70efe300c1448d0505c60b946d2835f0312032c069825f1b5d34ae3fa887299b712a46958cdb11ba236c47187fd0efe36c26d9c33719e30bf46784db18fee1c14138833705fa0ac41b0835f0512300c17282e31a0a056412f8047031236be03887a50fd61d9468981fa99b71c1419b8cdb0e592d7e3828b5f132934ae09482e91b4e0adc3a983370e0a09c4396872b153a15ac2bb899505fa36946958671102e1e3c3fe87c5167e0a2403080d69b5b14c46b44dab88e216da6ccc4731b310ba617489b09b53225432e4d9b8a42366a6d3c8e30efe369619b8da185fa320a174c9111b420ba26d1c705056233b26d0c8dd057231da174c2e91339367e34c8d9d8d360102652c7051949366e065850685d31c141748ca49b33184469b4d978b7610842dc4d95837a17f269ac373097534be0db82a492eb17d44d542e985d215ac4ba8497132d34ae13882fd19060b943fb881492eb25d4174430784e20c1a66dc495193d25d62b88975092a242a4bac2b919b615d42bb84a90e0a34ba174c2e913391e5e138828905ca0b8c032812d0f2d0ba63828975194a15ac486896905d2265a4bac70512ea3292634c65f1a690c1e1838c6892eb15c44ba8d2a9b1f10a43b449758aea15dc3828d8f12e9364e3f681fa9b1f15c46c784fd05d30cdc1744d9185fa0b92174c2b919b622e4559870505d12cfe1388307167d35261388d489a6b07bc322497592ea0ae469a4d8f893a261a185c30b04320b8a6c6c33f067a27926c2c337038904a6094892a9b031cb419e833f0e2a16dc6aa830b084627da6b5c42b09150716181815b06c104a64da8d6b05b6071445e8d81056204a2631c52f18c504a66b581c505b622f40948d81921e243419b8d8a825326746b582db038a22f419b8d8b1b021b7c4cb8d8b1a7e04a42548d8d11e2361439688db119614ca6c6cd8b1b1a232452e8ac91a3a25ea6c6cd8b095214ca094c271061204a46c589690a5e2ec4464880514ba0b8c395872d153a08fc2bb8d6e9b17147c2b58bb115f21cb2094c12912d935864b7866912e504a613883090a5e2ec446787fd1806351c6828289031201942978bb111a621ec4648a5d119e213c19e833f1ac1012e094804b01ad35ae6b589b49b1304bc09280aa9b0f04cc2b789e49ad735ac4ce4d7384e20c245d88429149221a407c810305ca0a243fe880890d314ec3b988689ad735ac0e283371ae6125c4844d8389d61bc2699cd330f1935ce16d88bd056234fc6b945338a6634fe13883091a7d35ce27e8271061235cc46788c90ffa201452e828905ca1cb4023857701ae1f0c3d48d8500e135ce27e853384e20c245d885331492360c39688dd11b623843dd87fd0fee21ec601828905ca0b8c3b487890ee606240238d73108e1fac3d58033006a04a4090807103f619342dd80ab002611da69fcc6f119e23243fe88051a7d36162ba857704e20c246c188cf11921ff44028a5d05120b94171872b00c21e5a6c1c5750aee09c41848bb10a6629243b4879113ca22546c1872b11ba236c3fe87f71ae60b926c1c6790ce2196a524c271149136061388309117222dc4658ab30fee29745d88c6f05ca1cb429985771ae535fe469887b0b71342e2998d0a9afb011425f4d7b8c7607ea6bccc031a0a35de0c489ec9aeb012c25f4d7384e234141448773008e1f1406b4d6b936a071416d88bd066e35ac4ce4d7184e2233c46487fd0f46201417282e302f618f40fd80230316035c032828c9adf09c4184878f0f2a1f146b78bb10a6e14e43c48a499a0a086452487f89adf09c446788c90ffa20146b682e49ad709c4184852f176223244028a5d05ca0b8c395872d047e15d42bb84fd1ad535b61388d470512019406b4d6b8a5e2ec4467884f13ca1f0450480d71ad301b4257479d91121e7254dc5831535359e22584ba9acb19643c44d638b062bc456c4d61870e35562ba8d54870f1e541c389e4838b07144954d5f926219a44964d5d80d202b26adc15b11cd356630b8ac29a971e544f28d2d14da01a403183878f120e1c3b34cef8ae212fa0e2c1c513390a064d186631341071613881c519de0a0448d89d31a9623fc15b83371a91355e0c1820e9a97246c1588705123613f46ab89cf066e34744c48ac911ba236c47187f70efe337c6a54d578e0a1b7c45c8ab3066e0ba61748b3c850333bc0e282810e0a26d2140c2811369352617e8d2292331e541318788860b214c257428185020c146a48ca91231352615883048edf0f04020436f8dbe) (ReplayFast.packedGroup 6 0x35de0c58d769a8b0c446a24e658dbe398e55083609cc3160c1d184ba9cbf198c5f64e5d8c3a1bca72dc31300d614bc182485380d6214c59c4e598cee1e5272bc04701a9395636f8e5396f61302728c56b0e061cb4727c5071c9b0cc406482f2847708ec3ca4e4b803202a26f7c06b1bdd39263d088b699bf0cd466f4e478e961cf2210c41f084212b2722ce4306c203fc07d84ae9c87041408084ae96d32da41af4e41918221ec45f8bcf0d760d642de4e3f8cbe1cc25e1c583178538f62c687409c770c4c03282889c73082c3224bc98e0a2f226acc6851ab138de37c8b309c6b165c50d4e3389be38c616b86f09c5f099c0e34e2d8b961b942e34e2b874e2e6a714c0c7018604e40b34e278c360f0a712c8d310f62dfa711c6951c430d3439f4e1f8aca1d0270ec7a11191386e37487189c3304f40b34e1785aa385603e829697c72f8c2f44e13874e182c00985e9105f20bc1e94e118c420fd2707c37f08a60f1a706c3a90756279a705c327065200c2701c2f905e208bc7014e0980d6214c2584e0789120fca702c377078d380e086832e9c030bcc11482f883f308ec0ba81f89bff099c30786ba9bfb0c5c0aa83669bf71b541434df9827a05926fbc2c914760a940298345013d37d61a382f09be70b241524df18ed237aa6f7c3090a4a0c126f6c5a10d421d126f5c449026627926e8c1b5059a07a26e7c06104ea0a224fac5d113e937362bf8ad89b271a142fb4d738afe1ca26b7c57b12fd350e3ab8a469a831d5c6ec417b82f62442687c21705c5337603589f314332864144421782e2085c0fd4bc38cde0e8c5e14b2982e606323e8c60d0db508fe25f8b7b0dbd05ee0bd812919ba08fc19b82b10fa1292607c88688fa329243e88b291026373a594cbb10a4a2ca23e8c5af0fa229266e888d48fa31c143e88d72847f337419b8d0f05620c2438282711492233c46487fd100a297451982891a0a0b8c172872b153a0624032823e94930c243828bb10a6e14e45248791112a196c382827115be1ff46a082891a3f01946bc4adf8e0a202446e8ade9a1f0ac4184870504e216bc68f88cf11921ff44028a5d14660a2468282e305ca1cac54e8189008e08fe096823f0f3200e43b587f31a1d347e4b987051ae615ec24a898499bb3734184870504e20cdc39688dd11b6232c3fb8bb106160b9415880f908521e4444a878d0ffa0c241388a330512196c0c480471a851f462c0857f06121c141388bb10cb213fc294852b05ca1da43e889e511c6377a594c3090e0a09c44028a5d05ca377c54e812d1add2b7e17186370e55224e294852b19b91e7e46487f50a0514ce06980cb00e105ee09488930a66246c48b87550f3e05ec26b890b0af63764486417b8eaa1c141388dd9066e0bf456f890d0afe16042bd890b092a242459487f91566201452e87a1102a0b8c6ef872b02f60d7c4f2866304ca364a594c90b05fa09c459482889a3709841af479f8e0a09c419b82fd0e5a23743fe879f09e2138c4728909165b0acc596479f8eaa2b7c3cf4b2980d6347a3cfc2fd066e1c14138872d11c61dfc46e87fd0eaa0a241b0805f029a1e7c484806b1a351e7e3aa854d096a173c2e4845508621bb41f0848c8a67224c3828271025237ac3cf89cb066e0bf415885328f3f1e7c1588b29156620546e74b2996521d541388dcb12da0bf469f897f1a3a23d26e5c49512fd2ca638282710b0a160c2bd833705fa0ac46e58817102a204c3fe87f714ba300c1448d0505ca377c395818901ea2ca23cfc2b105fa0cdc3aa870504e237644ca857f0b0215ec4c2879f0ff22acc4028a5d102a0b8c395835f047e098c3d089e50c7a05ec6c9479f8eaa0bf4138849512e634fc68e88fa8b0f1e7c2c34deb9b9a26ba6f4c37d08b20f0a6e6c2b11b99379e42d8b369bcb1ca45b88669136d224e44989109bc7211423a4de18b2a164402045338a66372a6efc705067a3776338872a9bb70e241e748938562224a6ecc5410e31375e23a8dd5805221226e9c50b0a06034c065852313d937463bf8dcf866e372a6e6c705066e372c679872c912726bc19b8dcd112626c2299c817102a204c3fe87f714ba341460182e50a660b8a6e6c8c30efe372e17e8d089b9318543794d85857a36121c6c38d10461e32600c85b109e300425f4dc791ba2384427885b10f612bc66c84be9b8b08e412181ca9b8729346444dc1857a056c1b24dbf8baa06842f34dbd86f210b41ca4129825224aa6ddc51916d136e62eb865a9aff35fc5d84db78f0a1e326dac333066a279a094c12913690e7e1cf84ba9b47056408185b89af708dc0e54129825226726b8c17b1af533b63fe82888a672a743958189025a08fc4f286631b2504a6488812906121c141388533066e362c676852f176223244028a5d05ca1cb454e872b025a35c2676c7051b160ac46768d31959234c26b8c27111922014171823f00721e3c3f987c51ae1278e4f18bb09a9318843794d3f856e2cb2698cd3112d133ae4f182888a6704a4184870504e212a46a4856b0aee0cdc6d182b11a7e14cc46788c90ffa20141448ceb05c9368e2b584a90e0a0adc6d185329b63125424b8c9e9b470adc46a877f038935262548705066e362c6d1872c9a732ec45cf85b699b7147c5d84ccf971625625afc66913551fc61598d4885d3030c062811102cd)))) (q (q (ReplayFast.packedGroup 6 0x1c647fc8ca3129e382c217883c997b1c647fc851904f632f4385871b064e382c6168c2b085e25a44c69001132e20f465e873f0e1632f4764899105b61a1c34f869d1ff601044eb88b9116e23045328aef10f612bc3a0811f0c0215942d18bb31b4625ec25f8d7d011a01bc3d387aea0031c647fc8cbd0e36382c217883d0e821cfc231869f0082051c546483d8c92190c129883c9fff1a1c3214ffd84a2083a7fdc9490e1626527fcc5471c161c6a7fbc88b0f9215c459b4ff58ae22f127f9c45906fa10427f8c00d081608427f7c61d0bed290630f8a409fdb026c1564feb8016027a7f4c6a30e893f0609f8fc09fcf04043b44fe581c60bda7f1c2050c893f8612586c89fbf0c0c7404fdd869e3f6e1a680409fb319344974fd7803613e272bc5090a0604b472b4fd58d261cf27e9c1e100393f462288d6a9f9f12342e24fcd8252247a7e5c22504d93f260de85f68e67202c46d87329f8f2be46524fc594ba1fd439687290a0609142238b2a9f87103420783c29f8301640764eed92623bb44964fbf98c625ac292898c9f7b1144215848e9f7705346294fb98f3a2e6a7dbc1b105493a9e03582b31d4d3ed608b832e9f670b3417c8183037d3ec612886449f570d347d54faf8b423eb634e873c9f571a7c39f4fa984b21aa27d3c3f107e610c41cc4fa588b23e8e32188b09f4305145154f3984ae01026e9ce5b11dd33763858dd28d4f0aec66e417b8e4205ea352c4951e711576352803f0d4d15662ac802d0ab905ee13d817a86171bfc1854d8b8dfe362a674c70119d12ba63038ae89bdf09c46f74bb385822eca72dc2b31cb5340e1588d029b371c2c6cd4f9f8e0e344a7cec46319152d5e2e88b569f37180c7154dcd8e0637326b8c6970bf9086610c8d709aaf093c6ab4f5d88b23d7276ec1811db93e661f8845307e91fee3fd80409f2f1a5c3224ec580b23b127cac52f17961b8a7c9c9d319de26227c8c3310e5507263dd87e501562bec0e44f8f85920a5a5a1c15316853e362b5851f0b6d3e2e030828a9f13004c15e81cc9f0f0e042084f858ae22dc27c1c34705492e3604b82c705511f9e00987e717193e0660e8f3100123c427bfc57515313df603e8f7b85a20a627bcc2d70de53dde0c08198987b30f400a4f75835a0a925bdcb7b1d353dce31383f4913f00240bf8c1c8d07227c3414f7180be3dbe17d8296962b1a3458a4f6d974e1caa7b5c6e9054d3da62758dc89ecf087411183669ecb10a421185bc9ec70b1c14a4f6182fe06627afc8dd10b612fa0f6c1ed03d605fc0cd4f5d86fa0f127adc0ff06c13d662bd8b369eaf14ac29487689eab1cb47a9c12f097d3d4618b8f4f8a721c527a6c3150dbe230c10e877f06cd3d2e29b838909593ba61308ee89e931d946b240bf810e02fa7a3cbd10a053d16035828e9e87022c2c284be9acf11346b34a9b95de297454d4f418c222bb600982bd15d93cfe1b584c09e7b2b3473e4f3b830e072279cc4a101020a6a79bc31506bd3cd63318bc89e67099c1b346b98d7216ea798c29900a63072797c1510b713cb610e835e9e571ad45b441d7855a075c1534ae991062ba2794c14f06c13c9e07d8dd59baa11da792c88911be2d52791c15b17693c8643d8b8a9e3f2bbc7304f1d878617d2702c3f31c0a0fd278dc7df034d3c663118f17859a1bba78ac32105e13c4e3bf835e9e230aa474682a69e1f002c0404f0d852a3c2e18e831f0061227e3ba889e9bbb08dc6ee4f098c3a298a783c7150cae0c343c44caf8e3230ac285c3230e3504ae2858503025603e46574f05891213842e24f03836617da780cd0b0b6e16e423480fd13ed3bfe3958a9d1d2608e44f24efd8bee17d41da81bb001d1c3e55988cb056a2cc418986d30df629d43878d4504423bee2138ef98052225c32d4ef780da0a0c56d84ae907f100441f87c49deb016c45a4ef388e214b476a4ef1854a0aa40a2809e9c1f0fd470783f08107015c0414eef924224c44928603074e2f94776c661125d3bae14c805718393ba613289f69dcf0dac25d4ee58e0615ec3944ee3885a1042770c22d04dd3b7e08680ec9dbb089c1074edb821e03ba76cc29705360b4c0cc4ed78b0a0cec3984ed58ae216da769c4890c2e0fba768c4c1089212fa767c6211d792c0e58184b09d9b027415349e393c628ca765c69b1c713b2634b873e9d8f1d2439f4ec5827e027a761c13f01dd3b062bd8b709d7f18645654ebd89da1bb275dc3a71d73159c25d4eb7810e0ab2407c80f06813ad6045857d097d3ace04e82ac9d63160c56c4c3b837e095c61d4eaf8ce62fb2756c46704ba1b2257dc08715f53aae2bd84be9d5312043624ea782b6029a387c70f17993a963c180149d4714bc59c4ea1867627da74fc7030af61cb274ec7490e813a6e2b384be9d3314bc2564dd18c3a374274bc5d50ed53a5634e859d0e893a4e09281270e593a46125826e9d1f1d1435e87409d1b09540df4e8b91962052744c27510153a1e37d8714846b090411a835e9d0b0e144f646b98d720d9a741c32105353a062928e7f8dfa1c5273ec525095d39ee1338e7988e61aea681c30f1a05086e187828704360d7a028c06500a139de2978bb09ceb1a1c3b04e7384160be26dbcdb7002939c622485e49cdf20544658b309cdb082c1a482f89cd714642e44e698eaa3762733c31306bd) (ReplayFast.packedGroup 6 0x340048399164a00b4076910106a1435e86b896ca203167428b50ff935a25fc4d58959074e2d5a87ec6f90e022712201c497080543ee86890fea1cf4404868c9ad0ce626aa866c7510b89100e868800d080618841cb4c8399521b8a201d0d1007e00342ff8399164a0e5c016802f08622fe41f183e70c2e189487e84030b16118c641819d15aa43e2641c463007e43ec2b2833105f60bac0c2819f05460a7470c90f9018a2b544da8c830db6270c87389ba990722dc4618a5d0efe1cb4380899d125e320c47c4403801a434459290fd0bfe2fe41988403219a197c4da89b321c6440639588dd15461b6c4d850ffa1c61caa87ec59d0d26433287dc71d21f309b43ad86caa1ef25bc5ca8980a1eb0a5414d82c70101434624b90d09ae70b4c6b950f385a60a52878d0d912fd43be4cf8571130143b64e689850ae2268a7fbcff71f3543ae4e689b917be27025a8cb5111f143864dc83a712bd43468688347001a17fc1cc8b25072e00bc2188bf907ae186c31390e10aca22c44d98ad50e3a06741758185033e43a64da89ad1356439e3808bdea1cb26b42e889aaa1c71be437d89c6a1c32fe42ae8464a1bf261c2b889a4a1a3125c86850dd96161cb2868c347164a2fe4868858b2196436e3af8718a1b315c44ce50d78a5e267286ac29505360b4404050d1a1a2100e86a84032079435628b82ed0e393f667ec8930a1a717c40c250d1964a433e5fc90caa19b125c1cc839708620f5c23250cb916226ca864c3250061431e01884090c853f967858fe4a18b051409f82f8a18705442dc8131015519d60d186750bcd430621884350b9d3ee62e88fb8a17f080c3244db78d2e1d12668c15902b636da065c0cb19a142f615f8d08a0fb0eec83e50bb964a0fba85cc74920c142de04882d8a11b0d3c2cc8744a00712940074a5792fa183c4a984730dc6295c6ff4fed8c9a252264cce59099f168480187390e6a32640de82ad1fda133c6475003a00639643518c9a9cb3128484687451cb230dc85a508d869a0d3c84690b5893e003a859c2a30bf942c67ee8740a15f1efc06a4ec78d2a3b1a856c1b1055942ae16590a6a153187c8104e478b2e391a810c6a12041429e1a780930555396604e8e589fdb3acc7f68e59213e003a759c34f1d6533761c28cdca14b0f04851c343068a0102850c15b1351427e1df85fc8b7f16fc38c509d88c605245114d5d82aa357284dc68f0d22010284cc25d0d95425e3eb878ca12b02741a79093986e277a756cead06cd42462078cbc9e273c4c46a508f858a30e2846c1bb00821a8451f508b808a023a844c3011929416e28f8ba09557183c5558f56838b0c0c0e2905b1029421e0f581e9045609ba842c69d0e89420e1628fb6a10330740408aad80560662054c2c300261b8c55680a8a0ff17dc0de87faa0fb187c2fd507b88a60f0a83cc1bd20ef0d341524e598d421a8c02045c3818602f408481670b861cf233cc6791cb1376e2108dda9ca7394c36d5075982e1cfc839c69300812ed60da82a8972b15c437c852f20e61c545da86df116e230452e887b172a2b225dac57106a60d6c5da8ac8a0e714bc37c8571119e23244698aa314ba21ec36f8ac906ae16e2838c5250a1141be28d8a6c9dff067c5c64d8f86261be440b88cf11ba399c1b08b31043a3bfc07f8d8e9cd70c4c40b88cf06c22cc40a68e6a95fb2bf457f84f30c592ade1af8ab7050d41b616782cd003931d61918c74a0d7189c2739069859a1bca6fcc5cf1bf21712833cef1035a003a832c4e70c422ff2831c2fb05fa28544a250618e361c642aa8e0aa0bf061414a82138452084a82ec34d1fd12f7e3398bdf118d416e4658a549eaf099c6e04d7383260a52672c5f719ca17e2449c70b117222dc4658a5d1bbe3d5c449866f1ae5224e19f86590e16224c3ca8f069eaf22dc52e8ddf1172232c32c870b0e5a2a742c0879513ca3d5c783505986be098413386b5034e07ec2f386d505c5415e12c90558d42306a829c147029230da828d0510e821cf412c8693183541462cb8599209f388c020504d8b323042825c209008141260ca83270535405e2e89016a08f1a8c39f50458ba240622e4c6c30b91410e17b814101dd41061a18040a07f159422f87290bfa19cc4c0503d93f61c7281dc74916b61c6c1918c2ca0730d1c7c18745055a0b2c45a50378eae32ba81ac6a10e8a117c2fe5033857e242a818c72b153a2caa796c2231e5940be077803102820c8c10082f0a05b1a243458040a057190c32482530d12010252ac4fd11522952814c9110c1226aa813c2f705e23b6e0a08edaa04b392436f50238c2e1a3c810c3b90bf5407e24c849b0532064c007501d8226385280dc2b513b5406613882b5202f39244ed50158596341a809c2b31b9d40463a88c70a01f167c020500d8ece1da41398d02a0171cfc79c82ac891b17242e68433091940263ac8c12949b293474f5007845e046c19650058c360fbc1f584f30039400e39f873d158e05247ed4fa1855217e47d085f6a0030e9423483d28a9f152c2a780309ff7002451d82c900a621ba6d1cda313a61bf44cd4da38df21c0c4cc483d8e321c6c1938e0b064210bc41e8cbd8c92190c129820e907b20f465e871b06421c647fc8ca3129e382c2178327185a192432182530d3a01043a085a3094d20f665e871b0642)) (q (ReplayFast.packedGroup 6 0x14bc4d951d1805e12948e881990302192486551d3a33625ba1f0c3e11311466e8cd89bca3a300b489191cf85360a5416a80809c7b1d3c71e4fc79f8e1ffa8e6c8bd0e29472e3ff8af91791472645e87150606253c71b891ea38f1c541818b31123d47161818313123d470e0498040982b1c5460a864d0ffe25228e0ccf317913c6e01c85d51e3546fe6838f8081630a9405882aca37b0cdc49c51bb8e5a45bc33991b0a373459c5f051b7894a469a8dac94902f624c28d9c059001d46c619b8944a1bf051c8d849d1a1be27428d8c13f0a2d45765e4894d22ba25028d7c0e7055a051c28b51ad866e46ae4a08571127946a61628294a34f01048d1800ea08b1c248224bdf8e8a2f7c28b421d843a1aea8d2c8ed1a022422799cf33122507ee17382e5047a07ea320c6d115cd037e32082030a2e037c018517f8dfe45fa8d1c1b70559467e4b78967166e25428cbc9a113ea267a8c2cc911401460e0358b0287c325f4297896681db0f848c2916b092e129438c8399072e0e6c592802d07c603b48c1875f01da461424b8b25233e19248b58403232d467e8c2916b094a125c1cd8b25073200b41cb83e301da460c00783e1233e436a8d0ce490db5467e01d803d164a100c2cf85170e8a04fc61b86a8a33b099c48840eda30a125c592916b094a0e6401680ed0a2e448438e83e1080646742c58c27233e18ac1629178a33f127425291991e7245ea8ced18522d61c641f0875f230a125c592916b094a0e6401680ed0a2e159438c9121093a0f84201859d0e6a46644d8862b0bfe1b6c45b8aef12fe12fc04381d6a3330104647800e9433286436e51958e1223e28c2c3e10806461424b84a516360e641cb839b164a00b401783e30c8619248c98cbd030646548cc91838b1e460a8ccc03d23321ab48cbc59f232d466e297899ea333127434b861f222245ec8cbc0e70a2d4656076904b08c6145a8c9c64304a619228c8cca51285463e0d8825a832306440c2518d80761ab28c5c6ff1285462644d894283ff1a7c0ff8644a30f36dc63d8ec90b3e1cd46b88645049e01028c2c3e12195460e28b85c7026e03b28c0c041225b06c415282ad059644b2602c19705292f7e22e8c0487c32f7c1f0916b17e7125c38c8b2517e50f865ef8497094a2c6c1cc8397164a00bc31286430c922fcc65e86870d12060482591810b1e0f828c0d111005a448c87a517f86120b9a8bec053001d45b6825864481cf04fc07382ad0306003a85bc2ad054a42dc007510fa21e0a6a894c079001d43e649c893d166e25125efc403070617fc8b69127092e12742528b1b07320e5c1cd8b25005a0f8c30b862521f21c6438e8757184e44a428b89b517be067c8bdc2ad054a0b1c77a51299f82449c156819f136a2f7e89489c3134a26ec4c3857117bd44a636d88bf116e222452e9103118e244c4a290ef17a5440e4c189a122de2b2287cc02f005a43e42b289b52206163c2c5912922f30a9400781b70081440e2b29127001e444489482a7054a067c88150f98a2e03b401e803b026e1abc2e390f8a2ef027c1535175837a0ab2894c2af22e644a2881d1031646017c58189c317be26ea1f0c3e307c217128b9c337128545c619b894ca2df0cdc4a3516d88060e0c2ff84971d1e2c6c2c68b5b22d345a44d9516b8a8a2c6a8b4c9b112da435c5e65167a2ce19a433189b6a2cf26e433989c0a2cb162c2325163892e0e628b0c6450c921034356515f828a0102285c50b13f945765aa893c95032a0436d515b935225e449b8777120145662a18030a2af09c435351558232046c14d4fed928e3fb44a65153858a0a62886d10d126145464e28963131226f47cd89caa29f096439e514d927625e40bd892295570b04555514b858e0a62506c149141945263ff8942981b096460651478eba2ae2201c497227e100a8a2c03f06a1450e4b68bcd1361450631090caa27f128c58d410f821e0504076513d9e160a6a550caa121792e265c48eaea26744cc4e7513b928a19a44a45139929a274c0bd8934a26f271c4b289cd131626fc1d385d10cc22f9289ac7f111fd44ce32689c89b2309c46c851318252253a897c09b001d446688c8ca4a25b016404f512b81d6003a894d0fd136a1cb446e8aa30dba26c2201c4031401449e89387050e02251a893c94f0e12271a887c055221d4496610894d0e1227121cdc3e108620e6a891c02d005e0cb2890c3d706ee0e5a88fc313125544764b189c5137a262457489caa23333cc6c2511783922372201c4970805439e1038184a0830d2c0204403a1ce100c59291170292410288bc51701d2410287ed0e321f9445645e87051299444e396872b21da19a48774fb184b23ec2873c403222e0f841eb83e3001a0e645929115005a444c0178009008203b412c85170c86446424e8c8f0b56439c3138621033a2ae488dc7552195439e873871d0e321d5c3158193184d439e19885ff21ce22f487ed0fd13a5439e87389b4a233002407685170082092c12c87390d961c648655117801a0e5a889d113222b05240a08516a227010455d8251030944460948942a21f042c0764403892e100a572c27115c944364968925125e3e6c4904c5f92e2317c4b9510b8c9a273a581cb030db5442606180c502220212883c5d10bcd44164b885d112dd440e4b88bdf12dd100e201803f007a) (q (ReplayFast.packedGroup 6 0x2ce27a7c7bf0eca0364028431b86363d3a8b1ceb11a9d38ee55182b91b1d18fe2ea85d30daa04cc3cc8e3b0ed50e1e4b686db117e222445c88cb14ca0ae437c83c922c6267486b8c6f0ae215d42bb88030e2a0c64901867d0f320e1c415863ea40722fc44488b914ca36fc2f381a3070d458e36d88bf11122a8c27e85af05721be46c78727067204cc2f2920508920ea42c343ff87fe26b2863c0290ed221244f284771d2616ea7cac2271eed3a867a88ea09a7716144f287690ce714e472187148c7f00140d083ad0bd10ffe4d586730e02480c87285ff09fa24447ca90c7057e1b7445c88bf116e223c4448a5d16ae19d47578449066237ac8b9881d1e2a07bc31f8d3b06e20ffa7cac9110c5e17fc27e849707920afc4b689b30ce61c0487286dd17c222e445f88b714ca222452e88c716ae19d46df8eaf089237ac09988211016458c6888e0d06d63e542c3516392da26cc0018049095e458c903c5370715480e90189aca40b0ae436e88bf111217942f388b714ba22e45f0872b089204cc7448d10a407480c4d54137826e04260848164a40717fc90141f983f218fa901c70121ca12743398911125625fc15c86db204a2f8445f88b704ea2a6c2c28889118e2d5c1d48d10a40326e446389c0a3ff0afc16088e4a3fb2c2c5e451fb979224ea8fcc03d0b1e301a8fbc5390a6e1e22048c091001d45862e985e498d330ec8fb81b722c120265518309101111e63ba884908f1202640488dd05c631a439541278262049a8bbc3a7117e22248bb8ae70bd60cf419f8f1aa3ef060c61d51f5861209c41714d7b834635ea093c127015511e61e883d3083e11e28f9d1f312c531866308b30a3e725442978956a3e316747ea51ef92c60e9c4c451ed8a161c628f5cbf9041a0614206864504ae1ab28f4c3310cbe45de45b8a5d117e22243958c890da245da8f3c68b1c71456629f9158a3cb10343448642a3c70b1c17d8e14a3c319544f651df92ca26a473c89cc810b125c89f8084a3a30c4c49951bb9c6e24aa8d7c2290e35463e2888e00a30f25ac2398950a2ef26244b18ae713793486690896a83fb0c8c0fe516591964522042c4a30109450616791daa243118c355510f8b16163c020502ba056268276fcedf221d17262e485c6a20309a48c750eba3761ca2869d0d312b9439e497897113423a9c47c50d3936e2cdc4c150cf88aa118c365503f8e0226d281ac74d182d0bbe17786489f831c044d64bf38db622fc44490fe83bb06b415281dd03092f7e8b3872888071c045f043e381d20be21cdc45f08c617f2076c1b9008102160768497094a2c94216849707323f041cd839707ce0f8c0168b25094a12742018bf30e321b9c3aa8bdf010a059c063917697e7125c1cd9141072d2f7e86f82a68abb25744e08ff513410e6e252849701da3f0420185ff07320e5c1cd8b25224200bc81a87190aba2d6c5f986250d7a06740078bdf01d20be40c191ae97bf26c424e86db116e4334232851305f2060c75b903e8abb03b424b8b25094a10b45ef862b01da40d424b9121164a0e6c2528fc10806003c86790db0aba46fc8b291d1008231640ed81d104b5433e2528bdf01da40d4007862b0e3a125c59284032202433c0c281dd1f05433e0d6862aa06b100c0769035092e0e640178fc1072e18940ce83e3005a4484592839b070617fc8019169065e477a81ac497219d2f7e24b8399005e4484592839b072e03b47e086170c3e0674869871d17be436c8df84a5001e43ac2c5903497bf125c1cc802f1f820e5c30f819d22422c9425280ed0806461c5ef800ea1a7125c1cb8617219f2c9425290cf01d940d681a851708ca0bbc86950358bde118c0c282ef0a2d2f7e5ef91e118aa40d487351e1a2020be40c285130bde1d128efd1bf05e6315428990e70b8a1af48b2503f8aca297457784bf1306262c380903ea27b083417c4c4f9e16313c89e4fc1892e3f028ebc1931ef53f0658d8fc107c60e5a8e8c0410356439a7e0c0ed164a129456a83971f821884867502b8a5e25c25efc0e90b3e2f7a7e0c39701da2c942528ad51f82185c8674fc181da17fc7e0902aa18f26c448890d1218d40ae56a838322d13f061c180ed164a2b548df91d1072e18941cd902b1f82127425285ff21fa43944d889ab122226d4007897f135a458c868816d0db60afc45f8be1204a22242c280490cea38345ab51d181da2c9456a84a5219f433c00751bf81d2163c28b516393622c0c4b6510185de081c5ef9101201d439e8738040a1d746648c28040a19b010410381b70309431e15f8be09f8316348664de58d0e431a216cbf9001d03b68eb916b0e3a03b4613916281db125c8eb916b01da1c741948e0b085a0c9c38c87550ea61b9c8e884030bfe0e5c313861b151a37cc0438fc1033e3d8428b91bf0aca2314321912721ca43ac4da91671bca237442d88870bce465c8eeccef1301476e86f809e8b5300fc2d451d7892e475a8ecc1bd0549475e8e880ed072e189c8ec911101da0e5c1f18399005a2c941cd8b1b0806475c15390df1f82145c2c584a522f1476607683970c4e100c1cc802f059237cc7b091230529475e37382cf1bf147468e880ed0e8e2d1c58d8718a3a3125c20180ed07060e641cb8b250c42189c8eb91d1128625b44d986ff238e233c42784aca3af38f48eac96d133a) (ReplayFast.packedGroup 6 0x3a3a224c4970891076e4b191f303b5379639f8ccda3e23f72622c5b9110511266f28449188a28040048193058a3072622c07b23ae2802361cccd1311112600b86870c8a479490a8de500563dec0428449188a1b0c345859f24111b0e00e862f00563ff43614c459bca00ac00b86870c8a3ddc6224ccd87c21ffc49e4c4580f6452a46ccccd002d1b0e00b8e8f0e7e311446c86c32409379600b8de5199b1a1c6668643081e400a90bc00f00ea0b1c4375215802e485418f80e31429485600b8de5040a0c746fa52138e92481a906ce95201d482e8f88040a4133f747474fff88123ffa902c4f907d9220e3ff89408c530b1c14b450b80ea003a224c0170ea21a1c1c3c58d0e79005e4da80170c560e1c4d886290892482449589ab135e19a44d8875f203622dc52e8bc91286142c86d4449935626bc33481c10bfe482c87289ad0e02220c47a920512560aec22486dca40b150416086dd116e29747578ad522e5220e3808669038217fc441892b20360ad4224c8b9117e22dc5f0888914ba2d5c4fa8eaf089204cc902488389de006c2ff888316ae0e742a080851e6e120c1f6520b935e26ac906892b0cd2406c45b8a5d1792250c2a08085241640f2673c70519ce48463828cc2a41f0ad4496520d8a82021438e85411c16482e241863ea4131d7c903cff90e310e1e1c389b4a0cf128c2529066a40b1cac405824102ee1db2901c20d03090e1e24b8387135504460888113052d47a647487ff11fd0e1e00b89b10bfe26bc4d986691a9e1be436d88b9116e297454d86590e52322419c83869ad71b2c6b586469e4f06640c08f269dff1e243b48795108e054c77f4017802e26d28bbc2490d95458e12882f2989709c43d04b6f96de145a11bc0090101009e3808c4a802f26c400b8237004d432617e82b506bd431e49e8271124942464a0827112513f9e59b897e9eb70e9c50286da9e1b12640074deb856a2482013c0271361231e46d8ca4804f009c00bc0170c4a17fc4d589590db622dc5778b371a9d20265858ca482eb2e544bf40279362005c31281c10bfe13f401390e521fa26ac8688959135a1b6c45c88bf116e223c4448a5d118e2d5c7578241089237ac1d081330f3220745258b4102ea069a0f1c1972351009e24b8027128626cc00b862512b226ac7868085222a15940e085ff12da1b6c45c88cb1eb624ac138830917621a9c28c90d711ea078c01881630b9213644bf858310121c9c8bb4f5b804e3c342b280170bfe1b6c45c88cb13663dec7ad8fe5a1ae45227adc08503c6456401890030c4a064c345815f0b9212747ad468ba3ca1a2c0204f7b801a42427adc4fb00f63dea345c68b22d93c362518017094a003c1018f0c802b00541ea4f4f8ffe25120edc7ff1271009e24b89b30df2005c31280850bfe1b6c45c88cb004e24ac0ed90d7166114fe2048bf883b722dc52e89b30946078c0ed8031094a038c29f800e83b708147a7402783b6009a7a7c6450c92197c28a8c8906620be2793cf2708121922793cfe5006114fe24e853e9e1b06b40c8453f841a44f48f4864483b702140ed81e3890e14fa0edcf2703b6078c7864f279e163c9c01880e30946129417b8f4d841a003a793c205032e08c200bc01713613a8610580409a831be44678d8f17a70ce475043ff84f2383200bc497002d01de03b800e802f26ac00b83ff0c5e0f2435885ff17a602147a6896d1a82267436d88b714ba3d6c3688705128640f436d88c110f622fc44488b914ca14645e685b7083e3d3c7934f5b8e5a0cc46bd91729e9f19ec21e85e49e4f14644fe84af0b7216dc10a8f269e9b10242428547086d35ee6bd8c7521913cde705871c97a7005c1ff862f07921ac42ff896d13661be45e9899d21ae1b6c45c88b711822a8c5f888cb14ba21ec38a872915b216dc111867d0846431a5e9c9110d6217fc2d784891e6e1be431982bf17a61b745f08943117222dc461867b0cfa232c5598a5d0efe3d443968331067627943ca88430f9635ec17d8f0b0e2a24ac29b865b03163d9c147806b02b935ee17982f101c635ea79bc0850a7d3bfe23b85bc9c771be42ba857713ca1da429a83170e2935ee10280308a7f102429f84368f07230c3bf88b911960c5c7ad8714802f0ffc31789ab1222005c11bcd41004f127487840178bfe1b6c45b8a5d1366005c37c896d0bfe22e453288cb046e352c013899d21ae15d42bb8715095a12bc4f28223084e3f9a013c6f91a9617542e984fd0f06458c0134d4b8cfa34ee19c872a8f0716146a740278b5e25b41e485870f321e3c1c388230ed61f3c011802707162c0c031815d057e3d3211bc8b911961be44b686330d6217fc11b899d21ae43c42ba85770e2a088c3c1867d0072225432d842717991e0e45f8889117229946df85e703463bfc47a82c31a9508de15f86f909fa17fc1e4896d0b5e08dc395867d153a230c3bf88b91a9e12e41c3463f881210da25cc2631e6d0e1e4658a650df225b469d8537084e450a11bc8bf111222e453286f90e4e04cc6df85e70bca068c2248deb0b0e208470683a91016012425792071605005e4d9896d0bfe24ac1c386f90bfe1b6c45c88cb063617542e986d5117e22243bd8ab314ca230c15c83c909fa38ec39383370266458c31f81a3046e35ec2f581c7093a062c4bf84b91e9e1e0c3c480170a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x347c00b862d0ea637648888c69935631a424e80171a3e189c90387551ff7250c4ac89b522e626744bf870515e518fe31f8f3698d331a400b8d1f1d4218b4900849d22d23fea900c755247545a67509243128626d487285ff1792237442d88870bce067c51d808712fe33bc4ce4ffb802e347c6348ea10bfe25244e691671792237442d88872402067c51d8ffb1be6051424e8087130a027c6778afd0eaa268a634c0171a3e31a4750c753240d347e68f89aa8f3b1e745734d1f892e493c00b8ea11a3e12746c3874f22d13ee64d9834f069a26bc4a18959125625fc37f83a704e23ee43e689aca4a30d346974d87a4a226cc31389af12da250c488892b133a25fc86b914906061bfc13882b1119e23543d1830510b61dfc0328cf119be0ccc6c352518bfe26cc7a4c9af12da250c4ac892b12fe435c8a486ff074e09c4467884f1066216c3d184af1bb613042e98f48a49f493c00b86271a3e17fc24e89b3178722f44d7896d12b226d45e1897ea49f347c750924d928626d4925c17b125549264e5866913a5491e4d786691369463601e918ca48b25cc42988faa487459c33089c69d43125c750523fa47e1d02417c82f0bc93a8624e8ea0a2fb45f44375241845608b414d4ea19366347c75090caa47713b455c4ea19d42005c4b6924112fe250c37f8d1f135e005c2ff89b52476189c4ac8bc3874e08ee5e28bc30b0a19a44a186ff22e60c0c5e491cb17de196432b88dd11b614e444387f70f1217ac11d82e2a48338f43a7923f998e1cf291dc0171a3e31a66348a3b1be6051491ccfb106a13a864d98d1f21963a8400b89b512da435c88ac2c9094a128c8a4800f119e213c257805f053205fc6f98c7f1fb92d360c38b4c9d43347c00b91150c4e3a8288ac959135e267486b90f114ce25fa750c7210eba0b2457e92389a3f347c4d54e09856e38226c0d0ef1f8d347e00b8ea115ea26d44d98497002e18847508d81093a2bd488a862312b225b44a18911247624ac138830922e60ac46c7884f0ffa1e8c7a582891a8e174c68f523d89e22c0291dc7590c462ae416484f1247312942518f811de248de0bf800ea46b435c914d0f11f8d2bce1d38af29b03005c7508af5222a18844ac8943133a435c24e90f123aa216442d88cb10ee23745f88d809d4326ac00b8ea10c4217fc24e895921ca44944da897f20be43fc8b983a7110a2fbc40550d5810e2a3449a505fa1a226d2750c0170e9a3a82815c2711f711b5e1388cf10efe1b5a7a4c04506061bfc38a88c904e201b43d085d51e9106460d6819104261c6a00bc017136127064dc89c1245224c276fc45d0825037e4d0815b11f1005e0ed862b01be40ac00b85ff094a125c86a905f245648cc50081931dbd417e25284a32466475c00782c5032606b482f50d593fa15249198197064e4352919c943135a24ac36d88b721ca2362918c9a312e624c475388faa3af0d343a2506780820d3c3a2420f856a24aa0eec2c111cd037e0ed80df0c55075e2a08a8a81bf005c107869f0d3a40ac06f92070e6e127416281d720cd037e00b902b041e475c25284a30d3e1a7438c871d0e6e309c020800f01be07728ebc4a5094642fe4fe850f217e003a825c5e71355083e00b902b0e8a475c1a6834f0e3a191463f904b0452083a0f1c9fd0e2e078a917c2fd126148b6163809e9dbf3b7c8c2851708ba1aa2915c03d00761aa2574c945129224e449e8ae9128d48a62e888d89b0f174c2ea87671c1a361c25d52278e82486e12c8c1a98ff1a7463f502b802e076c81591698e821cf412c8c1b0d3a432a815c9b303b6432c00b9169092e40ac0ed862b0bfe486c39b92270db5075e020809303ad489e34f85af0e4213f445c88b711962bbc24e89af128625fc4b691490dfe19647a88537005221c4020811f03ae021c912c4bf24473b442c45221813a010290fc64504520cb290dc0172056486a90ec13b028a031290dcfdd0e89486638a91f58606250a8b4c1db0ec140ae0ed90cb081a005c34e86429dff25bc8cd8f4e9a530afc59e8d2919be351c0c4836e98971bfc8fa468b8e921a2a0edc1db136123663848c4a8ceb0d1c83a41db802e19d42cf859d03b6236460b80408ceb005c7bb88d883b7076c87286b1002e17fc3a48751205615942cd84970db622e445f88b71182232c4448aef10f648641e48625135a26cc37d89ab122225b44ce916912fe435c33a8f510b6e3a1c522841f04463bfa90cc5ff242b1b6c904c8b715de48168ea8958a057005c35e8a1111b1379681589c491b3005c46c8de50b3a167c02091e5869a3b1a8eacfe7135546266258920a1f31c2487c4de5802e37947504fff92861c244d648d9802e379446c858d1d4347c490448d98bfe23626f2c0170bfe1d243a888d9892e1b6c45c88cb11b11126465844891b33f944d94449a29226ca1c3cc8d001d076e24b80170d0e076c2248625070e1a2c2ce859f008209a43658fff09151a2e343873c870f005c343838703b73a842248625002e17fc3a487510db622e445b88cb15de076c3458e8f0aca166c3618de521ae23626f2cb371379236659b8f4e8d17005c500834f0d15112600b88d9089227f45ad4449802e1a1c6f285ff002e1124750875123aa320c45c88cb231226ca8ebc50f0c853a8600b91d70b3e16743438ea10c89475e00b8f77868e) (ReplayFast.packedGroup 6 0x1bfc17e827110e21dcc3c487f90ffa1f143f58765100a2bbc46781fb009635d4768886c98f313bc2448c7890e31e243c687650fae0194144828d05620632436c6ff0ffe10a4138886d025a0cd46c8486d8b1221b443887690eea0ccc1854d238cb2348a889c7212225071616d81c4a05f002481751b78eaa291a60ec49d1839026e004809a80a309d402850598d2e3b24563873d0b4641628bfc757227f2bac6158718a26f1cf42cb873f029241667d880409f8b3cb482c4797889a1e5a783c7031f892f4e37c8bd29a471bfc7834a57857e295a612c2b31a4530862798c24982b308460a502fa05e03c23f3c2b70fcd358e1d58d62a25b150489f4ef7807644b2073c14101cd02a630980a88a6314c477b4ce78baa339a627c02f189d44c625191b694f31c0c53c50718dfa41c25b9c51b16e50e1e34f83869fe309c48bf4ae58dfe2b9277ac4b71b951dbe0de876e9dc700fc7f844cb89963bd21bcc3791dc5449e3b4878913ca339c3b24bb184e214bc37f8e1d17613fee213838a9fef0cd40a98e649f533dd40d6834d210d3e6e0a985b3226137662b98d1f82a616e2673c66d034a179a634c66d046a179a335c66b13c9304e0f189b097870ce433e8730910315c4013482f94363f7474e463f808e07ea2e1c3ef073a11642608087017a170c0b381150a2d08ee3a282a70d2a1a4c8e141e3847639a424e81e28abb46f44ab8ffb1241078e609823b0aba20bc44080171786481c63481e309461c741cb8e0b065218fc2048b6f007a1242634cc13105e22046ec8bc3935e26ac4e3c97f0cd243c44ac892b178a250c3688ce69103005c4408bc31bb222067d48017138e220488849c79f5248ea417cfa9136915767d4823b002e31a43aa8d1f0aba2bdc16b82d52221157668f80a1047631a43aa8c131f52005c16786f309e620bc4d591271fee271c4bf91271fee459c5e488dd110e15747cd89589fef268c4a4898512be30f619b8af2938f250449e89471fee24e2417c98b137e271c4d489cd12ca19842e88603074e3e6c2399137105e221c2b785731146477c13382611879347e24e8dd91a3d49560178f3683c70b5438b89fd03c61bcc14a8297032a02cc788523f88b20fca6ecc2c91839347e7d4823b18d21d5491d4c699f5208ec00b8dd91a3d304e7d4823b002e1d4c75087190a32150489f8c131e3232fc634513f8a8e27f438d822d18fb1b3c63e848a9f5308ec3a3923f04761d1c3a08bff069e28ac00b86ef20da32fc3769255093a075c7d484f708ae0fbc89f8b48a4ab08ec3a38ccca4a70bf446c87f916594916922860b0c06245a922c95f0c0a241a914ce5b11f5474e5fd8bb0a3271d648c5511588ea1aea084c5cb0212145a7dcc2d70ded33b619b8cec8fe30bf4138815b00d60acc3f88b2d060a0cd419987f910022acc577887b102a30a41b389e504ca34b2735c3851a2136068c98edd0c91314616b86ee978713cc16a86f2910313cc7bc423b936608ec62884d71b02005c88a823b18a2135c00b86ec84773604628896d135626bc4a1897f0dfe220427689590c060e9c5e1874f047626d2440cd8118a2005c88a89430606360437f8c51002e1bdc157918b059a474c440892b122238f41388d3f06621ff47354bc39b022f0c00b918b18a238f47dc873ca3170b243774ced860609c467651158e9e474c3794f49873a119c1f54d819286360416483030dfe0b344b68881125624441388d3f0ff21e848728af5136a45cc6764d8198a2005c3ac86ee94930c2c52482e498a326cc62882c918a248a46c080170de626ac4d7896d21ae452446788871e92137c279897f12b23e6c88a89ac9e93435c8a488d310f626744d788f502b616f42398959171e3072628cc51133a25b4157852f128624ac181827110a62202628c49d133a26ac8c59229002e25b492286d51256396c47a89af18a23d243018958a48b25b4922894304e224aa922c52f245f38748e352299b021d34666cccd0e81474e16482cd249933b6159806b19da363a0c8d1d303213bc6652921111b5360624e89b321ae360260ec4a509463bc491b8c1c9b0336044a1517180aa042c040516b89be3de289aca17052d44c670684ba9f9b274c8b891349b0326d491489b29a3f1bbc16482cd222131a609491311f9a24f449d894111d215c43bb4191928a26f46c089be821f182c4884017892e347c63481d718d2043c00b8d1f0e8e1c6400b8d1f0e8e1d041a78bff04b227f48b58191140145ae12c87cc821f31a468f801717fe1d1c92a862d0e820d3c6628a2b003a48fc7d484571692128c8b5810f0dd60fb28cac917129224c491782b104e24912087cc691a3e005c3a3874124aa2ffc929862d198a48fc5a484a5021e439424e865f0bfe250c8ca925720c624b292bcd1f002e31a45ff865f0e8e494c92a862d198a48fc3a0833112da2d2425290e5093a17fc8ca8913125a267c47b82b104e2348a8cac96d1de2067c28c85e7110a29944958271095e202c0359194a4ab347c00b8c690e8e1d0450d8fdca4a7347c00b8c691ff31d1c7fc8b48a49f0b247c052438efe469204dc09b1e2131a600b8d1f1cd21274634523b928624ac4da896d133a23d419b87f09ff71fc44754c69802e31a43138ffb135531a691d8c690d62493291dc0172476188c4d7523b802e48ec31089aea477)) (q (ReplayFast.packedGroup 6 0x25fc29889ab10b6481467784bb0c4e021c1d582cd0de60a9c279833111ea1cc4159815b0eee3d0c471852d1dd21dfc1b2415782ae16e21acc8dd114621dc1ac85ba9ef3054c2dd43598e620d6435d4f4f95f21b640c8874723d92be64958b771e9e26cc4ce89b512da14bc4d5897f248e38dc57c8b549e9f2ddc36c819121963bb67768a1d1e9a01041c3c38701d639b27a6c0e9227a28027a4c4f30c4e3de21c3c69f04160e1c207864a9ddb103434e8a2914012dde36c819116ee39a63a991ec9a7334e443b4d49854e3ecc1564b77925626cc4bf896d16ee26d437c899d21e2435c3bb8b3111ea233c469884f10b621ec74c9205097616dc1c1862109e63d22697c7290cbe3232655c2cf18a313cc6a44b778db20644462d0350e9a47c480788c493df103c7a648c58e9a40d445ad0410e81070e4a1892b038625fa436c6ff0e0a274a0e1c1e30b16163c2b281c3194a237442d82c9008234bc12a8ac31475070e0f1858d136906464d881e30aca070c436899f12de26044a2892d032226e45bb892d0aca16742cf804104663fe44cf919b137a3d3c46788d3109e216c43d84af097e0a0c6ec85b70b720114235815b195506460f18ea113de0642436c94310da078c0e188b5125616a4611856512fe26d4462899c916b078c2b2859d0b3e22d40f1859f0b3a39a2210c5d50ba61b44181852f0e2a233c469884f10b621ec74c84af166e12fc2db8045084232e245ac5d1124a248c494892f008208cc45a89350e8e3eaa45ac5d50da20c0c2978715119e234c427885b10f612bc25f84bb1bb20114706486d83c615940e1886d133e26044a2892d116a2dde2d489bf1846231665288dd10b62ddc67748b592de267c4a281e30aca26044968dd31ff226f2436c943038625b44bf81e318a216a4611886d118a3bb47dc8129059237cc54681bf0012060c59188b501662ae4379875d0c8a45a27dccc5103c616a46118eef859a3dd45004eed9262268c4e68a8d0e0a0cdc564808711ba34e642d8cee98a321b40f18d3918a21d1c7dc4c518e8e481c2b2859d0b3e1d1c494893100823eac776892f1dde3144662890311ce18141338be507560ea438d82fb10be205c42d8887097e27d404580891a213ee690389249a73078c2cf859d1a7239a449a4d3992fe078c2cf859d0aca34e4734c2c900820d34697cd2f1401387642c8b8194ca232c5c091349ba714bc37f87ff119e234c427885b0f4621ec74c84af1dce09e413b82830b721d940ad8d878f4a01ba69cc6ff12520104181852f04661c5491788cf11a609e413b885b10f612ec6ec8e0c98a329c41668c138e723edc020486d90da361c7508c5090db27bc0f141c3936204b6609812d10da250c73486d50da216342c5858f0b5e159427e81c31a7201044df89bd046646c47e3872d0a6e14e446d87f70616312c3c887f3043134e627e85650b5e16340e189b5194a237446d87fd11961fdc2ea85d30daa1b4413d89b322e6226c184831b061614dc4384b0f8c463ee2436c86d128529263aa871890db304c096858d0aca21b24e3c7590c42122458746d7965a23d20e1c27112f225dc17e87051f8e0cdc652842911b61fdc524412d9826070c4d58943025a09ec6e981291a721b5c4da89c7135d374e096827b1b0e1d4c78c91109b0f26cc91a89b49a7309ec91d412d8b3e167409680410e8e3eac872412d9fb625b42cf859d0aca250c13d84fd025a361c4d9899d0da209ec29791c71a72233c427885b104e12ea096c6d500823874119812d1ba625f2096d12d134623cc096853923a544b636a92290a5e35fc69c815302b2196464a4fdb8b3e16740208ef11f6243920e1c1c313553c5e1a68ef09b0f0b3c4be898507c21b0c469887b1716254c2798d870de53bc63a686950e7d070e0e1894298a714645a441c3982615940e1886d9de226d236bc4f30036189c64b85ab028e04f462941c39826070c43685650b3a167c36b897f04e20b3c4d98747198a32fc2ff862d1e2e0e9c5f2865f1f9b3f6c39f4f1780820d347d581b112ba0aac3848087101635ae42c84be8daf304c436859f0b3a070c4b685651c3a1d1c38d82fb0e8e09c46b58f170dae0acc450ccb710a51b5e13888f3008223947e685310466181413387090cc2236436b88a10ff20cd435d904f9a0632527e6c0411f5623e278bc27b196e465270ec9a71312272c3f888fe9ad70b345388c5b89ee1bc2538c6271e2d070e4a18c1312da21b42b2827b038604a43118a711ad61d4c62d912d0e3135ae77889d294e309ec5388c5182522e5e3a98f1894e33f344d341c3982621b43a6859f0b3a25b41388565172e29c46b58c5112fe15944b6827105fa26749028959122214c442c885d10c20e9c30582b114ca2acc41a88890efe0a1c6818ddb0bd2337c3c48235038640043ca4d6b931201044b18695074e1cfc5c1824b04a235ac8924b978e9a167c2ce8565172e1d344ce88f5196e1dda612c74d1e312e5e13889a711fe010417e8c250d2a2e5a628c7530c463142538c62109e62ff2436c86d128527be2ce859f0e9a413a436c6ff04e238747f247ef8a3245642578a09042a27ba096c5d50ba6174432c86ff05fa09c4096853710e221b43fc833714e104b637f82fd04e22cc446788c9109e216c4028a090ed61f0c3f781fb0096035c09684be90db) (q (ReplayFast.packedGroup 6 0x411a8c7c1130a2216748dd51858d46003c1da85f48a23044c08490531402144402051418222059a829c3491fd114463508bff0a213d3e8ce835e9cd325ac8d28972891f10cc2474e2784da1b226cec1bd0bf535ee01d839a974f2c7c02041b98df22e9c3944113822604240dc8615065e280458f905300810cbe22f84630be906e60898109065e1294500800d093a144c6bd803b029244f435581b91c4e463a6bdc041040e0be41cb82590c360f0c647447da23e1c521cdcf4f05f1093e12782530bed0cbe0898109073606ec500411382260424197847d0c2a1d643478ea888fb0424089832f18f611f2197c11302120cbc30a87591402003424e86ed09da0f0c5b1432f865e11f408943e39aa226d2197c1091402428c7a683e282270424089861514020cbc0dd8a2e8ac7158c6038c81805a3202089c32f1402044c0848511a196103434c8a288227044c5008109065e30c451582ed0a221c72515ca2b0a2d30c622e845916c928ae2a389fd13f627fe10082f6872f38b455d8a2b0bed0cbe851811285df09643554113893a044c25281090c2a0bbc01e803f0d1e28bc3fd85f5077a003c0d7861523ce30c2177ce69021218545008b1f0372010434280e91c020bcc17c818305de00b408d8c0685df37cc1974113893a0bbc01f803d0212044c30d83b90ff6115c1cb8a01001a289c58d9004872f0bbc0848113077212942518d7a82270bbc084811318f627fc865411389460e5c08482ef0226432a1cbc2ef072e367483d84591ebd367617784a5021235ee00781bb16ca30dc152845d2281044e252869902250bbe17790cb02123d34248cecb008110b62fc85f504ae1aaa1f1cd9d19190bbe4ff82ee85030a044d442ef9af6042425282ef0922186c251800f03721aac216918505e20c8c78a819c837317dc0dc818307c60102248c10905de129424884a307860e5c007918f0d56287c28a8f5ea31f17f48cc818307c535ee898810887bb1bcc1ee81ea85df35ec204871d05de145a898c2cd1871443e4bf89b521e212ea716c5f91e7217d2548c45d08b217d2517c5f708c217e24ffd18f13f9078e16a8a2e821314fc084858d03c60d1c71e49ef8b960102360cec5054d172e1668fb6821312740844543a2e20bda23ed1bd219508c623e85c6825b13b462041098a7e1b64084812c821f256408789aa83873b1417c410982120d0c0e1853f094a042401d803f0eb248f404f9130822732344ff41098a7e070c81b85cb221e47ac54886c10d7e197c08983310eb248f44f789b30082117408485190a8645642528165013e173437582a91e2205fc0c1823105f647e2548c53f0386172c88791eb0a7e40dc3ac923d13de010424086cb04da08b4015822502ca0bdc2888e2c822714fc0e1910f23d61d6454886bf23be044c8c791589523070c2e58a908227044c27885c4952314fc81b875913de479c5488040a3d7070c29f87592316070c29f90370b9647ac4d9875913de47b4198804109021b1432f845d0212146488f91f99eda26d28f6c9ef0eb2129404f82ad1a9206fc02080e318aa1204197822d0d9d47ae0e1853f0eb248f27b6c6f91ed9479e1368225045a0bc28efc03d1e9a1aba2e5c1c30a7e04de3ac8f188227172c09b816502260bca216c4a5040e27fa0e1c53f0db210b4096c12d0385476e5f389aa885b14fc8de90cb094612948ed90a3081a10b28edc4a5001e44f428a842ca3a73a4c1b049ef81d200ec1a28d4905f2380425282f30126456425191db001e27bc0c191f91be600b419751bd8eaa47b28ddc041070e432a8b4c269036207aa77fceff1379311629791e902b631128b1c62322d545868b182f694fb0bec53e424d8d9e1b14126826c886314bc8dd43f187e60fc4218848ea25b0b5457b50fd8fa6063249cc62722d515762ae8938a01b403451d50f3859218b4379500f89b63102806cabb151931061668c409ff349144dc89130c22256a7dcc187249d3ede1a18fb697132e245ab4f5f8e3a10dc4fd4f278b762af40134ea1845e0672586c097161914fe24e853e99d733ac38a4a07936a491c5aa48c58df214bc2b8872d140e12ba451cf5f004d14fe4bf896d1e4e1b640c888c511463c9c750853f05923ee27edc74d18153ee687e899d136a26cc82f852f1f722d52793c53f21963c9c36c819111460c8456a80090a9227f40ca91ce9e4f14fc86588a31e4e0b2478884a322f93c9e36c819106423f6c879453f8db206444518f27140208348f386450d12010407482f70a7e3c2a793cf270db23bb40c84f278db2064450091eb0db206444518a01032606547934fdb832e27f456a4fb99702236a73cc6031cf13ece1398cb896d314645b44f9b870a40327a7ce010421396e4e98e5b12011ae61898d008b6b21dc40b85190b6a1c7417d86b89cb714bc72d86d316613d0e2398ee90d753bbe1d4916096ef2dfc4734af98b3e0d2c3a048a392562ddc7a78af90e1a1b640c8896d136a26ac4bf899d21e2491c4d788a312223bbc46e8f850e6226b41988d7b094614fc8014eef84ce18141588531109e1ff442d8887097636fc1d48eef11be23844718bcf10f61dfc35d8ef31e863cb47b38d03067209d47cd4f438f221e2444a87650cba09d46744eef87563b5c5e187291c1a27943698a091a0634b2451c8a311ba1cc41988eee9147) (ReplayFast.packedGroup 6 0x159428981e704f61c3c35386df0db625843048b8515d226844f485d10842251a574cb85134227a46e98905251a23a250fd125170127a648d928d11fd2686487928d11e525865c282bf11ee4a3448946a784f6449445c88b711821a9c4658aef10f63bfc25f89611342251c4e284211ba525861d483ab14ca232c11985d1101601344b089e90a5e3a6474392850a5e0a0c6ec8a1e93d301340438233129a09dc1a68e0d054e022c16388fe92c325044d3888304ee3d4429b91e08e1f44944b58971220a25bc49d89770e1e1b7c15f82c112124a34476470f917222dc5518aef17e219543298789101612ec13c82770e1d079e24b85130366166c0d8819100221a542b2896103ce32b436f82af182638820f3c8b9116e232c77f81e71342251c4978e771389079e89285d12506079c29791c68a27479400841e7925223644a041b19362166c4bf84970022079c0fe859b0366076c34a856513d2144c57486db036240a2574c96d046622e445b88c115de21ec25d89b313560eac4d688cb14ca1bec4ce90d71ea23a647438dd9250a287e18a89f693d300442cf89e9195a1b7c1578c130ce927a624b856500221ac40d981e712c207f41e48233117222dc4608a6515de21ec25d84bf133a287c2978e990b6e16e4942843d08ee048c4f44a1f8022079c4d9496192d625c4882896f124625dc58886fb116e2a8c32a865315de2fc43c487a1097609d4139870f87521d920fec01103fa484c0d9859b04661594255870f138626944c389bb12c2273c2978b370df6216442d88cb10ee1c546ec83151e011c3e2cd81b30aca482436d850da4e626aa0fec59b0366125c00886b10aca07f40c8870f143e26cc8928cc30a1a47cc6f2919b0a5e0e9c2e890911705287e00881b303b61a543a486c704963b1a387c96712de254449183a724e114364928b13130224944a983e11312181c38741fd936200440d985650b361a5425281b1241232b20d8c1b12071079e1a481fd16b506ce24b80110366484c0f3928f163e461428989b113663f9428688cf057e31da353c8b9116e232c57784bb0d85144e34a834901d62b4c1798249187e3c2a0f3c0110366484c24b851303ce26c448889591366184c332c6db04b729fc7f241e78366125c008856506923b1c0de8f83058e25b44d8899d136623d429788ba8367004450f928f163e461400581b3037a0d3485b41b38d2a09a40d983d504b6079c1edc3db0d91096e34a8c5904b61ce436345138c324992008c011092e04248658747249d13d61649078802300444d8421f8db622dc57784bf010e230c3bf88c110f622fc444877b04660d3415382ad215a0abc163819f13ea465c47b8913050622ec0ad808b04ce071c2968c291e66087c4fb40118b3625fc24b856509ea27542cd86db116e2bbc008859d242a12ec25f839d010e0d341539083058e18ac27c801d07e113d64d8801109ea26bc307850d92220d3484744f58b3625fc2b286db116e2bbc25f808722e912ae24b896c802326c42cd80110aca02fe4ea9233069226bc4d686db116e2bbc45f888912fe26ac25f89f5010e067c15640119362144c00884970b361a8c05f89af0bfe183c7818910817f26bc2b286a312da267449589ad0db622dc57782330956187c0d980be8957230c3bf88bf179e22e45598ca9128624442988cdf1a0a34a464a86651bfd0f5630f925e817f17ec1ce84bb12fd004624b859b0aca13d42898a1f0322143457486db117e22dc460883511122bbc4e0887b221a434c94d90f9056a0bf41388e2b231228643538b9108e6017c25585bb07aa41140a68011130223dc05f84bea313256c2e89188991f461c4b94a1f8b3a166c2cf8c8f1401144e1a485128a1b49ec4ad860d137107f64fe850d03f9144e2898a1e9c57259c4b989511c5625ba94dc99f12ae2cdc4be5299895e25aa94bd0290db94a56949892aa04306d4810529393e623d2948c69523ad4a3e30b81daa51b0b2c00d9168a5171a7c8eb528980363812943c2fb10bf26bc4ce88f51222467442f50ad869a42b2940d22b2501029e4d1893111f627cc15d815b11821ef475b80a6a50b109420f85b6a50727144a688d912694a060a08744a4ff181c7ad527d858e0a9a93dc6010c0e257a93cc9ab12b225fc3038ae69bd70d1c3a04cc3a24a330c8e388cf15461b6c36f920f0c0e37aa661d125137a271449a894d0ba22c4466188b8a4ef008405e52758e260d7a939c60712b149c65028b10a4df36dc7d88c1aa4db269c4a68da1126949ae1a78abaa4d31d4486552678c1a2562932c6a31e05498e1898a18a4c31a34865525f836617ea92ec15b11e9496e1be85f499af1d3466b52598d1a288292bcc1b0e8145d61a69174a49f0d348235245836a421a858d1f9216148d615888e4982716742cf8c12a4531d34865520d89ce2a7a506cbad0b751f367d587cd241a1d023e6cfab069e28343e6873c9c6313ac71851f98b3a2b128f6c69b1e0547ae0da82cd1f4230e28efc7550dd94206548837d1c5938f6840886e95f31a6c32545118212044c288803d0b3e0d2c0748af91b6e38f43a391bd05e60be42b181831be546f607491bb869635ea288c1130a221d3481a920a991f003402083c30d46323a8c7c7472195218e16a886287bb0b4c1ee4511822614442ce8109231e1d1c02091a58692)))) (q (q (ReplayFast.packedGroup 6 0x1d041a78497002e04240088747158a03aa028c7f71b21005e24e8497002e0144053819118f6005c0288011092e029c0c880bf0109029e00b8c7f014d0b7632c91f71a45029e00880bf002e029c60d80e78e8a39d43a040a7802e31fc05340d992d6248c6d088ec814f25fc05f8c1b002e004434580bf010a27542558051014e039c4ce84a301d6250c36d88bf1112197c77788b914ca230443d8ab301b21024801816d0a1e145479b871d12560bec1388dad167a1b5c110809310e2052c0a68f6481b3036428b84a5217d03ae05f804081cf004405f8085135503660738648814f004405f9066810b306c6db4051802e02fc1a38e951e9a010200bc9b112fe029c042801101b212ac02880bf01d61b7c36d82af05ba0e1c4d58b85007a004400b849713aa3f94814927321ae23d450f8693119e11fc00d8859109e0b7a1c3c6db0dbe004400b920f13ae181c656803d0dbe0abc0088b85056a239c498891f125e24a4490801b0d260c0c297847f1d0e233c427885b05bf12bc256805f0706170a16ec6df055e1b6c4ea82dd00824a541a7823a85bb2e1402081f591ea06ce1a783e081d7029c042849704b503660288085092e02fc00880a701b203ac34684971fca233c55186df159604be15f891081d71d84562925681b317fc33240a780a226ca042c49700a202fc0088a11068e197c3a087610d7a1a343498041237a03a4042800d05f2158c1e3818307c23e0c27c90e5055e0b1436f801d117e3e9c4449278810b03a41a582f280a326c405380510022021450d89ae810b004405f882f010902de50d8c1a80a325fc00880a700a226ac05f80b7135a13f421c89d71172230c3bf88bf1112223c45b86010ba219844fa8eef128602ee38487a104f209dc6da870904f209dc3b380070fb621045a081f505be42f40d340b78d620216354906680a31ac405380bf0022125c50883470cbe48ac354846108ae03ac028892512ce25f44c189812036180445f88c111121ef4883819f1f060ab40438ea711de0b2c05b80bb1216021452b4051935a125c05380bf068e1ac40088a11245603ac4ce812f0cbe18044eb88bf11121aa421c82db09fa27d40cf8f83055a0abc04384ab01b224ac30089d7117e22242e886511dde22e453288c31b5a193c89387890f7e0142042c3f3010a0fb2097c6b1017e004450886a90872197c24b896f133e26dc907892d01b206cc09740eb86423c5454a80e301d6079c87a8183044e08420d9c6b113a904be36f88b914ca36b445b8aef117e2f3c551865103fe193c3b4878d1dd21ebc41186bb025e200c59c8bcd011a3cfc7fd412f8b6216d206cc6df11861dfc45b8aef068e15cc0a984bf010e04bc50082ad06c20bec62a40519b5a036402840af9dd20d7a053c01117d226bc4d880bf0022029c15a82bf125602bc48840a7892e029c00880bf05ba01044a1896d03660e1a1f0c09324f90e1e4ce834f0dbe230c3bf88b915660f84495908f070d0f8613882fd19e21b5c1f0891083670d3c08f81b313590f860da90aa83671d1432f899d07fe423c210897f0dbe22fc5e787090666230c3bf88c110f624446ff86511cf606cc2358c95204a0a0c2eb83e087ff25fc19986df116e2bbc45c8ab3125609c417e87f111b20a242eb85d900ca1dac3b387990f5e023476842dd892e029c00880bf0d421d14198894312da0b744ce80af070f1b7c461877f1222467485e8aab05f623d4163829700be2da453640af97d2125c057819314010b764ce89ad08721b7c461877f116e22e43fb838707fe108416e43ff836a42a21c3c1fd05bb24ac384827105fa337c6c890c911b2286402382610bae17644f340af958206d48a991a9058a3cc40578ee103c906ce133833106660b743a283670cbe05641c340a780222fa424b80bf14220d1c32f86a10082047c0748a95142a0be41cd89fb030630dc51584171f06021c04982af05b206cc4b989c9126223ec03580a683670fdc1ff861f03660e744d886df116e2bbc260897e87ff26c40fe896d0dc622e445f8aa314ca2f3c4ce83ff1b5a24aa2b7c15b11d5144e0d78a2e889f26bc210c8b312210ffe4bf895908e63d0c2b783a3089d087e4d781fda4ce26c205fc0bf0022125c82e810883672c947de81db1fae0faa05fc49d12fe004494880112516125c25b81b303fa06444ea86db116e00ec01f8011017e252410f89c0817f02fc4d6421fa3ae129479c834d03cf0a9491682ac817f12ac24b84b7036607f40c889d50db622fc44490e5116e2bbc27e89ab148a08cc4ce80bf03ce087a05fc4b713aa1b6c45f888921ca22dc5778a45046602fc0f3c5730eea21040f3894283fb07f44d843e18ae61dd44f288251ff62f342d8821d1a590e1e6ff8651192907fe3278f4283fb0d241c384b7036600ec01f89d521ca1b6c45f888903fa197c79c825315a626ac2f2839d1f060ab417c809f230202ec05b862b07e249e20fec01123ad079e33087090db622e445f888f11122e6c7778b41101607dc1ff41db9f7a42ea0d9c01120b906c617f87688023283c00883870d3e167c2ce916d03fe3dec8014011892e004434a81b102123bc43a68615181d06c6008859b0aca125c0d981db03fa06c40c881e712fa47941f086c31176233c4778aa30dbe0afc946890a83cf06cc2cd8497036206440fe801103b6) (ReplayFast.packedGroup 6 0x1be442788cf0e2a088c42587f514ba14444bf912d1386263c06f850307f618d45e9872e938718542638ca6918b02cc4bf86150f6e2d2c43e89b30df244b4433851111ea263c0ad8e7d0b72017c43a8a7d052d219e47a8e25229102ce5a580b31365162631a85028167335c4da88a71b92219c4ce86f90166232452e8ac906622a3461c858881671be43db887d0e2a0bec4538dc910ce267414b805f016625b456e88c490cf219c4dbc8a71339219e30a88a70f6e335c5a58dc910fa219c25b84f7136e16e40ad890111da3f1c4748a1f1386423c0da85cb068a28ae8118040943f06ec4f4cfa10549270e029886f151a017c19888c4936f21f466b87b7136a21cc52e887511961be438a8ac905f60cc414a8c391be62a340bf805290cf12dc47f89a712ee056c2dc8877109e216c2578f930976017c043839d05320a5c5608b6310cd21f64db8dc909a618545a58cd70f6e229c24b8da3193e270c4d489a712fa26347e3894110fa216442d88cb100e237438a85071d3e0bec726487d90fa12ec1ce8b631e19270e6e484d312fe229c3db8dc919ae2d2c7b4886509a6125c64f8da3136a270c4e4d25d0b71270e43b88730f76216c52e872d066237cc54681bb010e21bc755805f13d107260ad80130b7221dc3dd81c9169a02b24b0d25b15223c723dbc961092e0b244b089b710fa185456b84d310ca3da45a58cd7114e368c64f89c113861edc7d081bb1e191ede1648df3151a06ec043886f00be27243db8a5d15de1ca42618a0f8cbe0e742fa49c993d2283c28f88ff1392246a507c90f139223ca4f4c8f1121a272615e8c329387324c4e949c192fa262428f897a936f18548f5496185922d2c30a8ad7114e16c44b084df10c626862518a01037633924b0c8a705922d2c60e85b080a721bc0298e3c916720cc69b486b878641ec43548a78c2a464a438ce7d136521ae34786c4904723bc5bf897c901b188c53147f18b2617123f7cda313a6492439447cd9c023ed417947118ad62e2a387cc0500611a9e3aa923c8d47025c884468b836a29021d0c3a1074a279a0abc52102ad18261b583ac8baf25b44c785c38a3626722dac49f246e0a522d8cfbf1332269c28d89768b5724ac4c7899d0a361dda1efc3df0041169e3aa8cae8b3f09cc32d85d9101515ce30e86ee83bf0b3c03e84eb1efa1bcc0e881df054a15cc063459d9c2e01f438b8e0b072612d22cdc61d23d5163672e81b5176a187405c90868b1302cc6f98b2310dd15ce90e914088272a4420945158eea20b425f84bb177a000c1d7438f871e01041d985148ac7169c00885aa83cf079c257451588f60fba1a0ce9b12fd079e7df851b133106ce0c981ad03d104c612f83331b81033615d82751f1502fe22b84630b9902ee03f82d509d6407406340b58eaa44fa057c5511c15021618982671cde0d7a025c7350e6e052a00bce430511004600b80110b1a1d3c39e8497021247e49134017802e26c201bc8a70d8d005e00b87cd002e31fc0088751135e1274008858d002e4a2c3a58eed092e13f401b8563010a1804255804b0daa09dc05782af008242341a7865f054a067c2f38a5913ad02be18186ff0c66276c45c88bf116e230c46587f711122bbc3bf86590cae3d444bf860118d229143c687910f12292c3f98795066a3f12025c4ab0022163494586330b5e1c8427e80af056a0b040258041124a06cc477404b8c020c0c37f86db117222dc4658aef1ea2012a057c4ab06061bfc00886330b5e1c8427e89db117222dc4658aef1ea225fc025c8cb0cb21bfc02582dc810b00442c6926f135500de945926f0b5e24ec4a6893d128a01043008037023e42344eb865f117222fc45b88c314ca2f3c4448aef0efe19640578e45010a1b5432b8a4515ce1da47748847222902be15a82c1017d021630089d7117e2224777865911861dfc45b8aef11722994020811f1c8a02143688a450cae1c44057408593ae22dc5778041023e1804390865713c21e242ea886b0eca4894044804524c602fa01bc9d7116e2bbc45f88890c021c8419887450cbe1a7c020811f006e1b4452285e70482203a01bc9d7117e2f3c3008659116e2bbc45c88cb0cae3d443c48769101a21ac4238341006e098405d9114809721ac3f587bf0fee202c2e985d50eca07ec0258d75019a488a00bc0110b1a005c04280b5199a272205ac0170a2a270a042c017138600443a8874b2265005e05a8085002e1c348f890ca810b021405a80110b1a495a05fc041123e06cc47440bb966e2f040988588816b005c38692690021005e24e80850ac602fc05d8017241602d205dc0110b1a42c205ac9cb138a26f433086010ba213f44c486db14b622e445f88b711860eac1d4888f11121dfc2f380b50176253205ac9cb138a26f433085d10c02125c36d88bf1112179c0cf88b914ca26244bb8a5b07524474008858d068e28447c184a50d5248ac156845703ce027c49a82cb09de02d448d85c71b7e193c3f7456380221d2c4d94515817e442a042c0110b1a02141a6874087ff453c63841d78d461cf205fc1d70021029e181891e810b00443a59268802f167c6084011802e004424b8109014e02fc63d808481d7060c32240a7802e029c24b8109002203ac930873c870f18745b342dfa2aa473a0c8c37d078503ae0539229002d029e00880170e8e)) (q (ReplayFast.packedGroup 6 0x1d4c28c85cb1e9239342c68c0f0a2215645cb8753135d163616b858c981f327c16d8e511cea25ec4be898b12a61c0c7158abd181d39d673a898d14ce255273ac99d14ce25946ec8e6f8cd23b92728cc9f05b6267c4c8898112b626fc5ba8dd910ea201c7284e4d92e63724722c59b12dd3766381853111ba236c470884f10b6201c43d84ad14123b9c28385031de636d66ec85b701aa20fe21d883e972f14442ac8b971b6938f64928e338eee23ba6dac5110ab238f4719896d1b6a01542d5c5ab11e938f64ce8a711c7a18742b986ed05ae13da71ecdb50a32381c4ac4e2b97162612703c97f135e299c4d54df7924e26343bb88f09bcb0b342b94dc992a225a44b58967175b2dd45d68b369b6b15946f58db49b7324c44738929177624826dac511195d354e4908b37124922b645690b49a6f00b46408ec305e51fbe3f789bc9a53216c427929b03ce467a691c97912d625a46478f8c9a0b0b24788803b028a06fc6f94cff9cfa12b47a5806900c63a1233ec20d05ed0cf633e833d0e5533e62e9880a87d70ed41c883ea865f0cbc7164cd7920223c458988ee999b15ac4b54cc392ae15ac4b24caf936a345c4ce4cad843e1b6a651c5f7145e1aaa649cca30e5131fe34286c90856190a63dc525150d31de0da86191b2531662788a38989b0ee46424c458e0a1c2c4c5801112f51ae64c4897b138223bc492890b0dfa2cc474586b890cf26744d98ccb10cd30fe1638d0698672edc7804c138ea2164c3a1413589de006c09a4a5794ae1712608ce9f14863aaa578c57b15e23a7a602c34d069e40840204bc58fea23225dbc729048a1cb254bc0410b2e3eb22dac4d723bd12ce3d087f900f30bf436b896c80eb30b4259904880ab01d453b87550e8e1d4c2da807900aa0cc456a8519133a26d468b808111c221ec0c0c9c91339020639881810e5901e603c84a1010101e603c897e8a872a5c439407994ee1d543a385b5193e02043a980750642015419885431352266c480815b00f225e428d85b910ee0b2442791348b6b12940404055810200241908a9500aa313c76c4543993e010c03c82c9052e150c6fb407980f23e3a2a1c99d05b616d44c882c905462b0414a82971f2a150a2dac7031d3e237446d88e111c6216c403887b0efe12ec25f8087044e23b44b9896f1eae2b0448442278506146c5b98dd90a0e140c2dc843d01aa0dc40ad87c311f620ac5ba83ae8103020456a41818e0619a44ca411991ee26e44cf8b6112b5020653b874700ea0c842da9027010230b41138b5281030b7c0c082270232020476c45b58a8a044a08cc02b02323b6203ac32100ea1c6a108ce5d1f2901d63a389b506420b5414b807b052a38542888075176e089c0188181001e1d543a385b5193e2f147ca85cb04221c7420386430cbe301417983310e61301676d83e101dd2ede1908bb6978b1d5416a83211c2a0a5c02f8c05178a23744279298980b237442782d5064238542888755052e01d42da8747193e017c5e28c110e063012608c4af12d1303e5d589808b6b0b542da8b8c980b238443d88db100e2374427832105aa0a5c03d805f052a1d4c3aa850701920bdc7ca82270e3a00c421a84330b6e303c2798c04981f12bc6474c0580363dca5e2c51915a92ede8218f14973b29743fa8e50972321d4439880714ba39425c1cce506fe17e20ecd12d09be298c5c6809703b20f7c2684b698ad632921ffc59307fd2d3694284ac9697004c23c4b4589c2381a057c74b151602bc38d48ab8e0e22aa5a0c74b195d2c8e2bd812b09760dc42004b1f856a363a3c9c525150504d6244862507e5014638580d1029e0cd42be808b00a204d2030c27101a602240308dcf0f262002589ceab0af633e2574c7030af62f1256ec4ed0c42381a408c8110de12a9e16980b290231bcc311875c89ab135455341e598b220440f2454b8a963132245c6c709161b122aec921095216bc475855d00221d1c4aa896323e633dc37e8ad3959a2cc22aec965124212a42d788eb0aba044c4aa851b0ad61dda1d8c51b1726354c1c386b11632177425b8959136a23d448884730e0615ac0098b8b10ee21d44398833100e297469b83d30a060e241c28443076220a440e8bb694fb06ec0294a6385aa2e74683813b2281296e702803d192e29662e285cd14af04540b2463988c20fca2cfc8cb14ca1bf474084ad0446040421387890ee600a43d58825112e18e452b806f04fe167c6dc880a94af000c1c5463994ca12b421386fd100e0e1432d859f00de0124023880b0c7241c22cfca65095a109c504859f0ec9292e37e8003008e41c42838a41888a10024e1c15901ee0d9a4dbccff11c1178e133860308e6004c0ad85bd10ee21e43f28833179e21341e985e31cf1231637c8ff490fb3c9457347b7859202ca245c48b005e09b21b1c9b5060300444c741b18ad63f1a059ccd7136a2d2c05989b281bf0c040d840b381be250c30a80b3225a23d430a87b70ffe23543bf88d310f6232452e8303066e229c4ce815b0b7a0d8c233825d168a2f22059ccd7114e02cc397d0f11369037e059887d19ae144406f89b68d87274c2b5899881bf345c4da40b390fa25b44db8cd7136a185445387b7169621f405989b3118a29944278875119e16e42db842301be1b0c8968c4481bf185445387b71b922d2c43e80b31366) (q (ReplayFast.packedGroup 6 0x1d043a287470e9a1d3c2d887ad055a3acc04389b313f222b23d6c7410e9a125464c849d0e9e0d743a385b10e8a277c0d687ad0d3a118443082a7010e22b44e588ff126a269c48d89630566178a456cfd9119a2cc446787bb21ce193491848618dd20a8426847ad893e0f1479c809d1ed61342236c9df08da1cdc2e04753835e3fba2e0cfdd07822d92236cac71fb909f613382b30e56237447187e50f461dfc576827d06bd0d7647b8991137225bc4cf895b04a2146c56d8bba84a323dc4c8899f19ee24b20c8c2511b2a064457c40b79d922fac0a48f9d0ac501e605b8079049b12544b640b780f202dc456896c816f250c03c896d1d0e263c12686151356093431186150f5a02dc4bf875319aa17fc1d38a471c461c6c17d8a7317c6170421c869314361cfc2b28331166e216442e8861100e20d43bf88f5125624444ce8013056e01440ad8d9b07a60d74236825f12312f8e1d38c7d069e197c3438e9d21ca15945f24a739c6a306c6b74a47849a188c05b8753148e04a20f1c3a717c62cda05bc75320c101e603c824d0ea6388c0f180b71d1d078e03c87531c4633f40f187ad14e612a412686210c2a159467284f715723b0c4bf4cfd8f5a01e453984a9049a18542ff8753206e33f44bf8deb068e159439f865f23b5078e03c87531d1612a43a981e3247a3a1c3a98aa18e36309c5504cfd9d0e093430a875321ca1c643438cfd0c85078e03c84a90ea62bac38c81e314e63a1c12686231c4609b455084330d961a4c2e0921b07c13a2e6f582cf068e0a9c0a390748f5b0934310895880f30934310895909521eb403c4af389e22bfa3d6c0551d0e093430a8753131e26ac4da91730e061eb491e8d1d133a2bcc4bf47ad8ea62ae402a89431d0e263c12686231222188430a85ff11ea004c3d6917f09ed1eb625b891111ea0af41648ab91f022c740c38e8a80f312a474387531d8e3474495855111ea40dc03589430f5a01e2763ce87131e26d412686151d0e188c2ff87530e063b1c81b8719193e14644958911135625fc8ea899d074e216442e8af31ac614c45098a65156620d419c833b00ca12b46ed8f9b13c93b1e12686150c461d4c4bf857b1d8648f48884ec3935612a459b885915663a56495894300f309c403c4e8b96d2056c88b4ccd999a25a2483c90712162cdc4894e87849a18543a98b47968e0422456c753115a1c6a742ce351ade388c60d4e7b920a09c44814d6f9d8e339474e4c7d8e7e052439e45c18082158c34a8a20896724ac4a18271096516ae3bb88f68aa332bc2d5896c81330264007453fa4ee13da1eccd6f131d09363a987190e36046c376824d006208b436785c118fa139c1ec8aa10a7e2d8c500424d8ea6046c01785510aaa10cc126808118160caa73ccb7f125139de3fe80789ceb250c8b9914906063c4a739c48d005a04547e74cd399a63a6a728c5d5101605dc2f44df78af6329217fc333066a0bfc8444dc1866e2da46798dc0914b2dd44528df68b13201c2c44e4d98562b52722c43b1bad38ce194871a936f26dc6524c099f5e3eac6044cb3924a32cc2b88011126d299e2b38a669a2f184468b4cfb9e463292550c71919f61c6a314caa10dc501ee03d86289c5730ec156455b80221d2c2ad4ce58b2e33926fbc6111cf537660438b129a43118c2b14d179cf6235c5e44ce9801a0e0465e4ce58b320102459c8b310ed2b4622f814700811afe0068ce480e71bcc37886210eb9011605580ad008a01ca35ec6bf0d7a173c09e85c483b30b3c6838b8d15a2076260fc00916c63bf423086aa981f13b43ae4b979eda2e46292898e957b191422e8648947f1a6451f4a8585920a5414b8f9505ee12548b84a4386263d1249cc3431ce522b64fd875315091c5e1648c1c8b1b00f48a243dd8166218c3138ac1211e06d47988145032e0d44748825907ba17ea2aec87710ea213c46588711ee23a022acc9ab157e26ba040c5110a32156402a8b970ea61d1c38b8081126224a449389370ad62e445c589211e922dda113c3311a0d02064ce85110a32156402a8b970ea6089c2c680810e8e157468b85aa8abb266c4e6890119ee299443a82cd1776310c2ae4081844e14442ac8b970e8e1d4c28c82d71272137c72e8caf0a2226d44c78703110226ac0408bdf066234bc4564881935e238443d8cce8b1b25ac28889690ab22e5c3a389790ad61c0c3a98973044e14642c6887314ba1ca43348e448b1b25ac2b5900f1a41089e2888559172e1c5c3a3875300aa146464f858d22b6290c113896b12d222044764227993e37dc4ce8e330e060b6c55e88dd11b62384427885b100e21ec59c8a09095a12ec47d8ee7250a089c60f8dd91f6633a255ecee51d3e0cc43bb88fb059a30e433488f69487239c49489271103056c5c885b88b1b14442ac8b970e8e327c3a980550a320b5c2c689311252249c492893711023b9474f8d5f066230e2440c8dd11c2216c43d84bf171616e40438fbb1241163660785110ab22e5c3a38c9f0ea614642e58f490b1a22044b98dc912dd220664f8abd1c9a26544d189cd12be26e44408a431eb12af63198c9f12f625f44c589530e0e2f7c55e8e2a9c9b2674726899112b626fc5ba8abd1d813936533895512ca3b0467488dd11c209d4139884f10b621ec2568ef31dce32e2607c5110ab22e5c3a38c9f0e2e) (ReplayFast.packedGroup 6 0xd1c3a787410e7e16642cb8f38919b141c28180f506da27b2039c2cf09e6025c61f834721462c2403947ef994a252233fc033006a19fa3f1cacf050d1ee61678097160e277a3d6c149072d1d4e32287371be51c5e30d86c387762d8c4ef46bf80fa38a2355c4e700e51a8e0ac85ba8b93134c40641af822606bc2d4819b85ae144c273801f09a618740cd45b5a13617ea16bc4eb05ae39722d4c59b0211066e16681b51ba22c8435f822b03350b7e08990ca835f2a9c8654113892e06bc4fe8113064e0b7a177c6e515d5044e0d7854105de004424b811324751296089911085bf128c25282df032a003a177c1af0a8216a428c8079092e0044089849d136a26bc4ce8959128643c423989b6835f125c0d785a9093a0b3c03c81090022044c25184a5001e06ec15482a5012616341e182ef233116a624b8daf021106be25281ae8a270b3472e4413836a17ea0d7c079092e042420980110226164438c8755035e1c740868517093a128c2d4800f22421d4c88841af8022125c08985910e321d54209911100f2125c084861d0022044c24e85b51402144c0d786ab1fdd16d6008803b0b522dba2c8c4970e2d154616989d8882701e4008849702121544209871d02261c5c61345518022292424b81090226187488887190dce125c60e44138aa2496c209455188ba1aac76f803b2101133600889b48993379c1ac44c7898e004481f89ac898f263c38389ac89430b5c2b941d78e822b140eb904088c7233452389c480b30d1c6f5873f08c648ac354900b04a637d417c832500b203ba246c20d157911be55e8040814f029c4ef82cf08de2c34010446f89be125425082cf0d450cbe4038f4681b3277c51384c71cb9029e06c80a7092a12742a842079f7e3cf459841e581b2029c24a89df02da127403c8da30b62079410388f312d626344d3827d966201ac79e420782da01e40f285b11b46081c4768979199a25dc7128b30840f05b403c81e50b6209f410388ff0d861dda13ec90117f6396a103c07902da07942d88adb109e233c21841e58b62368c47389271252248c4908937126a15ac73c887710ea213c4658cff062a1c520d5cea10e35036626b80a7092a1274250849f01b2132426585950b2206ac51b85b5065e1bcc16681e4835703642c885950082132c4ef820703562daa103c0d90b2216542658565014e125424e84a1093e081c03c89b5234e428c4b688f51366250c49f8fc6840f18b406c85910b2a132c26484a1093e277c8cc909d186d07962e490a3234d036626b80a713be03640dd81e50c2a09f410390a3078228fc88d891884fb18544ef81bb09ae30dc15284cd013a1b9c5b287ad017e115c52b42078c2a277c0dd84d70b1a081c37382a9099a02745118b64840f1eb409d848c83cb03642cd89df0376029c24a849d146e16d45b185f7099a197c61b90a5066244e44da896d12560c4c5cb40d989ae007c24a849d13be03643ac8755040e0b340d681e5030a061c4d9892b12da23d4035831305660a3c400877d1cfa263a103c49d014e12542e4820711f623fc326899b11f1081e24e8495014e17242298ff9123e272c49a897712c6246c0358207061e062c57687e3051d081e24e80a708a612542e4891f133225dc4b1893500d63fe448d8013078a11bc2578523137a274c4e586691b461e243c88895040e09f42e8865c840f029c4e9833106720cec664820688df272c13389bd13a619a44cc8da31096214452e8bcf0ef61fbc3958dcd0d762bb42c083390f2a11bc67143c59aba149c50587b8840f029c24a849d0942127c4ef83c509a20274103917893371274250849f15f2277a48fc49d13be1254250849f123e25cc3268af912e1247e24e849513be05b46d1891f0942127c4cd8525132a19344c98af9841a2fe43228abd1eba104435682591a6e13424cdc06b166a2cc248fc92d1262249c4918921126e357c292865919fe212c4278a5d119e3734395865717a5172689c914d0b9224fc8e488cf1192213c52e8b39126e247c6af8bc888a7114c91a88e688a70acc15e8902840f010414f8453219a081c701445388a61726473890102f623a2229d14d227224fc8e488cf0ffa3a5206cc4d7093e1bc416680d909a2027422987ad00f2029c24a84d70de20b34376849f01b2134404e84530f5a26d4020849d13be1724015819d19224334430896d11ea250c4d9893f20be472a2e4c1650b92173424385608f5b1234739816488a7135c37687ad08a6171249fc525124e266c676893e8f5b135c3768af902ca1eb257cc1150f5b1734229c4810c5903661e28453007a2962053c495093a1eb406c80a709ae164c39e8fdd08c22462053c49d092a1eb406c80a7068e2a82563cda119e2239248ccbf509a1029e24e84950f5a03640538fdd115b16847ea40a7893a12542d887ad01b20d1c60480a7115a1ff448c48ad90ee233c53988ac81b31d1c3a6874f0e6e1ce42d880d910ee233c4568a1114e722a48e340d98e9e1d343a385b10662213c1a380a714e62b1c8e388d50efe2b6c06c893a95b712bc03588f4814f16c449389231b7224d40538b9f1d012b1e37e88f1167225a2539c8ff167225da523c707133124667f682fd18be09c45968b5111fd22b64e588ff134e2eec4b14861a2da277a3d6c4a1093e1eb42d185a10996469a3d6c495093a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c34682a121c626d4043897f1162185c3558add168a3b4c4d8896d164a0e0c4e98b130a32437c4c746ab8e1a26d487188b121b2215c58986df131e26c43558d3e87b722c484d8c8484d322c4125c6170d85019e033868b12fd019e45883d50d1a438c38689b50cbe09a408f824b059a26c4162892b059623d415786df150e22dc460842914ba1ef4395872906620ce42c18b3b1a76021c03343d59d7e22c2134c24b059a06d481186170082426c13486c90d8e41f4244875b0ac64172125c1b52046185c61c8bb5028a010484d824b22d20f6c1ea439b8e1a0f241cd86df016613ec0498ac1041d13ee16088f487371b6437c88b714ba1cac39483310aca0f64878917301d238041cd849722b230dc8df8c07012604e421584fb0b8d06be2d781af1426263c3e3827b0de91f1e13d87c6942706bc13d85af002204a20d7c8b10c462c3c4da81af12fe284c4c78aaf0b512c3e184827105b62f9a509ca13161e0acc47a4be78022263c52a88cf11623ffc3d190e50d1a3afa0d7c5af21b23f1c297896d0a3e263c0d788b10c460b6c7ff82cd123e23d46d390ea961f22c43118a1311ea37bc4b68aaf89a641a2509d16311611f1e4ce851f125609c416d90e51ffe48ba37ac6f511611bee25b86fb114e2ea462c892b12da14e447a46fb8f6e1bd609485ed8c2a1d34927868d24b22a24362834f08aa01022c4ca6519fd089e2f688b10e1a0b3c6ae896d0212263c2928589044e447c4068ab918a200840878d1f12b1162616785ed11621d345878588844f26d482f81b91eda089c1ec46358a4a167a2f6c9ab21ca26b432986550df613c426f84eb09e6267486b897f12da04244ac84cd074e263c55787c71426216442e804914ca201c4448e990a06233431a81770bd91626458874d0b1217fc37a810e8b1335744b68109131e14944d590e5135a1bec6b784f109be13cc6658aaf12fe256442c858917cd35be458874d0de135764588f69135643946c1891f18a21d343ac85ff12b226d482f899d10fa372a69fc01115bf04243db85110b524442266c571099a332a0a8c9ad0ca6195437d88b10d622fc401487891092054423b843d08823ae41b14151935a16dc2dd851f02a2263c00889b50cf22d5229cc9110e1a02cc4bf89ad0ca6195437d8def061209c44c78d3f10a600443fc87fd0a7226d43b48a9b1b1a2b7a6a3c3bf078202745d3912e93bb27744ef4d0ba1b2267437c86df116e23045518a5d10f62fc46858d5d1aaa351a6aed0d90dbe10a437c88b714ba1ca429a8d470cee26b26a3c6f90dbe22dc52e8bb7173e34ee4d68d378caa27da692c5851ea91f1e3e387c9155f332c90240b393662abc15790cb122226b437d82bf056226c449580b318a226ac010810f12b233f4084896d131e149468f8b9315e625fc6658e1d166d347e4d590e521961d343ac89b520be2674531887d12fd33f603e84eb19aa02ec3ac8e28955f244415e88f48017002c09f8ace801746cc09f800a84d709ac5574ad995b219ec7384a7f8db629fc18d4a538cf6294a676c58106761cb2671c3131d013326035820699771d7465d40b7a0b202da5d4c4e314710b5e164886505ae13ac66a807d126e385c01080c3045e02ec5d480930062059c3aa9122995b0b241528a3b028a3faa648c2c903760a9451d8c5f828a027a62ec5771ef12a662c18a9895f71d64767409b89be026a533c51b14cd27f64fe899a8987009c46e885b110e130c57d8aa48f03147c2b387811d7520c61d3883110b2130451e808b08f120461668810986b125c0844c278c4a1b3260ec74b1d09005e369806d002d2fee382894297eb136c30d8ad694970e2c62e8476806b1bf428385031496035401a8400812b165404a84d497d714e45f2c06914d92f8e29b8bcb884e274a5cfc33b18692dbe3388d3a96a315dc74985b8967315dc797459f94ca167c73e428b84ea019414549778e9627f44bb4b3599ca1d021e5c3cb09592c263a3873e960f06ec24d40638026233c469884f0f761f9443d8e7d095a430c02f8063070a0a646888f3a8f2f351c3cb409b8f72026a02cc01100b10f1603483c487bb41ac1ee47098e1240aa0f3c4a903cd2be636c8cac810b0ac40424aed82864a0219ec7050679290e1598a42934312744d040f18d2e1fea077c0e51af5038634b8642801f038400740e581ca003a02ec05d001d015e02b800e80b7016c00740438086003a005c00b01dd002600480f0959f0024077409f8012027a553c2bd1c5d178e15e85e2952f0edc26e84d094af16341a8825910c1292647d88e519e223a24ddc92d137625bc47b906322ae25122d1c4d10b46168443045238a36347a1c4c52307122f32523c03f0076158c9454a379332269c2b38988944f23c448048f38e52329489d48f191d623cc4788d249447234c43d85b91339282e128896e940b269c0ad88fe93fb3eac1a78a9693db1d3c4cd834b06922a5a4cdc74f12ef1d0439f869f19c925a64bb8969127623b40e2896a8937126c7864991937225144c8891311ee267c4a6c2671b8123c6479856b11e122f68f6899a90db21b445e894c93b3281436f49d397961b7a4cdc0410d321fea4c6c4b70b5e159c4c690ec820b03f408285b88137025c16780210136298c884498d8022265249fc0bb006124de03e914a923f13ac37949199f06) (ReplayFast.packedGroup 6 0x17b44d880fb023e019c1ce845f0dbe1cf445b875115de3ae44ce40fb8e1a24440598b7905ea22e445b88c30afa232c577877f097e4524091871306c103be45885ed01de15943868011131e118c054897f008622c44d88a890ea2267428f88bb150e23d449582c7211e0a9c48880b3010e2dec5bc40ef81461d12054c0a3073202a44da84cf0e8902a615083bf073202a404e8c3707360cdc077894281530e6c37c839905420f041ce804311621dbc02082ad054a08cc0438d47012e0abc2ff86150c3223d44d8891100262de405488bf116e230441a8a5d0f7a0f4c0558d890846110407d439b8df20e6415083c1073a010c458839b0ede010415682a50466021c6a38097055e17fc30a861911ea26c4488801316f202a445f88b7118220d452e87bd07a62a7439680ab0846049c07dc0fb1a750e6e1cc809d21250bd6461877f1172232c8a487830e2610a417a439985420f0402188b10e1a0cc41cd8041069e0d144da90e307d6185430c89b1122202cc1cc8b7904be22e446188cb0efe49d48a443eb87d6104e0dd89de87d7028c2fb439b8662028c11981bd069a0d0c4da90e30bee0e664588619073218544d843998e1a02cc488804316f222e445b88c30f06232c52e877f22922a74389842923a634ea150c0a3045b2d944ef411f8c32104a051c2a11162426c051897f045a26742ca811f1362027424e84d1131e12544ef84d912da30dc27d86df0a4a0d148b288b8854322c434689b5023e26c484d80a312fe027432f85f305520ab415783311b8508b6458868d136a047c4d8909b014625fc04e865f008608b44958ac11222184c134cba303c908b608f89b111621a34051897f21c62a1c28f81e5893a263a08fc8b1014625fc02183c90f721edc0f240a3814622c408f87b70c2a1a344da90e30cbe010c1e4899d16aa236c465847d0a3e08964d0898e814722c408f87b712561a344da84b72136197c021875917520c4c6f283c90042028c04984f1059e0584062411f91621a344da84b721361a44347865f00860e6c4d840a392da23d429c89430a22263c1ec85250371019e458868f0e1a3afc059404391622564021868f1899010e4ac82a104d225fc03388b10c2e010c1da85f51c5a197c34689b501461edc08f899d21b204a45aa894311b623841a288cb10f60a9c16788f50862056c4b685bb09ce119c1f5411f95ba0e6400e40a38e1a22c41da86170bea1a344da89b104d225fc32f8067016608b4251898e808722c44ac86170086028c84d8d9d0081028e03380a3003a23d4112892b0a7a160c4d8811f13e5160e4588add128606bc4ce453d9162185c5b18449868a03ba116c6df14be3b92112c8b10c2e2d8c386806701661edc4d882250dbe22dc52e822d01de047e45c88cb023e09a44bf870d00ce02cc48888b122921c4c22489b500221a344c78a55211a2672224c8b91196452421487131ffe230c3bf88b714ba250c65283370b061e0c17ac35f04be34ea116c331068a0d3c14e8fff136a2f5c2fd42258e1a22c43db89b10c2e2d8c150826912fe019c05982a706620d3c4da8a4d02a328044c740a39162185c5b18067242e22c415080a30c2e2d8c3868067016624ac0a882a7055a0b3c0de89b10082089424484ef02c229ac8e2870d1196112428c85c70b1e263c740849b12d9089658888b91196126c7f2415180ce22c430b85f902a20d3c8884151a1363062051c0a321460a9a051c61716c6028c15681bd01de0102051c29d068a16d2021c95905421c3403380b3122222c430b839d01460544244853d058e24ac2fc8c37055a010c0de85f300821b14364875104ba09b44da90e3044a08b431b80e505e918de18989ad128645cc73a86531b1e09c473387fd156e20541838d131aed17e645884ef0912185c31b83450bf118de84d8fe1008117e6198892b062605840a4834f0b8e26d428c91c91eda232440289ad128618dc625453d8e1a22c41ce815109de122415080670166185c15382a90be62aec93586c90f5a05841a289b504ba171c28c8e7487331d646a6415184d225fc3868067016636bc4ce89b10dbe22dc5778eb9131e00444da90d90975028e1ce895904d225fc3868067016623d4051899d073226c436f88b711822a8c52e8aef10f63ae44c78011136a43640a8439984d225fc4ce88b1098e1edc495839920ca26d486c84bd87720f6e24b898e8773147c63084ba8733131c4b6852f15a63a8a051c067003a22c424480a3077226c44e384ed0eb22ea40208e11027a43041cc43b98aca0e74134897f0e1a019c05989d8814722c42448067003a23d41ce82a104d225fc38680b30c2e0ee44d883db0d8a1b243a8825d0dbe26d4461877f014625b427084bd066230dc15382ad05b206f4894924104d912f65268365131e053429e85c681471b7c461877f1caa27645f5808b0b062f8c69d833906ca0d7c051871314d90f6e150870d00ce02cc458865f0d1a17cc4da90e3055a0cc452743b9891213b43ac8ba90d550a86134897f0e1a019c05988b10c2e0a841ce83b9076a0f6c00e85f913621edc49584bd138e13b4244875917522b44355ce111636171225ec4c7010e25fc4ce81af12861aac4c785670a3e318425e46ab892e14422fcc0871ca90f6e0498ba701210a86134870d00ce02cc458861707b6024c00e85f50bf2)) (q (ReplayFast.packedGroup 6 0x3be38681c9136a00444c780ef133a147c23180fb12b222c4543892b021e23d409c813b027207244da8011131e03bc4ce851f021e23d407d8959003622c4312928d068e306c8a4847f119e0fcc42d839d076e3ae44bf413b85a2006c312928d03660f8402082a708fe02441d983f282731c340e489b50022263c077899d0a3e118c543892b021e23d416880fb12b222c431286b1027213a426e813b12da25fc2b185651a4211fc3628739054e167c0438d6a82771c340e489b50022263c077899d0a3e118c543892b116203ec4ac804321ca0b4427484dd12da25fc0d08dd312860d1c11d41398e1a07244da8011131e147c2318a87125607d4087c1c9136a00444c7851f03c603ec11288b10d620b040ad88bb0dbe15a446088c310f61dfc2de8f671ba903be45880fb12b2189438681c9136a00444c7846309121d44366826b0d8a339434980ef008225b42928a871256043c27788f505822e1453688b900be232c38a914905f60d2c1788c870535043e0e489b5116203ec4ac86250ea212243668ce50d8a1a4c020826b156217340af8161027604e4018810f07ea07540f082aa83c71c340e489b50022263c23183170a561c544678aa30dbe22c407d89590e1a010c0e489b50022118c18b898f0a561c544678aa3044e1894469887b058223d494681e3133a05642dc85651996405404b8a97183507e619d8c6a8393028c37c81c9116e29746a588bf111222e4447804321ca08944d690d10caa3abc0138bc90676090c3c48d3b1be21fac22281f91549090e37c81c91172232c18b8f510e2a25b429583da844f02cc94b41e381f6256445882af056a072c49541c9839225b45c288f501f6256402188b10db61b7c2ff9029055e0ad400d892b0366072c4ce8b9513be25fa0e5c01b036612242778c7907ea0ddc28580910185072602186db20521b7c15782c1056a23d4495807d203d03ee1e4804300c626c428686db01f6010c4da88b714ba072419d90fa8393028c03189b101f6438c4da88b714ba352c1e480430a1a439445f888914a622e446581c9044a34ec7a8824c839303ec4da83c90086018c4d8850d17e503ee1e480430e1a018c4d8850d0146439411288b10022118c4c781c9133a1d440e5897f0db60e9c45f88b7234222245778ae7148a06bc5e08b3701f6197c026857d0e8634ec5de8331062e05541608e64839722c40e4899d0ea240441ff88ad183507263868011131e118c1e4804300c626c428690e5044a22c4358851f0db622e408288cb12fe1c5418b81c90b3e09320e4c06313620f24021850d0db6230443d88bf111222e4532851f014643941128bb9176611a42b68d3b035e0f2c12641af8bd2090c2f241378a3e2672093c2c71c29018e03181ae821f00b424384351bf1018e3868137131e049c4bf84c70792028c02188b109a6137c26b896d11ea26747df815b199224ac164855d0b7215942b58569136a1d347ed918b122202cc0878f7700c63f920d7c12712fe0f24053870d026e263c093897f0792010c45882c9157220343a68759122202cc010810f136a2674531856b0a3e072447a41379a9e049e05183a7098e0f24458812712560b2409b899d035e263c75c851f0f0221640ad8b8111ea25b467e81df004106be09b899d0342049c49582c901460e9c00889b5098626b20d0c5710ace0d8a09bc12712560b2405183a70792010c872822511621c343ac8af31e322ae447a89110166043c271801312da04247c0898f030e0f1409b85790afa34ec0d187e0826f149402190e501462cdc0f189ad10b2068432a8588824f22c409381af026e26720d7c0a3135a049c16683a7096e16bc0d784cd098626d20d7c1af1286028c1d384c7116200443a68347131e387c1dc41278146131c1e4804321ca22c43588911021e049c0d181cb11ea004c4d6822704be267417089b50022263c418880b04e2250c81a836599ca37aa170c3a716ae2e244458889067620dc46f8eb11695097e051804321ca056c3c0898f002226d482f887c844f028c02190e511621d343ac89b520be21f44ce41cb8086089a093c043098e0b84093822711e9049e02183c9021e1c34059891101460e9c87285e9111a1fa444588370f7a2214465822511621ac40098e13024e072c21f89ad04be34dc6378b4a85eb22c43a6875921b226d2170c0430792043c05190e503c50a860a18d4880ef01dc06141058ace147c45c88b71182232c577887b0e2a088c40384bf020a16e44058507024601343c482e1215d03ee2b280a30b263f9a077c54f1e0902a62958c6c8147010c4d540678ea2305c672873c808702a44bf870d00ce26d48718043044a03bc48880b3014626c43098b791a1622fc45b88c30b5e1dec52e877f173e03ec12f833906ca1e0c64484b90486072c009878a81f72de445b8a9b14ba2e7c309822501f634ec18b8a82844b194c4d640fb96f222dc52e8b9f1172232c21480fb131e2a6c69d8f51095503ee214852b153634ea051c0fb116218540518043079202a44bf80ef044a0dfc2fa42258c2a0f0c5b285fb0df606f44a18449008103ee4588615014617d445887b712561854054897f00ce26d4871804307920e741de886b0eb2267486c83b9044903be05183d480cf02a44bf80a3008622c4386801108c6263c0778331069e0d341a380410872) (q (ReplayFast.packedGroup 6 0x2b1c28c8f2110310f165ff874718fa3884020845f1936018455c84f70c5a2d9424d43998c360e364d589ad0cc226ba05dc2d509d602ec35f4377812e341c788820d21462a5c84e845b0c9503de4c784df11ea26bc26984db09be135c1b28377078a0e643868da3136a11cc2b58f8d10ee21d442788331196201c38a864d0446195c17d85070a0603dc1b6838d08e633dc73e805f1f1e240c01480130c2221041e9844308010f163868da3198625444758b7f10ee21d442788cb19ee39f438a89210737017c1a44399873223b464789731212348c30888b287331c346d184ad10962144532884f14ba20d443a88cf144e1c541118399123a36644e64399967215ac6194377896e2c721b2c4d309ae12747df434985f63e3a18cc319044237ea17ad27b1eb50b8630f8b2084fb01c4000863e84d7187c565425f8e0619bc2bf8be0849b093c7e586c8847717f482a82ac83ef29bc14741f58ace336474d41f38e7a1cfc1a48c9a8393339445a41c38f72029c89682d50c5a2c344ef410b8216002a09dc66d0cd5043e12c915e817f1cf47108ce480c7391c63e8fcc80c301843a789fd135a018c1a6834f19ca010405f8bff136648f432689af0902296205fc063069a0d3c0208ce50e9e27f40308693017e115c2e2811502ca1a9c865406380c21d3c580874f0e8207d46728f170e9e27f4872813b0022263c0878063116212cc8db89b282771d3c1a389191bd61cfc63882cf0b32070a087c4c70e1627b44a140638e9e018455c405790de3bac02b8aad1e1d0186030810f0e9e0d341a78ce5158a0102030c4d700c213b44a9874f13fa04ec031898882771d3c26b84e3021e0cc409d894300c213b44a9801112f6259c27888ef13fa260c05a8c45124a431c03582fd165a1fe440088050fea1df46c882e3095e12c427f850103e607dc66e40618276250c08784e309da13c43a789fd069a131c67281c90e7a197c03082cd0dde02d42ff871904761464121892b21ca09c43ce89aa848723ac490827105fa0acc4294061821e0d34672874f03921cf432f8079069e010421c89fd098e04ec4a184e309da13c400880b51ff208ec126806111d6257449085d104e2494a030c45304861b542e885d3132623e448a892f00260bf402880611c120f144298d11084a35dc3f3424d89c613b409d89430e9e27f4263810f069a33940e4873d0cbe01e405a8ff9047613c422988f7125a09c417e88a08487114c1d38ae70f3a222c446827104f239ec41b87c90fd2239c498892700260f4475a8e6b109908ee4b78951220a248c138879c8393043c1a6834f008233943a789fd0276135c27184ed09e207247ea89431ff2010c4de896311fe27144e5915112360e9c384888d04ce24d43f48fb91f11089e316918a83933094865413b868e043e26b84f10e9e266c09d810f0e7e07243a0922b038733942cb82530386402a09dc99b008604ea112c903121a24246f788e483c7255449089511bde23aa0afc52519fd04ee0f186b11286057c4cd84d709da00440fa8225027645444e2899912c6221444588ab074e1f2413890d5098104ee3a7813a844b07d43a7813b137907d63a7813883c726bc4cd81e180f2075e02189b282bf266c26b84ed12a6018c0af41c98e9e40d459a415f89ae1d3c4c4813b8b7e1d0209cd0471669043e3a781d7234a3392082d24b128503ee30e8aca81df3b2c24d8bf9041a30c48518041218a30da051c6931169010e45880fb12b203bc4d88043195623d2021c04312da125407789b11162010c4b681050eb226740ad80fb12b241944da80a312fe0bd408784671e4e26b2087c0ef136222c407d8959008625b40828759133a25fc835862109ce2b5c49580a1003a0bd426383f3073a12f2082c0ef136222c407d895909ce2aa2021c0a101f6256445880ef13621884021810f020a136c09c87590912271c37b86cf0d8a3f4c31c86ae827303ec4ac80ef1362041426d8043095204244c788b10c42131c6648ad71255041608789b501de26c402184a90212263c29284c7116225fc2bd81050eb22674664815b125616e443a82c91701041607789b1008612a4084898f014203ec4ac88b10c42131c09c8cc9020904e6310848909da1b3c37b8fd314b5043e07789b1008612a4084898f0a4a131c13e80ef136222c43a680fb12b21884082d18b125503be07d8043044a1c340e489b50022118c4c781e301de02cc81482271172232c403810512da149474087ff179a29b4111878900521efc4128e5706da0e2a082c1050e1a010c0778227116e2bbc0f181c9136a00444c780fb12b2028c11288b1021e2674244875109c204e428c85c50fe233944bf8233147a3ad469d4139820a043c4ce870d039226d44588751008603bc11388b715de22e446581e30022263c0518225229212544bf8a3d1d6a34ec1198364820b010c077870d044e22e40e489b50022263c07d895911621ac447a863512da13a4386804301de089c461877f1172232c05981c9136a004423180fb12b222c4082899d09121d4409c892b06262cc428c85c50b9e33940a6869521320d9a09cc1c9136a22c4082899d0ea203ec4ac8489027214642e28ce50d2a303439f41398e1a07244da804301de40a4059801108c6478c54141058e1a010c0778227039226d4008898f08c6439411281051b95) (ReplayFast.packedGroup 6 0x19d40a382a08e8337ac57a8fab0e7a1eac3a04563941a2cda123c48d13bd05e601f803b0ac5055e0bb8179048d02b66cd8d2b02ad02ae0ad82bd0156422c05647e789121b123f0c9bd133e23dc88c89128fb7138c25c47ab998e1eaa245d1291a0a3faa22ac74d1442122c22a86c48fb3083424d47c99fba1cdc39c84648f8f0b5448f839307ce24fa3d6c33713691eae8c683508f231e446d4479da41a139c03c859d15f9148e75a852283ff05640a981fe8f1702c425a407580ea126a3bec03f0d26389a3b7c19322a51d3e648849a8e871a643254709931a261237dc943066e369452446f7893612540dd8b828deb1e546f146d9a3fe1b8c5bc860d122d1b3e0a98ee88d9b13a425a46298db2244421086288d8f0b0415f88f505ca244232ac15b0582398c37146538caa194c3c446c3934a261c4e885670022265a35fc70d0d6726bc03c89b28d5f345448846ab97f210bc255466d855219b415246958552317c1524691947637cc91e8c5e8d1f28ec6f9866d869e027a335cfdd0549198637786f109b618b2326c94b13b224f231fc61f117918ee41683ae8c73426c83f46379c46326a308c2cb161917ee3aa8b468bf30db4410838a8bb30b2402b80531e21173e4b3851b12f906462c6835104b206422dfc1b5211e0b147d045b5928622a438589988a6732cc49440dd841a081407280dd080e00c227fc03d08d1121e34c8a910c850c2e185847c839300bc6ab40678ea2019c60b86930391003e0078030870f190c38d8309945a27ea183c7010e590b967be82b98326126a15bc02101750a362d3848684fb1b6c28d8b32849319143638037049209b211ec2291855085e04e8d9e83f7277c0d4c37f18ce0f0a07cc03305722f1a06bc7b70eba0e1a019c03301f1032e05e80c109de0082019c1710fee2acc46586ff061209c413d82db002216d438a84290b7e0ad45198289060e08843b987910f8a1eac3ec87f3019606a4326823d0192011c01980d71d0214cc40580a103f62ca44b38d790ba632644dd403380660cd410b8c4a83532654740897281972acc465828d0b7e0ad437f83090e2a0c1c2148a33044200a444b85af095221a40d480cb0cb508f637f830904e20b947f8823d042d06a637f88cb156616fc15a8a3304420c2438a83070fee09c421487730f561e443f982890952193413e87d910162ca415b83091566232c2df82b50dfe28cc1108715060e1fdc13884290ee61eac3c887f3051212a4326827d0fb22ca430786df11861dfc45f877b0ed21f6c2e9826719e20d9c19980a5035107ee1848ab3119616fc15a8dcf0dfe1c54183842904e228cc11087910fe61f643fb86df101622dc594817315de07ec27f8d351af116fe0b889b08197232c37f83090e2a10a437f830904e2032c40545b580860a342cfc7510b331a1c05f40cb8dfe176432a80ca86172e444b642e789ca23d2146c01111960a32065c7f71f3e18ec06582e682e303e4465817100c20a364ce8cdb131d08661109097165105c600880f9936a05c435888cb1c6e1fdc19b8ae501f210a4138830b0f22225432d8633008505c64658e370fee0cdc57280f90852312c138830b15661bfc184828d008e1e443c687890fb21fcc3d487bf02e2300c15980711fbe035c0198219101505c60b8818d1c6e03e419b827b05b607048da864d19e2085c40980330ce2297406b84ff164d0a36144828d056205c469942b7856e0c246e78b3f1af116562958a828b132e347468d068b070c0c541427f84fe12ba29ec46b0ad216da291c1570112449a280c56d0a4512ce04b9092820347648e182a681fb03f408080ac89570034255407380e61d7425984db157112ce03985830b621d7429c89b5193e1404662861b11ea26744d7853d02b6017c51184b31365160e2c1810880e701cc2c1c61b0a0101ce2d78539079226d4084896d00e626bc5af872911b6237c4658807179e26cc7a88657131e26ac488919d0a4a181432c86bb1c8a140a039c9af136a04241ec89b3135625b44da81090cd2263c29291cb1286042416489df00e6227c6f98331172e0bec542457d913e295c6f9453d993e26ac29e8baa898737cc2618a8c8a7b16c446e884f095e25b229ccda30a2221b2280d18b181e2b5a26ec8e110f6237442d884f095a3bcc7738a091f66207a266d1e70d91130e44f80528983093432244bd9d020e6c73e40ab82b60af405544b98eb22ae2259c3490e29128e24c849b041a12ac55e84a280af0b24648805689571914324845d0821128e6408468890f2bec75e861b128626bc15789ab0cd22a4c19b8bc902f6238c481877f1a1112062bd81b888ff491c4d54469a1460bc2045c08b0112279a224cc052261111601f803b0ac6414a21fcc05211d10c64a98b6111dd0e6632f8399071a0f8c865842597fe2c243a3834d02921bbc020829d08be17ea1ffc7470dd903b64ef85f50bee0f0407643eb92e6146c8ca43d59b4e2da21e8c6b31da90f16167891e8733197c1f190cb0e8e31f45848bff022638841a38c9b0082250c21c8399198a26bc66a898f12fe01844ce89592196197c5ff85650226018426389ad0bae25b43338b7510ee21d44278807095a366c2838651084e03444fb4399873218741c64399a196197c584834717fe1d1c198856500c20e641e28943135e26744ac892b0e32)))) (q (q (ReplayFast.packedGroup 6 0x4473f898e80cb0194037911f00221512032c99d0a5e02440f5806500de1c34008898f1d0226bc467885b109e030c079892b21ca25fc1648ad71572291c25f84af022e021c02f915303a22daa079c06f0022263c37e809103d6267474088c90f42030c37e852f1d0223243fa8507009e140c469887b119e213c4688ba1095e12b429e928501e604841b680471dd21e943df88390f2a1d9442584010cce0ccc0ab40c380de00444c7809103d6267429780651d02234c43d88cf10b6213c13d83411762250c1a380c301ed0d064bf81e38976209c5b940f7854e021c74088cf10b60d02061c2cf059a0892032c06f01460244037874d157247144a181eb0022263c4ce8c2517fa2c04229862100c902460378011131e267425b80c301ee078c612874d17fa028c3108ab90122250a0f1c06f01ee030c38681e3188208941648ab91162045c92889de84a31bf423e41e380de03dc0618011131e267429781e304a224ac56d8acd19c5094616686f300de00444c7899d0a5e151474088cf109e12bc02f91530ede074451d849f225d078e07b80c30c5a2b5c11240f7818601bc38680f70e9a1ba40f182251162045c262928a844b24ac4ce852f15b621543bf911f10bd081e4278ada83c701bc07b86e90e9a030c26d801f0dca3ea44ef409188a6024207bc06f1812010a061c4a90186026c07ac61113bd030e0378d1d059e2bdc26f80971e92010c1bb8c2101860f7c2d1873509a10246254822503c647142978a73119e234c46a884f0f7621ec3bf8065095a3d2c2808569070a02ac47389e3141236b46bb40658dfa14bc0328d5b1741019613886fd0a5e12a467183130eee081c46788c90fc623944758065109e1fd40c581891e962334256406f81221ac438684a90a7226d44ce80f7131e03d4164827b0ad614bc037872d176e33b412888750b7235541aa87991d021ea402342518a5e2e02037c52f11b6238443d86a6808f233c46488d3109e1fd443d84af0a0e2dfc141804700dd03d64ce852f136a03dc4c7856b1f8e1c34254853901ea24aa07bc09109522b7a07ac56b0a5e12a471b8313119206e452e87f5176e33b42818507088e27943e0884b040d02464ce80f703d6024407a84a90212263c4da870d0a7224ac4bf8559079209445db839b119e2324427885b153626bc67b8d251cde14521cdc52f1661094625489b50e1a14e429784dd135d079e470887b1716254c26e892081eb03d44ce89b50c3603dc0f584a90e1a14bc04887550a7226bc23e897f0e52234c43d83d081eb12a44ce852f136a03dc0f5809104a21c3429c875d0dda32fc27b8837020a263c4d782db08fa233c46488d3109e29743fa887b03ce12b4281850710464a141b680f5008e3e146da42518e1a0b343ae857281231c3412880d7133a1c3425485390a5e024446e88db109e232c38a82fb142e3e3a048c0f709521c3412882c903d626744da853907361cb439483310cbe22c45468df3020206ec5008091131e169420583bd08ca119c2ae8f8c87370b246488053151a0cc4564897e84a303dc0f5899d136a1c3425485390a5e0944039839b0bf626ba1cdc4a9021207ac4ce870d0a7214bc46e88db1a52232c1cd45fba2261ca41988669151a256c4c080871a722e2a128c0f703d62674297897f0ab23d2447a8dc7133a09444bf45598eaa094650389aa81ef26744da870d095214e42978251059217ec084898f0ad603dc621855912b103de084870d00e603dc87945fb84a21c342cd84a5893a19d2128c99d0a5e12a4386885310ae233c469884f10f609443dc85fb094a21444da425190ae232452e88cf109e26744da870d095214e4084898f135e15ac4348bab04a121a6386875d1a39215e4ce852f0e1a12a429c847c90a70b3462180a690a3263c4d78a270ad633dc5c589209097011c07a80d48eab14bc44046d7999e26ba353c5b902b618d22fdc4db19750a364cf895715d225f20afc65902bd02d64d9828d016a24aa2d3c4d715710a362d389b3051a1acc8db8061136a250c17e82710d4e1d542d7895912da1b5c55988151b662444425898f0b3617ea2d3c5a71365212e16685730de226ac5748b1c851b13b44d9920123be189c3aa86f100c20a344da48378a2216a403981049063039417948218cbe17d2409cced176e2792402c1ad24052006656917c8ea713cc6b6411780221d4c5a982990fe6045c1a38f83151a06fc005913c8ea73e543a987fd82fe06fa3f9c01116a60a6408b9123243e0cb434e82291f0e192222ac0610d1a49640bc84548fe3195c3b447b18f2a35922d9c5b306cd1cbe1f384b48e131c244d1410d821a002a085c10b1f1d151617d83031f1e250c085c347142a042c54642ab8c3a1d34166905d036a144c2249245003e02e407d8737055507ae2a2872e826315c44bf40ab802604c40f580aa8a8b004466544858c361fea058c1bb066202c21c8c555185a15144fd902f13fd08ae312848507e907ae3d8879880ef006c16587f100623e641c881e9035a024403b41e983d208ac0f547f1872611ec1fa41cb8c4a072a3f5c13b1bfd051e662862d197d028e3a682db028e028a3f4c2c90eb2229c3ed8af31f011cf6646849a8b3b19bc4f242b789d633542ce82b687370e6c38a467581ee451a150c15b1741028e4a1903501461cf20a3c3471e2e) (ReplayFast.packedGroup 6 0x3a24706408f9d4e34b4047830f2025151604b89df186e42945b2453997e2365c3c4407b9c1601ec38744f5987e3f7404b85a1152d13ce163834700f6285400582a689e3088445c8ab31a8a1e42276c6870e922eba26fc2750ed50eb62f385eb0ba60eb2007c00f0c85135e1e090b2898b021c61b43918aae0e420a1c1432375130e3a48a8885ff0bfc68041f7856a1b74461877f11722acc01183111a8a01b40fb827304ea2c0c536838501fe1d941b387d304ce06321d0c6690da61b54139827516de0e842f244bd93be06ec1068a3f08d112e61028c2a893f19a445b8a5d117e2224320866915320e9c5738f1b0bd511e61d387951d4a11e2086c2c7152a45c474140dd88d2043417c400f8416081406e8041080a3b8c00744858cae27da16ecddf0f2a0b7203bc4e90c4a01da236cce50ec10bc617882f9064a002a22fc25304ae24e4178810d0559106e35d822108461da2205c42709590f7e29b82b517950f6636f88b70df22a6c5f189f687a31924322918d08ba3ce20bbcaef1ace28c401c889d0d02181c1d385e90f4205dc3b68b7d14a22d2a1dec60717310e6e33389e486ef433c50d43098612190a1aac7c110950d065f4868d1512047c22f8fdc8617088c77d41a793b6230c3bf88bf111222e45598601050e37ec1398c69034e179a112c6b5027604961af812506cd081e4918c3f12cd070e0ae836682f70b0c69e41718d3e326a03bc077251a01020b7c8c110f622dc52e8b5081ab38dc46487f50df21cb419d831310261f04283884b19d609d406a415f841a311c64084aa82af010c0328061136a09ec3868497010a055c251894282af05c446d83d91949021624a8065806e25b202bcced1b9a1e5201bc05703ca00dc042815700ca015c0e184d70e1a12a40308539136a05ec46788c9109e1f9452e8959135e23d44388f4b00d2057c78489ab1b9a33b45b787b082bf26bc4ac8b1912220af40098f41109a05bc0af417b8a4a00dc042815700ca015c0e1870d0952018429c8e8124320bec5428d7313bd015e4bf80370592019403089b50952015c19882a7010e05ec4c7851122e505ee0328061136a3aac0bd885880af019403089b500ae263c74f817b11b5015e01b808500ca12a408485110b52010c01082c900c2074402b84f1018907460c88a01037637ca0bdc03714ca232c25e415782ae019401b875915e6302c45384a902f6135c3f482c90ffa28ec348805282f700dc25c806482af00dc03287590b4e00ec01f8065006e1d645798c0b09520b24806809f00a504b63228fcb0d9503160b08093018904862308fa4806f019403089b50e1a0484096815700ca1d6404284a9006d055e0328061136a12a40ab817b0a2204120bdc98f0a4a048438684a900ca018429c892b09520c2c10388ce82af04840328061136a12a438685a9025b263c47a892b0a4a01ac0ab887082430214254806500c226d4278923d0eb226bc0e181210b52144c4c7895912fe2ba44d54121810a019491e8759038601844da8121020900de08485111472185426b80430d0a364c65380371aae3f0c51240c38af629743fa8a9b1026141c3e080d4810b019457d806500c202144a189b5018605ec096806481870194254870d00c213b4061892a82af2b3471b408580ca018438684a9010a2bec27680c30243019403089b5095214444c785250e1a14e423e88c914ba1fd44bf857b1dca010c281865f17a1030e54f8072810b0194804806509da310438b870d095201940618511131e14941e480610a7226d42d7892b135e38dc4648a5d11a22f3c4888267010a26ac923833b067218146e687950d76195c6f140c389da018454f900900e5024646a877f10bd01be2db882308ce2db425d406580de019406180910e7202dc021409180ca024403781570e9a030c09082cf0202116c7d1415780de0194764804282431ee416787351a4232fc2f790a68187019404882cf00de030c3508fdd0201030e032806f02423f74562806f02422844032809120ba1ee40f58011131e1bf44ce852f0556030c46788c911a6213c3fa887b0a060fdc048806f133a01943dc81eb0a5e0d3c7ee82cf002212a42428021095e16e42db805f029a119c05e87c9094e0ef402d41218e8a01ba048c06500de0244267806f00ca3964048410b88da0b242cd8a8d14fa37ca07bc6971b6e03ce2e089de818700444c786fd24310246032806f0022263c4ce852f01223a0417d85ed018613d45a9810b1dba3e5c60a40c380de0244008898f223e3a02048c99d0a5e234c43d81eb139101964ce852f012207ac0618065119e234c43d80a38b72208c60088f480cb019405186e900de02440618011131e1bf44ce852f24323a0407982fb021503ce0088e8114e60bec1a386c11429028e07982cd059201bc04880c300222674297870d044a028c43340f380de03cc1a68091018612a403284f714e21bbc31082251f021ff433685d881e7024406184a900ca13dc53886ef0c42130c11240c380ca01bc27980c301e600442a28313124103ce048806509e6030c4a980a103d601bc008898f0dfa267429784a90e1a3a045d088cf1192213c42d8d290fea12b425f8d7d0a06106c091808d0bf21eba061c06509e602440f5806f133a14bc079920510b2232c06140f3812207ac037899d0a5e381c05191f48187)) (q (ReplayFast.packedGroup 6 0x2af485180dd1519013e46e88e110b621ec74d8822803f17b438680b5133a25b4027801f0d7e01e438680b50732131c02a8511131e146c02e8059136a327c39489ab157e25fc26e892a80bb007c027870d016a144402e80830e8e0d1c39f806f02863482041c1e7136901be3a38dea80bb1444253401f8a22013c38680b500aa01e400f898f00ba020c25380cf01ca1d4c0378b09136a327c4d7801d133a25b428d83831abe19a42d5406f803e015400e870d016a144403c898f06620d1c4da8c9f0e061cb446e88e1109e21ec505811d12da2674037851b1045047633489ae81cb1c3405a805500f2007c288898f01ca0cc41a3811d136a25fc6088af1010e43847888669059e0d72072c0790e1a02d402a8511161226d464f80e502d20a94167814b135d05a600f8e39037d052e334835c81cb263c38185f90e51033e288804f094e020c02e870d016a01e400f865f01ca06fc067811d055a0a9416784f707fe016c8c68fea823b1c3405a851106620d1c4da8c9f0bf21cc2067c01f0a22013c253808301ca06fc02e8753003a033c1a28c2f0082115c1f983ef06f6016c58d8e1b1e2103961a1845e819f0ab4288845f003e01743a9801d0106013c03c8ec5227a0bcc06789fb00b6132c1bd838f1c1e46343748dea81070174288804f0e1a02d402a898f094e020c0a389b5193e1694381811d1b5e039432f814b010e2c4c66b897d0bca259a0a5c70d016a0174288804f094e020c0a385a5136a04746d780e50d32007c00e8079054e0ab42f983f10dd21c6438d89fb086610d480240e59f9217d43fd83b501ca016c179814b064a05aa0a3c6970849047638680b50a2201e44c78721193e25fc04c85d70dae267204cc70310ee21cc42d8a5d18ca283c394408380ba0d14243839680bb013c04c805d01060b3c08e83450686010434c8386823b0a9438d85ef0611020e027809900ba1c3405a861b0a22263c27b897f0de2020c76489b50e061c6c184865f0bde3adc58940b986fe17c450140838a221c3405a898f06620d141a18347053a01044da8c9f0d323a7c5ea85fc80bb007c30d80210a22129c38680b500aa01e44c787470dce1b944da8c9f0b4a1c0c05c82a9054e17bc2f88331068a2aec7f182e912fe020c0b48e9f11b6201c02e8c73006101760168325092611941fb83810a06017428c811c8173016c1c080870e0625fc5ec8b12813301e400f85ff0a22013c38680b500aa263c25380b91e220b3c37387190a3238ac198834506860d1c02089b5193e1c0c88988dd11b62384471884f10b6201c43d8a0b0a0e208c63283a9013226ba05cc511009e129c03c801f0c5a1c3405a805b06fe0dec05c80cf059e1bac83686e71fd60fb438c803d091d02e6288804f094e016c03c801f068a02e40a38fea819f007c28882f1054a082c0df40b98a22263c3a389b50e06013c38680b5193e129c02d8369010e01e400f85ff06620d141a191130082237446d88e3135e216c40380b90132175c28340998cd210e419887030c662af40f782eb01322d3c28140b9a3ba267a04cc8871222099c6df841d0802210440e8007019e27940d1879a809f1c3405a805500f2007c288898f06261c5c04c84c70732439402c89b5133a15ac4ef816d12da146c39488dd11b6238c3d188070efe26bc2838503009e24ac4d68911233a0ac432889c307f1026618987170a2201e412389df041a323485186ab08be2d2435640818a3625b200fc2cd0b9617b4386807900aa02d40408719051a1b9404c8c4322d6007c38e83231dc207b204cc5ed01723d242fd8ec5010e1c3405a80810b3614445a485c10e320a34372896d00aa01e42e582cd131e18041988f7518ea0bcc13781ed13f60f941f482a31ebe010420380988c0326d4381911318222374470897d014721ec05145fb8bda02e438680b501022d2428885c10e320a34372805500f2172c16682a7068a27bc151c71d064627ec77081ed08f610141f28f5e817317b438680b50102166c5a48511193e170438c828d0dca26d402a80790b960b3427b85fb0172421c1518c7504de07b2146c5ed0e1a02d4040859b169225b428889b500f2263c6208313193e17ec0438601051a268a300c98f13561afc28d8703157e19a458989528bf7263c38182cd054e0cc488985f991ba216c902431380aa029a0dccdcd1025035637e8313166206e45d088c90cf6056452e80d506ae1cb22f6c0651365170638680b5133a25b44da898f0ad601e43868399016a1c0c28d872911ba238443d89af17162564051c9b50a3615ac1668f490c4e2e3c05141e7806e26cc03c839900aa02d44c784a90e06079c6d7861b0e2e327c2e082cd176a021c5898cd712fa179649285cf0eed170601b89b300f20e6405a801d133a0e0e4bf806f8a363b9446e88e1109e216c43d84ad070601ba0f3c0371366015405a81e70f7224ac47a8caf006e02d425485d7006e02d43bb899c83cf00dc4d980790732015405a898f0e06327c4bf8ee5133a26bc28d81e68b53044c38680b500b2327c03c84c7136a2f7c2d4849b0e3a0bec471877f03060bac15282cd059e217a2d4c3910935169e8ce86ba80b301e43a3805888bb1924322845d08d1168e6cb85b90f12040c18882888b43099c3008c6906ce04940ac8c950fd515767ca8df48ab30aa444f8f108aaf) (q (ReplayFast.packedGroup 6 0x322c02041bd92de32c46e440d982b21b3a04cc0d9013104162a8849a81b303bc4da8073186a263c2b58f4900c2002c4a181d903be041403c80d91365041607789b50ad6002c4a187050bf223ca04cc9b500e601840058099186a327c08282b7094e30ec68292391be50416030800b128626cc08280d98b623f1a04cc00b00c20762039c0730f72026403980d900f20e6424a81bd03da1d1c04c807301b2079c32f8079073228d424a81bd03da1b94373849d131e03bc0058943136a1c142b5896d0a36033c43b8875109e201c257850300be0fdc14c82110c95079e32f8079073228d441085f701d607ea085c9b501de263c2b580610016250c64988e110f6042c28d8cfb11e1042e085897281b303640dec6bf0131036603987b901b1042e4a88d17121103ee089896d12b2263c28d871081b306f4039809917ea07bc089898f01b203ec0f3810b1369079e03980ef0e42079a07dc113131e01e4077800b12861d1c4da83370ad61cc446b80fa81b301cc16980d883df01cc04c8bf5037a03bc0058943093a263c0f68747136a15ac4b6851b019e21cc52e8b2683db01cc24e898f01de41640f3c3b112d906f624a807281f72c644ac84730b4d035e2698ab880e701cc4bf409980e625fc04c806101ae18740108a6301f6125408540fb8f6e035c30e8061094a26ca06bd12d0f6e0184164918b14f6042c3ae409997ea26cc01b807312ce0b24432407381de0184005894303ce035c4c78099136616c401b87b712e60c0c3ff88d311aa21ec3bf8b7512a2218c03980fb1cd1026603c89af03ce06f406b898f01de002c4a181ef0c36026447682c923161d1c4da83dd129a242204cc1ef0c36035c4c780ef0a3606f40d088f516fe462c04c81ec83df12dc0f38061037a01e406b898f01de068427b8f0912da146c067887710fe213c3bf84af00be01841a4885e837b06f425081e700c2218c03c89af01ae263c07781a10016250c0f781d110e629745b4826f016e26d20f7c1bd094201e44d7886303ce035c4c780ef00c2002c4a1814d04de07bc05b87ac84df0e644b6824f92b2091e28d88a5122107be0de8aff0942079c03084b710c601e44d782d501ae263c07781a10016250c38c80b70a3226d44db8ca51822461c46e8087109e285c29f41d18b7616e428d9186837b1d1c4da81e7096e218c16a80790016250c06b898f0e16129c2cd802103a20e647728b1311ba021c42d8a3b151a31940de858d06a20e7490e86e5085907462cd82d5001621bc285838119d236041938b5281af079c25b800b00220b242c888630bda044c903859b1342074401086e5243a0f82039c1e70f6e0b2425b806101ae01cc3ae8c5a83cf002c16b81e683db1d1c4da41e7896e1d3a0b4c61508a9057e437848b1e21055e51d868f100103ee166857305561cd407d414b802202d20a1c00b222104161e284eb00c2002c05d807d126e00847c790070e5d03be030899c81bb26ac008806101ba242c492895311de056c07789850d72314c2f140ef80220184005894300f226cc4e081eb1afd037600589430022263c385856701ba03bc1d38105135e239c03c83b913650416008898f02b61e0435940ef8ace002c4a1870b12be2484475807905fa056c82d89b281bb00444c785670016250c38580dd13660c0c28f8bad054223aa06ec011131e1d1c4ac8567196e2eb205ac74700c2002c550409b85921d1c3304085806e12dc030800b128625ac484810912a2318c30587ff119e234c46a87bb106621ec3bf809b11da0af40099001218602aa032c079010a26ca030c06100ca02d2030c0dd0fb6002c4a18061136a02d406e8ba902ae0cdc49687591d9e248424b8495131e24941d38af081bb372c24b800b128601844da84e301de0374784920d131e0cdc74f88dd10b625647ac89aa81df26bc07784950016250c05a8061136a125c4c7897f06060cdc74f88e30efe3d3a077c0ef1222002c03089b509c60abc379862d057a041416b88f481df138c05a870d001603bc0a18911057a23d449b812700fa401c11787c70969050e05a8061136a050c432800b128626bc18183371222099c4d5835f248e47020a1c2c901df0184005924c81bb02d40ab892a819f16dc2dc84730add020e469887b003f25fc5ba89588017007c24b800a80b3044c0eb400b803e126c02c800b068e018400f839103ae311c106855e80b3002c1a38b4901060164646820d13f24314546815e8107002c5a481d68017007c005849a80b3126c00f400b8106007c02c89b3072201e44c7800b01de0e6424a80dd019e1c6206ec01f00b226cc00580ef010601e430d8c1f145e0d0c12780dd2345033e4bf89b50e061bdc3738dd90551002e041801f00b226cc03c80b5131e26d4381800b092a41ac1668c9f054a1a5407290a3078a23742ff8887091a43fc4da400b80b202d44da898f133a15ac0054055a4063a8438e400b810601644d980cf00160154488411d833a480a005c32505da002c15640e59a5e2f7a02ac08300b226cc02a80e50cfa3a8490140e580b226cc02a8079131e26d43818bdf11c61dfc06782fb01ca0be4198892b056234244d740e5803e12542d440cf803e0e4438e408380b226cc03c80b5003e067c0dd8183035a36c41e8806fa1d2017635989ab0c0a244202cc0430e1a007c251801f0fb2) (ReplayFast.packedGroup 6 0x3ae402e8d97075212fc0448d771a222a9a02cc05900df002c4a18061009e04a202cc053009e03bc030800b128600444c780591b5e33043a389b3238a147c048889a80b3002c4a18011131e014c02780ef00b233544d787471366147c041889a80b31bdc027806109362c1c34a86e7016e075c38c81ab185a46bc0c2405380a60164037874d0c2a419468c8c2502d101be0058943009e018409489b500f226cc01b800b12861bfc02780ef00de248c019833711b6362c698406f80b20196027819a80b301e4029805900ca01844da804f001626cc4a186ff01de204483584d303d601bc4968921187a2492037c00b128600cc463406580c20164027814280b3014c832874d00ca134c78c805880cb1d34029906517fa188c0328059809e03bc66a80dc80a701e42f6404f81de0184005894300e6014c16a804f00f231444d98059006e04242d8896f12a21ffc4c788cf10b63aec0328966809f014c039807f009e1e740bc404f80a601cc03f8f4915fa013c26380ef00c2002c084898f12da00dc4d98747136a15ac0ec806f17be067c46e8a3b10b6021c677897e80ff01cc07780590212263c04089af01de2564027805900e604244c790cb0732002c4a1807f136a15ac59388e110f603ea03fc07300b204244c78053135e03bc030874713562e4c0de8a6712fd0166029806101760b94010405380fe1254027808505be01842eb896d01de0164027808505be263c0398053013615b42b482d300fe02641cc803713661d1c7198b670de20bbc01885ff082e26bc4ac88f5177621dc43c884f179e12bc0348f42813701cc029807f010a026402790cb0e8e32dc077804f00a602141cc805900e60b4c03f809905be432c3a38b670bfe1bc471982ef0062105c4c784c70016250c4ac89af08e62e2c43a8879100e2f3c28385031b361aec4d680d107f63ba204cc495019d021603f805900e60184005894300f23f6c40685c9136626d41b28109006e33347e3407f809e0784027807300fe002c26389b5010a43ac470887b11ba216c029806105be263c4ac897f1eb20462042c06103d501fe02c804f1fb6432c02c806100a60b4c3a386f120c213da02cc04f03ae013c089807900e60184005807f0e8e26d44c8804f0226263c03f874700b2014c03980791ff2021203fc05300e601e41134059809e01e41cc811300a601cc0308059157213dc04d810a80b301e43a3810a80a7014c03989aa80a701cc02790e5098e03bc005894300b2263c03f84a9006e146c4d9807907320b2404c855900ba014c0b6889f1be61a54198814501360d444da82330ad623cc39988db04f22fbc40385070a0603441b8844313cd02661648037136601e44c780ef009e131c0398061001629c46218747193e26d447988dd0146238202cc04f00b101fe027807f12da139c55c8ad70bfe18848c78085809e0e64164807321ca131c077800b136a15ac47988dd110e179c0cf8a3b1be6051424a809f02bd01fe906896c809f002c4a1807300fe04244c7870b013203bc030804f022e01e44d985b1006e04144b788ed010a0c0c0ad8fdb174215ac4da4117809e0b24005894300e601fc084898f0e1602640778061019e045c0ab8747136600dc90c88ed12e6461c469887b1771055e3788c0909ed045e28c8b490b61033e084898f01de01840058943136a033c2b5870b0a3623b44b9833702b6150c0e840cf81de04244c789b50ad6002c4a1870b11e6033c470404f8592002c4a1807300fe04244c7870b013203bc030811700f2055c0db8a710e8e26d464f88f3009e021c5348eeb032e355c1e8404f91ba216c75585cf009d06de08484a70bb1055e04c807f00e60424164811700f2002c621809b0ab202742be8052822f01840058943136616c401b83030ffe23543bf810518862e3c3108e68820b018401b800b12861ffc469887b01de23b40ad81eb0b7101fe04c8073001601fc90684e7092a0b2455c8ad702be188434a8183036e19143d58a8d013e46343a3811680ff1254005894300fe41843a389b50e0a01e404c807300c236c447988e110f60464077807300fe026403c90610e8e002c4a189b50e0a01846d886bf12b2035e47988dd11c2379c43d843080ff035c04c8073001601fc08282c902be055c0bf87f2829303bc28f8bad135d04164d980ef0022263c28f806103d6002c4a186ff00e63f6c082407f9366018406b81eb00fe002c4a186ff013201cc07789b50292302c4bf88f312b2238443d89af118a046206bc0d700ff018403f875d00ca002c4a189b3060601fc4da806103d6077c46d88cb01de29541ed41df801646420a4c073136a002c4a1809901de30d44c78b69136603bc4c78073136a002c4a1806103d61f84471877f11c221ec46e885b0a3e208c75d89071b0a23aa03fc2c90e9a01cc03f81df09a605220efc6f3057218b20a4c74d0022263c04c89b300c207ac077851f0016250c37f921911a6033e43d80cf135d041690c88cf11a6216c43d80cf104626e459b895e80ff0a6403f8b528097012c4fc407f80fe00440059123065a126411484ab2251026603082d50132052405d807d1b061d1c0bc8105004105e603e84eb05aa247c03080bb00160f9c70a8299200e12d20a4c0990bda1d1c0308b9300e605e40a48b0907c227e20bcc7470e8105260bc81490e76))))) (q (q (q (ReplayFast.packedGroup 6 0x167c037801f00ba00dc03b8079115e006203cc99d12fe159c45d88f480ef002c02289a5139e1b0c64e82e511fa01dc0ad8c8d174244a41628f6e806f002c01b89b080cb0c5c0ac8ba0806f004401b88af136500de4d99029008a00444c78a8105f6049c01b8c8d2252157414d4037a0521b6c45c88cb1106019403c401f806e007a040c99d24ba16f200fc053003e01bc2cf8011092a16c44d99149119e2a8c5c2807f81ea23d201bc01f0d0e284401b8c9a803f1a1c00f803f0076218203cc045205222ec8ff88ff0b0623a2039c00b136629cc4678aa3136201868148c82803f007c64d86870e8a3f7434389df157a190c10184510ef9007e005868719361d14198805d00de167c008862f13be32343228edd030612542d88061012e0a7c7c0801e80c300443a28fdd092a16c42ff8331008a263c54b82a9003e0abc4b4807314da1b6c02f88c305361dfc17d8a81140a0d8202ec68700c23b2c02e8c9b14210176005868700c2323400780e107ee01bc2cf80450022285417d8079139e327402e8bc50e2901e603f806f00f226ca03fc00b00c23b2c3438c8d01c201bc2cf8011189a2c5430b8c8501e20ed450e83791fe620c43a28c7f190210ac2668ad1027a07540e9849b045613e42858c5680f3167c3438061191a003c070806f008a00444b085ff142a0bec4578a8080c303841fb86870c8a01bc2cf8011131e01e46ab8183005e3fcc65385ff13be01fc36d88b91196126c2d8806100ca28da03fc00b0022273c4a58c9d00ba2f143ff407980160384037859f162a35c46c9837d08b217fc1e189b113661b6c45c88cb002212542d8914880ef002c02289cf1296327447e86c306060a82039c00b134a273c4a581c511f901be5ae87490e3201bc276868702360cac114864480df1d24343871b0e32382c217864280cf1894944406591061ffc65a4061808a00444c785b10db622e4403850280bb002c008898f0d8601144e78c9d0a05014e00589b0808b01144c786fd1365003e007864480a3002c764846d1b6d011600889b30df226d201bc20b0686440200cc00b139e070435888ff05822624008898f006e269c5028a370dbe22ec45b88c11186148428e851b15de1ef443d877f1d6a12fc6148eb90b7602241ce8051137a2cdc1d48dd508ee1f74422884710921e543b287a70f0e17540d281f102fa0064139804480a31a3408f4037801600444c78721139e1ac447f82c10b5e019c3a885b5006e16644de89c500a21894244805d00a6309c839405d8ea2413202cc01b0c4a0b2c008848909de339406285cd0b8a0fd408a843500ee1582029c05318263aa47ee405391fe0b042cc89c50022118c4c787210fce01464c485d112c647bc30386e1117e22dc4448aef077a06bc75a8176806f1a3405f401f9286263c00f9295006d013e15a81dc806f002c4d288fd1266273c15981c4803f22e446188cb0efe29cc93691e88017013c030800b1286007c02984db188204a402884a900b2042401b89b3009e02d2029c053003d016600f804f0e2e029a029c04f014d01464b68495003f007c4b68059135625fc01b89b3003e0164084898f01de014c4d7800b1286014402781a100ba02d44da405d94ce146c38584dd1949016600f896d00b2019402e8053135e00dc4d980ef00c200444c78747016e12841cc824f12fd019602c801f00c213dc2898061006e26cc029804f01de002c4a1806f0022263c3a380b70a360fac1cc897f048e090a02cc059131e004402ec59b00dd016627e800b1286014400f80ef00c236bc02c85190a3616c42e788ed05fa01745a489b480b3007c0308daf09fa186c028805301de002c4a1805912e6259c65888ed05fa056c02e85b9136a21fc224924280b336bc00f81051366018427e800b12861c2c0288271009e03bc02c8747136a327c71e8337103e1cb202ccdaf003e002c4a1861b00a2013c538845300b209c4477806b05fa0c1202cc00b009e03bc02983eb020a26cc07781a10016250c027845300a61ddc2988059102e21dc37d8ac719be2dcc4da8333028e325432888f880b309c473b4051803e013c49180371366052c030804f0a66249400f892301de002c4a189b5194a04a446e88e110b621ec677808700a224b40848d53131e3d2428d8b7680a30b345da401f80a6013c077806100a241ac0328059003e249449885331242180c2398073136a357c264407381de013c029893108e6249403085330022263c0a485631366056c3a38e3111cd007e029801f135d0176382833719e9007e005894300b2014483580ef003e26d424b898f1942329446e885b12fe3aec4ac401f80a20174718906b01de002c4a18011131e1d1c4d9851f006621d400f405d80b2014483580ef00ba01cc4bf895908e649742b1407380220184665405d80b20144032906b07b6002c4a189b50e0a014c077856b01ae0f54475405980a201944d5405180b2014466a806f0022263c3a389ab136601840f58053135e03bc28f800b12861ffc46487f5119e1c2c6cd850701a6017413887a30ba617543b586570cb21e3202ec04f12550146027892b01de25fc0d0805d00a2244202ec05301de002c4a189b5194a33cc37d405192fe01640298011131e23d44d780ef0016250c17e81a102b6340402880ad102e205440c87e510b600cc43d89ab147a) (ReplayFast.packedGroup 6 0xd3484187450aca077c02991ff006e1b8c46088c310f61dfc943871d0a32060200ad0cb18124a2c2c9806e801302e4048892b0012432c4d98c09002a03d461f8b8d020a1cdc07540158012326c0228037060200545088943092a0122025c52517b5012602988f512da0c0c0ff40158012432c6048045006e0c0434e89f90e6e3acc04e82a7092a0abc16281bf0ffa00340c18649037a00b435282fb00a61e4c4b640098602002400a86a90872012c0578495006e014c36d88b9118221ec45f888914ca25b487289af135a26ac4ce88f50ca2193c5cd88ab0a3614042578bcd00d201241b591268097014c01b8b8d033e012c36d40158012014c64d80370e8a3f7400a8097171a2a5c0cf8af9009722fc44489af135a27d44d540159936002400a804b065212544ef82370edd012e8d4819313bd00563a28fdd08722844031833100a600dc25b8301008e007400a8495076e1b6c0ed88c108ca21ec233847b1e6e1464040401592b200dc36c88bf11822f3c41a887b00960e344d580151339012e36c88c30efe230443d87bd23fe252448b88fb1346004c05586551b76430a004c49512ee302418080e10d3a27e439b8eb307c2027415382c50ffa06fc086800d030619240de802d02d6002402540e199361d145088fdd157a277c3218edd0406101401891551e6d02e600c81e903ad024649580b901c23f741a68119135e02dc4d6892b017203847ee86a11c8e0d3408c8439060202440778ac1014e2564043899d01e6135c4bf40f388e6159c74d885d10b62f3c43b8138812324ac05c80e100a63f743508e47069a046419885dd060224444ce82bf155623d4079862905f6049c4b681c5012104e62dd815303e104660e9874902322bac13640e1817203dc070805281ef1d2c09c40e19256038405c80b701ee07240dd82a522f601d47f4871d15aa0a441098184839302e4495849b01ef038407b409181220c0207bd08f0bba0c040e284c312da02462e1896d00161b6c460887b116e2bbc45c880714ca0244257805f10de0b1c07b897f133a159c0fa84bf1d722dd45828b731dce054c04640f7930a268c0fa88fa80b71a5402d82a881c3133c6f68fe9212a010205cc1d7016f24ac34b8645016e3f241a68d95041202e205bc697003207dc0158baf068e003c54a806e80571a5c32280e100320c0405b806f01ee0e040158fdd24de06f40e4917a80571a5c32280e108b642142028c311ffa3cdc24d802b0ab507de34b864501c200640fb908d19ca01440208a1108b230c47fe8edd0bfa08a414e829483ff0b043c941fd80a647fc31441fba3da01420fbc6970e9644da046c43d075e20a4416881d0f6a02346ba85070a0a1c1c20c840083e31944327815903fe1da41cd41ef8c1a1b8c460887b15c6054c3bc851908e61a8c1808d0d11861dfc45b8aef117e2f3c3908eb907463d0c34182451e5507b61ce8b6483d700640eb41e98e9218dc41740d98a4a0cba00ac4731bfe1aec13081eb074a07a42b687990f0a07b406c815b084e00520f6c5bd1eca148477441eb88e61aec130821d1bfe0f4c1e7842719a22b8c2de856d0ad214844fb41e988e616ec68680d883cf185c4f441e388461aea0f0c0190085077e5c68255187d055e2b3815683bb180c1d040658a6a01920eccfff2205075630681f6801f323400741d38e920d020e8c4fd0b59002627e8008839713f456741c589fa129a0dec4fd082106e627e8414836f44ac4c741b38a92263a071c0e3131d03a6074898e8363143c4c741ab8a8e263a0d2c58f131d06862c5898e833715044c74197881a263a0bec40f131d05ee204898e82f31c34022871482ef1c340228b3082d31ac401b415f8e062c8a0abc51b03c500d6292803482971c0c409414987920bd20a3cfff21d5050e28f81b0827b1c0c0dc41198e920dda02bc70300ad045e12c87aa822b49e40294011802213ca089c41f1495042e309817a82130b0c58b40f7899e03da082c2c70b1103ee3818cec81e30b1c0e5407b858e01ea077c61f087d039e16281b281bb13842a540d787921432031c74b00c5034e41e8044819f006c27780c5036a006c06740bf8036187c05f40d18a2e263a067c61f017e45a451540bf836a0b840f48e9118710166312928d0ea2016205dc7050e5902d60ad82c11d5a16ea005c00b089d02b6005864c814f002c10f40a3801607f204dc00b01cd026600584208123002c8a140858016436a03cc00b05b101de005875e80e7002c3ad406f80161d8202ec00b0c61011e005862a806f002c4ea401f83f22edc3ca4019801618cc2cf806f003e00644d880110b6201144c786b1136625b44ce8ccb150e22ec31a8875117216e42db86df06b61c5446788c9008e213c3fa87a5095a140c41c928506da349a00cc4990016007c02e806f0b3e1a1c0088037003201dc4e78c9d00e632345238347037e42da03bc045010602444d988b9119611f200cc0370022263c2cf806f003e01dc04c8019010a01e204cc00b008a26944e786c323a223f464e82a080ef002c4d880370b3e01bc04188b715de01dc048c9b3010b00444574083841e1b7a03bc0370022263c2cf806f00ba007c4d5868700ee189400d84e91c1e190c1c9841108a248fa03bc04513662a1c49289291d76248201bc59f00de017400f8687006e0b94008898f0d0e)) (q (ReplayFast.packedGroup 6 0x1b7c09488b714ba2bbc39684bf066206b475b40b187b61c0c24d816d041e372c36f88b9116e201c52e8aef15362edc39687291a4a319425f89e50f32000c3b3882b009a0ebc2f0880a8007000c1b8812a813f26d4029803d092a126c1ed87030042083c36f88b714ba372c577899d18ca0e7412a865f16ca08da030c56b1339016e0bd903c80ab06dc074902c807b15345458d43092a014c010849b07b600f42a68dcb00aa016c4da84e117f615ec04f80b1006e23cc46e8aa30dba0184157801b1eea03142c6811722d902c62bd81bb01ba02fc6548c8317c222dc32f8a5d0bfa17dc74f83d7018d027e2bd8bfb0161016e02a8dcb0042126c1ed809f0dbe22dc52e8aef0169015601e805b136a372c010849b07b613842a687030af60394697820d11ba2a8c02a806100360b2c0628fb708dd015601081bb00aa02fe16580be81cb15ec38184e1016302c401b9167041e2f82058c0b111ba2a8c06e86dd19060abc05f40dd8bfe002c1658a1e816306ec0588ee5096a197c5b283d70bed016e6e5849b07b600f401089b5013e1b7c45b8a5d0e0615ec697809f00b600dc8dc409f855e076c654405b801a06ec02d80790c3e03ac01d8343013d031e198878a807b014c05383db0936372c36d88b714ba2bbc01e80b4816315ec3818bdf01623a7a05ed16716163b944bf40b5936a2fec05a8c650af6197c1ce8b6511e502d65fd8ee50e560cdc49e407581ba3a7c3818a61130100f61ed849b1b9626d474f87030af63aac19884c501c900860ff805300ea382c19383290aaa00f403e82031dea008485c80af126e0b1c05a808712fe029c37188b715de0c0474d899c816b0a9c154834f1ec2059c0e780bc804307fc0298075007a3bd401086df116e2bbc52e82c706420f6c05a8331018e090c669898b194a24f2063c9a9066e250205ac8b714ba089c4da402180ea382c2aa803d1dea080c03e832105f607fc27282e507b6126c25a8a8f004236f449b82c702fe360406382a5136a0534198881b045100f613d803d001201d401e80af21720bec02981ff016a055437188c30efe051c42f4155801603bc01b4147858a07da05ac075007a02bc85c82fb00a607fc05386e311861dfc42f82c5043d00f61ed803d00ea382c0b284950792105c19082fb00a607fc36f88b9116e23044618155100e2974577887b0efe09e405a863320c2091c03b894f131626a435883331fee090c0ad8c29189216ea05aca5d092a26d47ff8255028e0cdc114865f0e4e185c05a894082cb12540b241b9a2e626d20b2c03d00ea382c20b832105f6014c0ff849b02da0f6c36f81650c6622dc5778a5d1172201c0aa82790372091e3818255066e09642258c651279059645b8aef14ba05b40aa827902ca06e64a78965131626a419985671d723a6c1cf83a3011505961988fff04aa051c19b8727186e2b0c49e4155916e230c52e877f04f2089c8508360807b01d4705855502aa12541c984e1007a126c25a849922fe0a4c02d81bb03060f420aad17f00ea382c20b832100a607fc24a815507b6091c31980a70dc622dc52e81b904f21b8c45c8807116e0594137427991de23a46fb890084df2bbc4da825986760ce419b89e5127a2074755808902bd06e64e683371291055603a8e0b014e105c17d805303fe1b8c45b88c314ba1dfc1ed80dd02aa05940a7c35f029e0d820aac8ef1d3e24020a7c14f02a9059637188b715de097c4b2898b074615e425d40dd939a3a7c4c2403d9c16155419483930906126c1ed800d086e06e422d803d02ca0372123c0a7048d095e618874284ab3b94394856b12f9080610089ff09fe072a129c703044e15ec727424f92fa090c4114147828e46b411342478dc622dc52e8229136901d603a871c8487159c2b5898a846f25644bf8ebb135508ce4a08281179108a61148983130a08ae79a893c845315ec74f8ca522de3b044a4422794f23a7c4be420380fa080a10fc1db0935084e15f890f121624142b8880884230afc48e420987b6372c15482a5010e0cc460889b484070e4c366401584f600520ffc6c700a507de24a849b05ca076e0d6869483a704cc7a941c983761a520e2c2fb13f60d7c1b0841702ab055477441bd82f619220dbc17d191a06da0bec17d0c85065e338859c830b1a6409c416b8c8605ec0184139832e190a04fc09f186d046e28c84ae8233476491082a6821f1d44828410d87e61184702410583362b52079c5031a5616e2075c1b5194503860fc8a9d13c902e61908f15152a45c414b829b058a3e52055d08f158218640da858d013a043c5d3909f225d02062098b8c80d325fc02183011366267485c882f0e922d6c5ae85671c4625b428c811b1c1622ec70c843311ea012436d85ff0d8a1a4c6908fdd07c1012616388b9116e299457784af097e017c043914b055202f40e787fc802b0244004892b060200dc86580af133a26bc4bf8015009222fc45b88c111122bbc43d8eb91d36159c01b90e5071a26b44d588f51dde194432783ab0a4501260298b5911e9005686580af133a014c01b82c70db600dc8728301117e22dc4448aef1d36021c154819f071a412a004c091017200dc4958009069a077c8418015015e012432f825704a641dc78a82af135e267402988f5128624443718aab117e230c5e7877f05fe37fa024c015015e) (q (ReplayFast.packedGroup 6 0x37e0da89e8802f005c02f80df17f645cc39588dd15461b6c5c28037017b02f400540df802e017c006865f12da25fc92389ab01be237455181050db5037e4d589af128645cc32f811b032e04144d586db11861dfc09180df217a09ac48841238db622e4532814e820b09ac00540e3a4aa05aa00bc01700a5016e0f1813e802f0014319870d135e038c04f810512fe24ac15a86df117222dc5328ab314ba3b9402d80371356048c00b814f0f220c3c1108a74829f109c21484ac82471b7c45f88891dde22dc52e8ed711722acc5328a9b16de27943cc803d234217543b3828b141210a4278410581c6001408288dd1546048c36d4105820a1c0c395833118ea3932071c9af05b6001402f83c90cd219bc33880e312fe24ac4d582b500b61b7c381857b117222dc4ec880714ba03ec74f81338eea000c31d40e381c60012091c5ff006e16fc00540eb8f2e2f22002c9b5000a03ac0299167006e048c8fe894881d7014c002805f135e048c00589ad22e603ac72f41238db622dc52e80c7135903ae46e8aa3170a02f605f88f480e32f2405f88e8800b26d402f80bd096e0f242d780710246439401b916700a624ac15a89af135a1b7445c88b714ba22fc4448bcf0e02100c5f680eb16de26ac19d81c10bce2b642c387990eda22ac002803c82470f242d7868b0016014c64188bf116e2f3c52e89af135a03ae38086630c9e397c5b7919d06761aec22086f480e30c8405e810500e2277a05ec97f136a02f400685af00be014c49582b512da0f244d780530dbe22dc52e88bf179e22e45598a65135a0f8c38086510c9e3b5c54d8b6f13ee27943ca8e431a8a01b43ea8845051e09cc23a8dff031902f602980eb020a26d401b80bc81d7017c0828053136a0c84006811902460cc40758f148247002c381897f0af6437208cc61f0b7d045678a908f01d702e47ca8f6281c70c8456a84b908b9017e02f805280b7066c099805b034a06847f1816b00820c94071916080bf017c4da40e5864212f202fc0e5066e26bc02f812312860cc419d833901d6027c4ac8c7503ca30ac56a8af9116e297445f8889179e22e455980a7022a02744d58145125607540ee838904be015c3c48ee913ca0c3c20d8286813b1a6c34c8119008212cc03c809d1675048e07283371286017c4d780e501d6197c08acc8d13bd03ae0538339066e0cec1988af90246027c4a18959116e22e453288bf01d629744448835156618cc3868c75185625fc78f8ee50072225402d89ab022a127c1d386d51bb6197456a8d031255016e34d8699029e016a075ca5d12fe3b94075414f834a01020a4cde900b903964d7805f01ca25643e888bf116e222452e8bc90e561cc44a186d10e06159409981e5022904fe6eb86ba8267066c075805b8d361a6402080e900b60342072c9af026625643e888b714ba0514072813e828b0afc160807f122104fe4d78197001a017c4b6813312b21f44461877f116e297433489ab096e19c4337865f014e01741df83c1028a250c09f838901be18a40a7807e828b151447a81c508d2082c1068041068a20c209fc5af0b0e4642099c05f135e048e334865f035201764d589750bfa06d402e411b8b0a464208bd08f158205140c840eb9fc603ac0bd89fb00620544071867c81d728a40a840e581f6079202fc05f135903762938be480bf017c4d7805315f226d445b8a5d018f45cc72f405f80a6017c4d640718e3a30ac2a9820080bf26d406389af001a25b402f89590e02029c3e88389116e29744958b710afe01c202fc1e500bd031e4da89af00be256400687d1116e297472f80c5866202d661f80b8813f00344b6407196e2397c099807080bf0034029805f136a3f0402980a70db624ac4da88b714ba26b44ac897f135e25b43278b9f153601c65b781d50ca227da02fc0a7001a1b6c45c88b714ca297456a8c2b033626d4038811b00be313c1988e9f12fd01c64b889731d82259a023c33705fa09c41438ab70ff2097452e8e3f0d9100f613984de801b003402940218666346a006c00d0042027c4958301007a083c038899d128626ac13882fd008e006401b89af0dba286445c88b711862acc577877f167a337c05a8221167a0c0424a8173133a25fc2b38eb91afa1d8c706833319e102d6385901881631d9c3b285a121f901c6010803d041e003404f892b060217740238633133a250c385827105fa12544bf86df0ace22e445b8ab310162bbc59e828902e63ae46be83730ee2176a023c495001a008401e820f013e24ac18084a90dbe22e455988c30efe230443d88b715de3ffc4ce897f128626b42b380b504e22cf417e88d91a260a240b98d7d0eca1e94038815b0fba168a006c0c50162126c24a809f007a031c106800d207600841a38c8d1bea44f44fc869d13f604fc1e3839317f20ab41538fbd035a01e40238ce0818f08347cb40c580a6125401e8021041e1b7c45b8aef1b96027c180903b0936267474d8087018a0c041a382ad0306315417c832515da072a062c20f0dbe22dc57783011d720e7474d8087088a06ec11d40b180a600f404f903b014e0c04010820f1b9625644ce89af0ace0c0436e88c110f622dc5778e9b1d7222fc5e78149016102d60ac8521160902c657181ef0746048c0f8409f936a027c1e48021007a014c1ed87031b62126c1078dcb0162) (ReplayFast.packedGroup 6 0x22e445b8ab30fee2974036892d128a0bf438280eb194901b602e868500da07940a891ab03da02b2017c017000201740028077128a1c1403c82bf0582244c47b807b005e05ec016856521ba17fc286801b01ce32f2016c17b035600b4068902d02820f8203cc6df116e297465281e521dd01de3428643036200b679b802d01c501b63428c770c8604a40bd81b11e6d017602a805d02f62fe40a8405d93f619f40a8404d8a5a2d32013c8070e0e140c01383fd007a1f0a01cc51b0ad61c0c53c813d01f61f040138875117216e41ab86de804f299401c401f94f2146c5c3400180a626d401380010e06007c00b86b1000a00344ce896d135a146c36f86db009a237446d88e1109e201c43d84ad0a0616dc1b683fb079a044a026c51b0e061ca439680fb194a19dc1ab814b0b721f0443b8875109e00e640384af1096141a013c0010e06001400f88b714ba1ca445c880714ca003407d8ca5133a25b44d6851b0cee031c25740018002439400f8005001a25b402e8b85133a1b7c36d8083056a17fc81480d70a1a01b44d6803911ea1c04013897f00f6237447088a3082e06ac427885b0f4621ec56a84bb009a0a0c4a183a904ee32e43b28d87096101b647b80618036039c0a8405d8002007c45b8a5d135a009c4d5400180021b7c36d82af0bfe287c0a84001800a007c042809f135a1c0400b800d116e297465283070e522edc0fc89430662197c33b805d03ca24ac107878f0f66279445b88c110f60a0c57788b9156625fc030910f19de02841ce8bbd023e0004145891103160dba030c8b715de01b4492806111dd01b667784bb010e0e74153811f00f10186460887b0f7a22e4559808f16fd01761908114803f0014030801e80732e1436d88f501ea40a200fc1e50262021200bc053002e00dc0368633000a26d4006870d003e083c36e88b9117e22dc5518a6515662f3c52e899d00ba26bc4b689ab125636b403f8be10e620d645e186d3067601dc23589e5007232546818ee908361f7c18781a680ff1b7445c8a65156636b4461877f117e2f3c2ba857700fe1b4c392821b013a09840f18790813b27940388d2d081501fe2bb8575117229946d688c30efe22dc52e88bf179e1cac6a5807100ef14b42388e4080e327dc774821d061e16ca02ec9b5002e2d7c4d7401f802e00dc036800500ee26d400680bd003e01746b08ba280bb1c6428c80d30db622dc4608a5d10f6355406d401f800a01dc03680bd01a6005c4da800d06ea01c445b8a5d04aa2f2439580c51281005e04e89af010a26d400b801f04d2028c345800a803f00144da8017010a027c4d7807712fe43c47728ed70e521cc405e86d306620ce4107892b0dbe08fc29888b91546021c55982ad036a002c488904f06b1005e042809f135e01b40028077136a197c33780b50db62304461887b0efe036c1078017125601746528943003e01fc132830f06ce151492e401f8ce219bc00f87950e46054c35b8c5c80bb15ac0f240178cbe02d436d88b715de17744bf90f1221e32941ce894300ba3f8c1e4801702d606cc192871e81b71b6c45c88070e32034c05e851903f22da42b5827d018f141c1aa814a816b17fc565800a810b00144ce406d80da014a03fc2830f1214b46d540719346275c4cf406d80da00dc36d8005136a01b48b38037135e01c425b899d013e26b445b8a5d117e22243808bed0ca207e45b78f7f13ca1dd4696882d1c8211cc4d580b5173501c600289b5135e26744d688b714ba3e144bf406d80da0014042807111ba2a8c5c286db00fe002a038c06d135e26d406388b900e1031e00289b51ffe08cc7bf81f916de27943f6807715661fdc063916f128e04fc53c892f017b1c6c38c81ab1c1501c636d8af9170a002c6a88070810b021404ec8dd15461b6c57c8b85017902164da823303b202147c2822a810b1c243f7406d85b6001403b89b5001a29dc107896d133a24ac36f88b7154629740428519100626bc4d686510e022dc43278b6f03f23dfc2b5878f168627dc3e2831100da036c0834085810a001602989b5000a0274091903717f645fc31986b1010622e445b88c315661fdc52e877f01ca03ec0998d4b1b9a27943f68943066e0596495813f84e20bf46878b3c826746c44a2892d20621cac11c90c882470014091809d936a027409f81331256439404188b92422250a0acc5271ad104fe002800d206e04fc099824b1ffe25b40ac86af190622e445b87f714ba26b44a1892b22e62f2417e8271242218f4171415981ea013c36f88b91566250c49588f505fa2cba09fc0050266039481b820f22e629344bf4133a2fe0012091c6850c8a1d5c38c823d0e3503960cd8a8e813b40dc00240178e061b7c2bd8ba5117222dc4ec880714ba2a6c5cf872d16de04ca002c053000a051400b4005800a26d202fc123013a1a6c6f04005800a017c00b81050dba22dc52e89af17f645cc3958a610cbe048c4d540b58c122f3204ec123042e1352002c9b5002e079402f8105001a1b7446087bd116e297445f8889135e12dc1e4870304be03ec5b787990f0a20ac002896d1356491c53083ad0662067c05a82a5055a24ac043809711ea01e403581c11c950016002801703ca1c0c02f81050dba22dc52e80e50246197c7c8809c82470eec11641058bfe00dc00583bb13b9005e4da801700a5)))) (q (q (ReplayFast.packedGroup 6 0x244400d86dd01f222e445f88c31546250c4658ab30ef61dfc00780a90c8a190c88f81771b1e146428f85290662267477c8f670316098c02487cd039a0a3c6de84b5014a0b9a027ca5d005a19e477240498912185c12640458d0a122430b84c0805b005c5778a5d1d3e3b946928e61048a2caa00dc05312da000400d89b31256447c15a8001002e26cc0168c7b06c500b64d7802d0dbe000400b80a7135e26cc45c88b71546232c52e8d8f0cb2195c5e98105153225fa016c001002e26cc54186dd0a6e149445c88b71546232c52e8d8f0cb22f4c54c806c8037014c0008017003626cc86b8a871255006e029896d000207ac000802d0d6224ac4d989b50036143402280710002143436d88b914ca01ac43881e4808b000400b850d1366256436d88b715de297445f888911722acc5328aa3135625fc1d38d631a4a3d2c728804500920ad418c8d40809306bc0244045802e1b6c45c8a651e9622dc5778bc1074e22fc4448ab314fe0aec8c18089070a1d940458789063206ba00dc001003624ac4d986b1008a028415a86df117218d40f24045800226cc47a929300d622e4532804e80370004016892b136a011481485ff091226cc3588063014213bc15a801b026a019c36f83f508b2325c1d988b9163600cc31a801f01a201544a14063a52622e400089b30066250c47a82bb00d629b42928ab302a2007c402818714850116022897f000226cc3588063014201c601781e480c700044d986db1172299447a806b009f39f40f240458002005c1e489b313561b6c53f88b914ca2acc02285d30baa0ad45f18319005227c4412838b0961011600b86db116e2bbc52e8d251356358c0228d4b0093005c8d0827504e61b6c45c8557177a394a022c001002e26cc8d0827504e61b6c45b8aef14ba349445c8033128622fc4448a6514fe26ac6b182bb00d6460c5f18e7d19720dac77781af0bd243444fb819f0eda054410a81c1023900be02486da805b014c4b6892b056a007c016804f008a00bc342861917ba277a030c0170dbe22dc5778a5d1a4a0f62027c92b004e0ad4027801f005a31dc35786e111721a1405086b10c6a0172027c0271256007c00b8c7b009d01760c2817d07862d940a8404f8c2e364c026c1bb02a1012631a88b8808b025430b909b01d900e600c801e805f1abc37088b9005e00044a18033136500be3428c771fc6277c0ce81bb240500b6029896d003e24ac00b804f0dbe22e44658ab318ee009c18d86330d62244447a8a4307be062c77c4027800226ca00fc00103ad005e000804480231c0c12a400d83be1ff45c640078482042a000c05300020c0400b800d041e004436f88b9013e230443d88b7125626744d5851b0a02001c00c882f135a43942b288d9004e22aa003c3010dbe22e4532899d19ee23d428d84ad1006230443d850120de26ac0ac88c30efe22dc57788bf11121dec5e78ab3135e00dc29e8007003e1b4c3858943068e00b44bf8097202a0ab4488919d033e340c2f481c706d6062414280b0805b146c29e84ad0ace3a6c59b8ee7009a2ef46738cb8803f22fc5e78301117229940ac899d1356230443d85010a36200c25689af006e14f400388c30efe222445b802d005e18cc00f40078ba617543b38007027620942138f43071500be1808a6519ee23d428d87211016406413f894318d20d1c40790150c51007e45c8a65133a146c2568159118221ec45b8aef100e25fc00f856715c23b9c80c804d1b6a140a016c037135e299428d84ad135605644d6838d21ca236480b89f5004e109c13f823500e100460068017041e000418085dd013e267436f88b9116e2304532880715de21ec2808011193225fa015ccf91d2e202a00fc8c110f622dc57788b914ca26740ab897e802f014c000800d12560ad460e8017006e1b84000800d125625dc5a0894304e2005c8728fff1c9100562cb8ce51fba420a006c00d00a5004628d84ad095e159c75c8e9b16e607d477383cb0119003613d80010012003400080150032007c4b68005118221ec180899d0a36291c4bf80110ace2c140c0814d00910046000801100550056000801f002a07a413d809100d10046000800d06420d1c00880b8803f02bc000401780c6415c07b400595f2055436d400180a626d4006801f000a00b400b8001041e267436f88b714ba18cc3588b69005e25b200fc053136a017401680010c66005c358800d12da0214381856b0a3600e419b8b69136e437400f88db083e0f34403850306da10ec20089eb08ed00e628d856b0e0600e446e88db11c2213c403887b009a12bc25685030a0e14042db836d107e212a01cc51b0ad61c0c07d8a79176e1ca401c83571656111c079402f8a3615ac38188b702de2974017405d805a005c00086330d62001400686df116e297407d806100ba0212030c8b714ba22e4403870304f625ac2b58a7916d20cc449d8ad5152a146406488bb15c2081c476405d8ad6146c7838b69007100be01c8f06805b014c4da8017000201748b98017000201743198085005e00b404188b9116e2acc3fb8a5d12861c1419e80e10fda0592016c02f0bba021400b800100ee0afc16080790e0a244447a807b005a159486e85ff00c2143203cc05d128501de02e86df116e29744a18705159201b60f2897e805f027c00b800100ba0014017820f0dbe) (q (ReplayFast.packedGroup 6 0x25442bd927e8027009c0218021005a004a01ec147001d00b602c80b6802726d40108013007a029c36e88b911961774319804d116e452429280b5092a00fc4af802d1309004e00c89b5007a013400980450d5e1b7445b86b10c6600842ee804912fd004e00c804d007a125402286af1286004c02589788027013401e80450d5e1b7445c88cb092a250c461877f116e29743588633004217743ff80130a4a1c4c8fd8337194a0d7c2268239165502464a88979005a259a02ec52501890136026830100ba250c4da8303135e45cc314405d860200f4010805d00bf045c007405d830a003c8478ac11f624882026c0210d0a079401e805c808b31dc010403d80b200840488043009a038401e802101b6002c36e88b9116e232c52e914901a2017c022404d8086008406d8943009a0c0c07181b903f9038e01e89ae809b003c0108185058e04047d883510126013415440e1807a00841ed80db00161b7445b8a5d01c226d424a822881c300841ed84950c6600f406d800b0dba22dc2ee803f009f013c4e640db8232003a06bc059012102d64bc893b112625ca01fc943112626d201dc03f00760742036c00f0a9e080c01840458a4a25e449d8df712cd00f6010803d0086011400781b5058a079a01ec06d0042010c30b8b071b2500860138021016a00f418080370dba034e45c88cb01074524292896c8043035c01e8301016a00dc36e88b91196452429585290a32034c06c80db128619643c489ab11ea230c3bf88b715de0c04004897f0606020c51e80210f29036e05a89ae81b3003c272807d024e12d403c837b0729035e06980b5006e1b7445c88cb2292126c1e4803d060214ac29485af01ae26bc32c8769092a036447a89ab0dba22dc57788bf179e25fc4238eb5147a04ec23a85a681b3003c16281da81af003c24d893705ca0b1c7ca817f0cd62af445840d381a6009a004c0590011034e05a803d060200dc06940d5805e25ca069c6dd1172232c068c137229102d605a810f007902d601e80590012003c034c01900d102c627a800e810b0e9c51e8eb50109020e19a8f28807b009c4da89ab22e600f436f9173128622e445b88c30106232c52e877f22923abc79684291df1020e19b808280db096c36f405b9c761e5405a400d801e003449b405984f6003a003c65904ce001c6fe805a80270cfc02c40078dbe23043de88b91196183c32c8013000e03f40bc80ff02060422003c8b714ba02c4009865701a21da445b8a5d117e1dec0cb89e5191201b400340d18dbe23043de858501a100d6520803481a3362405c40cd84be121205ec0bd117102ee2c2833f0175031e186852b2399003e029820f001d031628f896a81870d1476640859696004c0d18dc50bd5011e023865280b3160405d400f801e014a00bcfaf03e628740b880848007005c00140018002016205ec01701b102e600b90dc80cb005c03240b5802e14e2059c01702dd02c600b8a98815f005c06140ad802e19ca054c0010165029600b8d2481470004803409f802e07e204ec0171a95026e00b8a80812b005c5cf408f802e2dba046c0171505022e00b8ba4810b000404d4083802e1e0a03fc01717c101ee000915c80f300048914077802e395a039c017025501c600b8f5080df005c54d406d802e3772031c0171d61015e00b8ab4807b005c5304033802e1caa015c0170a11008e000806e803f0004196401b8002246a007c001002e003c4d9892b1356008c4d7803713b622e445f88c311962acc444877f0cb2006c180865701521e343b987690f9e007c2d7911f044a018c4bf8eef007a2784143802b0432404c13381250385007e00089b3004626bc007801b060226ac4ed88b91196267428f82508037000400b89b3001e26ac01189af13b6196445b8a5d006e006c4da8b6f0cae007c1ed4023800226cc0f080011366010c53580010c66018c4bf80570b5e26cc4da86b1001e26ac495801b09521b7c00b88cb02ee10a40198807156622dc4618aa314ba2bbc3bf8b1f1d622e7c6a589e50f2a207441d88430f96196c0118f67044214ec0ae80cd02bd018e24a801a80af00044d989b5001e26ac495899d00c615ac28f814301a901461a38ef71cd9007e00b86dd116e297402b8789062e1652007c0011366003c495801f223e014436f800113661a5c00c892b0bba006c45c803312863e8c0368495029101460008019135e26cc04c89110dba03e446189430efe42f41988ecb00a101b6000861f0c7e0d2c0fd400f801e26d2031c3db0035003e00d83db0036009c24a800f125625fc36f80170af622e445b88cb14ba02a432c8a990fe2052a007c063001d01ae0c2849080cf0004865400f801e24ac4d780011366019c039806a80cf00044d980431222011403386af01f2250a035c0430d0a191432182490c2e3f448bb812c80cf1a146468150801f003c031c9af18ee007a027c9850093005c5778a5d0af63b9454d8d25176e2caa007c92b001e26d2023caef14ba013c0e98e9e801f000400b89af136617740218633001e17fc3578d5912fe15ec0248489223e011c0318429083a1e7c0bb404797ee244410a818b04da011c765894280c7005c2bd8ef90cb602a429588911192120444c867f1e0d0126000801712fe15ec4d9899d0a3e1b7c0b78f07116d003e00b8001135e26cc02186850c66) (ReplayFast.packedGroup 6 0x7400d808d05f6006400b854f040a11a417b86890192191c1fb802a8037000424a801107b618cc358800d23fe4a5c45b800f002616bc57788bf111220d43bd801d0a32005c00cc01912fe3d644ac4019801a2474480898b010a259200bc4e10912126c646902d0d7a0432009c011001a47fc94b88b9118221ec45b8a5d100e000409b808d049e0bec12989b48023010c00883010c66004c00ac52500020b6c36d809b179a22e418b831514ca201c73e842700521dcc42087c500ee0db401a4013807a25b2008c043007a0034008801312fe13ec4b680150a4a006200ac96d0db622e44658a65015a22dc52e809b136a053c111806f17a601844d786711911004e01e86330d6225b400f86db1172232c53285251d0201c418a8efb09590046000801313bd003e4c08049137d0036013800d001e005400880470016033c053400d801e035c4da8001001e00ec006801b002e0044033896d12fe367c36d857b0179008e34b873c801b0034011401b80020114007c00f002200da007c0110002019c007801b008e3e0c1a3807b13f2323461d4023802a000401680308037008c007801100ce005c000897f136a006c2bd812f00b201fc32f8c8d008e017a011c00f002e004418083db12fe25b44da86db025e22e445b88cb14ba01c404a89af0cb2023c1ec400f80220054000800d00ce005c00c801b068e014400790850076010200dc96d002e02844bf89b50af600bc04589aa802f005426c80110002011c0348d07012e020c0618abb1bc204842684015802e005400d8039009a01740088001004600cc4da800b0db6026c45b899d05f62e72026c001002a011601d8011007f01ac033403b868a01ea01cc41300d1006e00a8011000201b407a80bf00360cc41a389b521e202e200bc001002a003400880230102013400b80330075005e03e806901ea06ec0cc4015802a00440118001002e00ce1a38deb175e01ec6904017936a005c00a896d02ea267200bc08105f6003400b8011006e00fa00bc30100750056008802300023bd400a8033002e010a019c05d002200dc05089b5133a15ac36d80b900ca035404d80b306720d4c32c80cc802b3bd40088037000225b44ce852f1162026c17d8069010600540df818308b900560228011006e0c0436d88b714ba00cc4da401180720042007c015001d020e0ef800e8103049c007407d926e003a03dc3e1001d01e6560800e80db423c0074069971a003a02fc86f001d016603e800e80ab01640c7404d863a003a025c291001d011e163800e808b0b4400740118022009a018c00f00fa139449b81271f2a08bc2a784b51b7a1924021402d801e24dc093822f063e01b2008c0110d62028401686af0062011c008803b801e01f4163893710de05fc104402d802200c400786b1000200ec0228617005901160509029008d00ee00782c7000201f449b812710de0bec785817f0406079c28c9029013500b631c834507c1008600280008023009c00f8011136a006c00782e50d62028407a802d0041004601d8011003e1ac4050801b008a011e017896c808b003c00d812705f600fe09b809a8023003c00f82e507921ac405080f512da00bc31a897f10b2236c4da8227002215ec0528d67048a011428a401f803e009a01dc0f1001d00c60008043000b00140a8402d801e0b440254005801e0154002401f8032010a00dc00f05a217fc06f850c803300040a88013801e064c402400d85ca003a002c20d0cfa06f47854001802613ec007800d0602004c000801b0032007c01d85252292233c5518004803f003c00080190016004c00d800d055e01f449b812710de06547b080a3003e41dc3358111005a139406c8ce5046100b60068301177e034200cc0130032000600782e5000200fc0138af91172232c006808306010006013800f001a00b400080ef006e0b9418080d30db500b60068301005a00fc0188af8807f00e4006402d801e0034180802d02aa1b6c018c8b911960344013402d801e003405880ef00d10066006801901510036009812f002613ec006802d01ea02fc013805f008500b6016800d128600dc4b680f512fe26d436d88b7117200c401340339a0e0cc423f803280632974465806f01760b744d7400d801e004c157800d008e013403c91ff0062006c050821100f61abc01f80430d0a04e4080819102c2024c15480cb037605f4285407b801e0abc30b84ef0c72287c0b080930182142c1da8ca7015101e6007804700260abc006804d003640cc10891ff00f201f443781bb041101e615f807a809b003c025c619036a3e848474047801e00340098047010247fa023c0ab001d00fe00685dd0d62250c36d88b9116e232c063863512ce25440238090801b0034097801280770afc4844031801e01f4093893709ca21bc03c822f014605fc01880d907b6058c24482a50b8e00ec611400d807e003c02581c1001a1ac405080f10a1a26ac4da86db116e297445f8835013a25fc4ac806f0b5e046c23c404b828a004a006c0130096003400dc2bf00350036009804b04220034026407b921e2e54484404d802640a4109400d802647fc00690290cc9012e013804d005a012a026c01301ea13ea025c6651fca233c464885b14ba26d403d804521ee267a022c5df221d00fe27d8012805b003c00982af03ed0086017896f12ce))) (q (ReplayFast.packedGroup 4 0x18cc00285250c6a12b474080dd0615002600684fa800f000c01e90288007009c0218007000200240018023008500260218009000f18cc00980070002000c01f80e9068a44f40a84009808618cc24a83db0012003a008c001092a003424d820d0376072412b9203009611a2007c0070006177400689b50db622dc4618a5d15de013c3bf86570cb247fc47a897f04be3b9475a86710d6a37f44fb400987b6125400189b50db622dc577897f1d56021c03c4007808618cc00a800100061a1439e4003802200348ff86db11861dfc45b8aef117e22243bd800700060c0400488f5122226ac4d7897f233a196432b8eb5147a37f44fb878d19ce068c3eb8055154d001e0f08003808618cc0038013000e003400788f50c6600448ff9297117222dc403849512fe26d45778eb514ba000416d80751d5615ec632806f067202240a5800300e6207420080250a5202ba003c9b51356003c008800d11ea07944bf86db116e297445c8aa31196230443d88c30efe47fc00b85af0db622dc52e806311861dfc45f8bcf122226bc9238006802f003447a899d136a056c04f8f6700ae005c04e808f1371005e7b2805a801f18cc00780158042004e00a896c801f000424a801107b618cc358800d23fe4a5c45b800f002616bc45c8aef117e222441a877b100e) (q (ReplayFast.packedGroup 1 0x34003896d23fe0002002c0090006029c06d80048013010c63b8004800f0044002c0090006009c003896d02d200dc02180018dbe22e44658a650002) (ReplayFast.packedGroup 0 0x2980270086001400180990016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444153 : (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) p2444153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h32 h44 h50 h54 h58 h59 h64 h91 h105 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,(R Z1875 u5 5),Z2652⟩,⟨⟨(R Z469 u66 66),Z3773,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1280,Z2045,Z2831⟩,⟨⟨(R u6 Z650 6),Z4031,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1484 32),Z2285,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z824 65),Z4126,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u105 (R u65 Z1684 65) 105),Z2398,Z3341⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3633,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u54 (R u6 Z1076 6) 54),(R u6 Z1920 6),Z2690⟩,⟨⟨Z527,Z3826,Z527,Z527⟩,(R u91 Z1356 91),(R u121 (R u105 Z2106 105) 121),Z2849⟩,⟨⟨(R u7 Z688 7),Z4051,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1514,Z2333,Z3211⟩,⟨⟨Z902,Z4142,Z902,Z902⟩,Z1749,Z2425,Z3408⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3670,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1127 7),(R u7 Z1968 7),Z2742⟩,⟨⟨Z576,Z3863,Z576,Z576⟩,(R u32 Z1394 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2892⟩,⟨⟨(R u71 Z726 71),Z4082,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1560 u27 27),Z2358,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z951,Z4158,Z951,Z951⟩,Z1789,Z2472,Z3443⟩⟩,⟨⟨⟨Z424,Z3724,Z424,Z424⟩,(R u32 Z1172 32),(R u71 Z2003 71),Z2807⟩,⟨⟨Z612,Z3885,Z612,Z612⟩,Z1434,Z2260,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z772,Z4110,Z772,Z772⟩,(R (R u32 Z1610 32) u64 64),Z2380,(R Z3316 u96 96)⟩,⟨Z994,Z1837,Z2606,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,Z1886,Z2656⟩,⟨⟨Z478,Z3789,Z478,Z478⟩,(R Z1292 u58 58),Z2054,Z2835⟩,⟨⟨(R u70 Z661 70),Z4037,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1488,(R Z2301 u41 41),(R u57 Z3123 57)⟩,⟨⟨Z847,Z4130,Z847,Z847⟩,Z1704,Z2406,Z3372⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3644,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1091 70),(R u54 (R u6 Z1925 6) 54),(R Z2694 u114 114)⟩,⟨⟨(R Z551 u44 44),Z3833,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2117,Z2855⟩,⟨⟨(R u7 Z697 7),Z4055,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,Z2337,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4146,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1760,Z2431,Z3415⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3696,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),(R u7 Z1976 7),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z580,Z3873,Z580,Z580⟩,(R u91 Z1405 91),(R u105 Z2207 105),(R Z2908 u118 118)⟩,⟨⟨(R u71 Z732 71),Z4086,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1575,Z2365,Z3292⟩,⟨⟨Z975,Z4162,Z975,Z975⟩,Z1799,Z2484,Z3462⟩⟩,⟨⟨⟨Z434,Z3746,Z434,Z434⟩,Z1196,Z2016,Z2811⟩,⟨⟨Z622,Z4018,Z622,Z622⟩,Z1454,Z2264,Z3097⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4114,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1640,Z2384,Z3320⟩,⟨Z1001,Z1843,(R Z2618 u59 59),Z3515⟩⟩⟩,⟨⟨⟨⟨Z141,Z3613,Z141,Z141⟩,(R Z1053 u69 69),(R Z1900 u69 69),Z2666⟩,⟨⟨(R u91 Z503 91),Z3810,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1306,(R Z2062 u72 72),Z2839⟩,⟨⟨(R u70 Z670 70),(R (R Z4041 u50 50) u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1493 32),(R u105 Z2309 105),(R u54 Z3167 54)⟩,⟨⟨Z872,Z4134,Z872,Z872⟩,Z1721,Z2413,Z3378⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3653,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1105 u118 118),(R u70 Z1944 70),(R Z2699 u114 114)⟩,⟨⟨Z556,Z3840,Z556,Z556⟩,(R u32 Z1386 32),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2859⟩,⟨⟨(R u7 Z704 7),Z4059,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1534,Z2342,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u91 Z929 91),(R (R Z4150 u50 50) u114 114),(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1772 u3 3),Z2437,Z3425⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3712,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u71 Z1150 71),(R u71 Z1988 71),(R u54 Z2757 54)⟩,⟨⟨Z596,Z3877,Z596,Z596⟩,Z1415,(R Z2221 u123 123),(R u57 Z2923 57)⟩,⟨⟨Z746,Z4102,Z746,Z746⟩,(R Z1584 u96 96),Z2369,Z3298⟩,⟨⟨Z981,Z4166,Z981,Z981⟩,(R Z1823 u44 44),(R u57 Z2499 57),Z3477⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3757,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1223 57),Z2025,Z2815⟩,⟨⟨(R Z631 u69 69),Z4023,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1476 u89 89) u125 125),Z2268,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4118,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1653 1),Z2388,Z3325⟩,⟨Z1005,Z1849,Z2630,Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3618,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u54 (R u6 Z1067 6) 54),(R u6 Z1909 6),Z2680⟩,⟨⟨(R u91 Z512 91),Z3818,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2098 105) 121),Z2844⟩,⟨⟨(R u70 Z677 70),Z4045,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,Z2329,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4138,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R (R Z1744 u66 66) u114 114),Z2418,Z3385⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3661,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1120 7),Z1958,(R u54 Z2706 54)⟩,⟨⟨Z562,Z3859,Z562,Z562⟩,Z1390,Z2188,(R u54 Z2875 54)⟩,⟨⟨(R u71 Z717 71),Z4078,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1543 32),Z2348,Z3247⟩,⟨⟨Z937,Z4154,Z937,Z937⟩,Z1778,(R (R Z2458 u44 44) u64 64),Z3433⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3718,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),(R u71 Z1997 71),(R u54 Z2768 54)⟩,⟨⟨(R Z604 u5 5),Z3881,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1427 u96 96),Z2256,Z3052⟩,⟨⟨(R u32 Z755 32),(R (R Z4106 u50 50) u114 114),(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1595 32),Z2376,Z3307⟩,⟨Z987,Z1830,(R u57 Z2506 57),Z3495⟩⟩,⟨⟨⟨Z457,Z3761,Z457,Z457⟩,(R u57 Z1235 57),(R Z2035 u8 8),Z2821⟩,⟨⟨(R u6 Z642 6),Z4027,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1480 u89 89) u125 125),Z2272,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z809 1),Z4122,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u65 Z1673 65),Z2393,Z3333⟩,⟨(R Z1025 u5 5),Z1860,(R (R Z2644 u113 113) u123 123),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,Z1880,Z2653⟩,⟨⟨(R Z471 u66 66),Z3784,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1283,Z2048,Z2832⟩,⟨⟨(R u6 Z651 6),Z4032,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1485 32),(R Z2297 u41 41),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z830 65),Z4127,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1693,Z2399,Z3351⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3635,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1921 6) 54),Z2691⟩,⟨⟨Z528,Z3828,Z528,Z528⟩,(R u91 Z1365 91),(R u121 (R u105 Z2107 105) 121),Z2850⟩,⟨⟨(R u7 Z691 7),Z4052,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,Z2334,Z3226⟩,⟨⟨Z905,Z4143,Z905,Z905⟩,Z1751,Z2427,Z3410⟩⟩,⟨⟨⟨Z368,Z3683,Z368,Z368⟩,(R u7 Z1129 7),(R u7 Z1971 7),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z577,Z3864,Z577,Z577⟩,Z1395,(R (R Z2195 u44 44) u59 59),Z2902⟩,⟨⟨(R u71 Z727 71),(R (R Z4083 u50 50) u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1571 91),Z2359,(R Z3262 u123 123)⟩,⟨⟨Z954,Z4159,Z954,Z954⟩,(R Z1794 u67 67),Z2480,Z3445⟩⟩,⟨⟨⟨Z425,Z3733,Z425,Z425⟩,(R u32 Z1174 32),(R u71 Z2004 71),Z2808⟩,⟨⟨Z616,Z3886,Z616,Z616⟩,Z1450,Z2261,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z778,Z4111,Z778,Z778⟩,(R (R u32 Z1611 32) u64 64),Z2381,Z3317⟩,⟨Z995,Z1839,Z2613,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,Z1890,Z2657⟩,⟨⟨Z481,Z3791,Z481,Z481⟩,(R Z1293 u58 58),(R Z2059 u72 72),Z2836⟩,⟨⟨(R u70 Z664 70),Z4038,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,(R Z2302 u41 41),(R u57 Z3124 57)⟩,⟨⟨Z856,Z4131,Z856,Z856⟩,(R (R Z1716 u2 2) u50 50),Z2410,Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3645,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),(R u70 Z1935 70),(R Z2695 u114 114)⟩,⟨⟨(R Z552 u44 44),Z3835,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u91 Z1373 91) u123 123),Z2135,Z2856⟩,⟨⟨(R u7 Z700 7),(R (R Z4056 u50 50) u114 114),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1528 u96 96),Z2339,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z925,(R (R Z4147 u50 50) u114 114),Z925,Z925⟩,Z1763,Z2433,Z3417⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3707,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u7 Z1977 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,(R u91 Z1409 91),(R u105 Z2209 105),(R Z2909 u118 118)⟩,⟨⟨Z735,Z4087,Z735,Z735⟩,Z1576,Z2366,Z3293⟩,⟨⟨Z976,Z4163,Z976,Z976⟩,Z1800,Z2485,Z3469⟩⟩,⟨⟨⟨Z437,Z3750,Z437,Z437⟩,Z1202,Z2019,Z2812⟩,⟨⟨Z625,Z4020,Z625,Z625⟩,Z1456,Z2265,Z3098⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4115,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R u1 Z1644 1),Z2385,Z3321⟩,⟨Z1002,Z1846,(R Z2619 u59 59),Z3517⟩⟩⟩,⟨⟨⟨⟨Z161,Z3614,Z161,Z161⟩,(R Z1054 u69 69),(R Z1901 u69 69),Z2667⟩,⟨⟨(R u91 Z506 91),Z3811,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1307,(R Z2063 u72 72),Z2840⟩,⟨⟨(R u70 Z673 70),Z4042,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1494 32),(R u105 Z2315 105),(R u54 Z3178 54)⟩,⟨⟨Z873,Z4135,Z873,Z873⟩,Z1730,Z2414,Z3380⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3654,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1110,(R u70 Z1946 70),Z2700⟩,⟨⟨Z557,Z3841,Z557,Z557⟩,(R u32 Z1387 32),(R u105 Z2150 105),(R u54 Z2862 54)⟩,⟨⟨(R u7 Z706 7),Z4060,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1536 32),Z2343,(R Z3237 u59 59)⟩,⟨⟨Z931,(R (R Z4151 u50 50) u114 114),Z931,Z931⟩,Z1773,Z2444,Z3427⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3713,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),(R u71 Z1991 71),(R u54 Z2761 54)⟩,⟨⟨Z599,Z3878,Z599,Z599⟩,Z1416,Z2252,(R u57 Z2925 57)⟩,⟨⟨(R u32 Z749 32),Z4103,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1588 32),Z2371,Z3301⟩,⟨⟨Z982,Z4167,Z982,Z982⟩,(R Z1824 u44 44),(R u57 Z2502 57),Z3488⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3758,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u57 Z1225 57),Z2028,Z2817⟩,⟨⟨(R u6 Z635 6),Z4024,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1477 u89 89) u125 125),Z2269,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),Z4119,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1656 1),Z2389,Z3327⟩,⟨Z1013,Z1850,Z2639,Z3524⟩⟩⟩,⟨⟨⟨⟨Z187,Z3619,Z187,Z187⟩,(R u6 Z1069 6),(R u6 Z1912 6),Z2681⟩,⟨⟨(R u91 Z516 91),Z3823,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2100 105) 121),Z2845⟩,⟨⟨(R u70 Z679 70),Z4046,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,Z2330,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4139,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R (R Z1745 u66 66) u114 114),Z2420,Z3386⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3663,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1122 7),(R u7 Z1962 7),(R u54 Z2707 54)⟩,⟨⟨Z563,Z3860,Z563,Z563⟩,Z1391,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z720 71),Z4079,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1544 32),Z2351,Z3257⟩,⟨⟨(R u91 Z939 91),Z4155,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1780,(R (R Z2460 u44 44) u64 64),Z3434⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3719,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1158,(R u71 Z1999 71),(R u54 (R Z2776 u50 50) 54)⟩,⟨⟨(R Z606 u5 5),Z3882,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1428,Z2257,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u32 Z758 32),Z4107,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1599 32),Z2377,(R Z3313 u96 96)⟩,⟨Z990,Z1832,(R Z2511 u50 50),Z3500⟩⟩,⟨⟨⟨Z459,Z3762,Z459,Z459⟩,Z1269,Z2038,Z2823⟩,⟨⟨(R u6 Z644 6),Z4028,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2273,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z811 1),Z4123,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u105 (R u65 Z1675 65) 105),Z2394,Z3335⟩,⟨(R Z1027 u5 5),Z1866,(R Z2645 u123 123),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,Z1881,Z2654⟩,⟨⟨(R Z472 u66 66),Z3786,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1286,Z2049,Z2833⟩,⟨⟨(R u6 Z653 6),Z4034,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,(R Z2298 u41 41),(R u57 Z3118 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4128,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1695,Z2401,Z3353⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3641,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),(R u6 Z1923 6),Z2692⟩,⟨⟨Z538,Z3829,Z538,Z538⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u121 (R u105 Z2109 105) 121),Z2853⟩,⟨⟨(R u7 Z694 7),Z4053,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,Z2335,Z3227⟩,⟨⟨Z911,Z4144,Z911,Z911⟩,Z1752,Z2429,Z3412⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3689,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R u7 Z1973 7),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z578,Z3866,Z578,Z578⟩,(R u91 Z1403 91),(R u105 Z2197 105),(R Z2906 u118 118)⟩,⟨⟨(R u71 Z729 71),Z4084,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1572 91),Z2361,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z964,Z4160,Z964,Z964⟩,(R Z1795 u67 67),Z2482,Z3446⟩⟩,⟨⟨⟨Z431,Z3735,Z431,Z431⟩,(R u32 Z1178 32),Z2005,Z2809⟩,⟨⟨Z618,Z4015,Z618,Z618⟩,Z1451,Z2262,Z3095⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4112,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R (R u32 Z1612 32) u64 64),Z2382,Z3318⟩,⟨Z998,Z1840,(R Z2615 u59 59),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3606,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,Z1892,Z2664⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3792,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R Z1294 u58 58),(R Z2060 u72 72),Z2837⟩,⟨⟨(R u70 Z667 70),Z4039,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1491,Z2306,Z3158⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4132,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,(R (R Z1718 u2 2) u50 50),Z2411,Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3651,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),(R u70 Z1938 70),(R Z2696 u114 114)⟩,⟨⟨(R Z553 u44 44),Z3837,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2857⟩,⟨⟨(R u7 Z701 7),Z4057,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1531 u96 96),Z2340,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u91 Z926 91),(R (R Z4148 u50 50) u114 114),(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1768 u3 3),Z2434,Z3422⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3708,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1146 71),(R u7 Z1978 7),(R u54 Z2755 54)⟩,⟨⟨Z592,Z3875,Z592,Z592⟩,(R u91 Z1410 91),(R u105 Z2211 105),Z2910⟩,⟨⟨Z739,Z4088,Z739,Z739⟩,(R u91 Z1578 91),Z2367,Z3295⟩,⟨⟨Z977,Z4164,Z977,Z977⟩,Z1811,Z2486,Z3470⟩⟩,⟨⟨⟨Z440,Z3752,Z440,Z440⟩,(R (R Z1210 u72 72) u96 96),Z2022,Z2813⟩,⟨⟨(R Z627 u69 69),Z4021,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1457,Z2266,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z792,(R (R Z4116 u50 50) u114 114),Z792,Z792⟩,(R u1 Z1647 1),Z2386,Z3322⟩,⟨Z1003,Z1847,(R Z2620 u59 59),Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3615,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1057,(R Z1904 u69 69),Z2678⟩,⟨⟨Z507,Z3816,Z507,Z507⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2093 105) 121),Z2841⟩,⟨⟨(R u70 Z674 70),Z4043,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1496 32),(R u105 Z2320 105),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z876,Z4136,Z876,Z876⟩,(R (R Z1742 u66 66) u114 114),Z2415,Z3382⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3656,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1116 7),(R u70 Z1949 70),(R u54 Z2703 54)⟩,⟨⟨Z559,Z3854,Z559,Z559⟩,(R u32 Z1388 32),(R Z2169 u122 122),(R u54 Z2863 54)⟩,⟨⟨Z709,Z4061,Z709,Z709⟩,(R u32 Z1537 32),Z2345,Z3245⟩,⟨⟨(R u91 Z933 91),(R (R Z4152 u50 50) u114 114),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1775,Z2450,Z3430⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3715,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R u71 Z1993 71),(R u54 Z2762 54)⟩,⟨⟨(R Z601 u5 5),Z3879,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,Z2254,(R u57 Z2927 57)⟩,⟨⟨(R u32 Z751 32),Z4104,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1590 32),Z2372,Z3302⟩,⟨Z983,(R Z1825 u44 44),(R u57 Z2503 57),Z3489⟩⟩,⟨⟨⟨Z450,Z3759,Z450,Z450⟩,(R u57 Z1226 57),(R Z2033 u8 8),Z2819⟩,⟨⟨(R u6 Z638 6),(R (R Z4025 u50 50) u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),Z2270,(R Z3103 u123 123)⟩,⟨⟨(R u1 Z804 1),Z4120,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1659 1),Z2390,Z3328⟩,⟨Z1019,Z1851,(R (R Z2641 u113 113) u123 123),Z3540⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3620,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1915 6) 54),Z2682⟩,⟨⟨(R u91 Z519 91),Z3824,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1353 91),(R u121 (R u105 Z2102 105) 121),Z2846⟩,⟨⟨Z682,Z4047,Z682,Z682⟩,Z1512,Z2331,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R (R Z897 u66 66) u114 114),(R (R Z4140 u50 50) u114 114),(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1746,Z2422,Z3388⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3665,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),(R u7 Z1965 7),Z2713⟩,⟨⟨Z574,Z3861,Z574,Z574⟩,(R u32 Z1392 32),(R (R Z2192 u41 41) u44 44),Z2890⟩,⟨⟨(R u71 Z721 71),Z4080,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1549,Z2356,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u91 Z942 91),Z4156,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1784,(R (R Z2461 u44 44) u64 64),Z3437⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3721,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1163,(R u71 Z2000 71),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨Z609,Z3883,Z609,Z609⟩,Z1429,Z2258,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z761 u8 8),Z4108,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u32 Z1608 32),Z2378,(R Z3314 u96 96)⟩,⟨Z992,Z1834,Z2594,Z3501⟩⟩,⟨⟨⟨Z463,Z3763,Z463,Z463⟩,Z1274,Z2042,Z2824⟩,⟨⟨(R u6 Z647 6),Z4029,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1482 32),Z2276,(R u57 Z3111 57)⟩,⟨⟨Z814,Z4124,Z814,Z814⟩,(R u65 Z1679 65),Z2395,Z3337⟩,⟨Z1032,Z1869,(R (R Z2646 u113 113) u123 123),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3591,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1041,Z1884,Z2655⟩,⟨⟨Z474,Z3787,Z474,Z474⟩,(R Z1291 u58 58),Z2051,Z2834⟩,⟨⟨Z656,Z4036,Z656,Z656⟩,Z1487,(R Z2299 u41 41),(R u57 Z3122 57)⟩,⟨⟨Z845,Z4129,Z845,Z845⟩,Z1698,Z2404,Z3359⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3642,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),(R u54 (R u6 Z1924 6) 54),Z2693⟩,⟨⟨(R Z550 u44 44),Z3830,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u105 Z2112 105),Z2854⟩,⟨⟨(R u7 Z695 7),Z4054,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1525,Z2336,Z3231⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4145,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1754,Z2430,Z3413⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3690,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1132,(R u7 Z1974 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z579,Z3868,Z579,Z579⟩,(R u91 Z1404 91),(R u105 Z2198 105),(R Z2907 u118 118)⟩,⟨⟨(R u71 Z730 71),Z4085,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1573 91),Z2363,Z3291⟩,⟨⟨Z973,Z4161,Z973,Z973⟩,(R Z1798 u67 67),Z2483,Z3454⟩⟩,⟨⟨⟨Z433,Z3743,Z433,Z433⟩,(R u32 Z1181 32),Z2011,Z2810⟩,⟨⟨Z619,Z4016,Z619,Z619⟩,Z1453,Z2263,Z3096⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4113,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R (R u32 Z1613 32) u64 64),Z2383,Z3319⟩,⟨Z1000,Z1841,(R Z2616 u59 59),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3610,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1051 u69 69),Z1895,Z2665⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3803,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R Z1295 u58 58),(R Z2061 u72 72),Z2838⟩,⟨⟨(R u70 Z668 70),Z4040,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1492 32),(R u105 Z2307 105),(R u54 Z3166 54)⟩,⟨⟨(R (R Z870 u2 2) u50 50),(R (R Z4133 u50 50) u114 114),(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,Z1720,Z2412,Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3652,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),(R u70 Z1940 70),(R Z2697 u114 114)⟩,⟨⟨Z555,Z3839,Z555,Z555⟩,Z1375,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2858⟩,⟨⟨(R u7 Z703 7),Z4058,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1533 u96 96),Z2341,(R Z3235 u64 64)⟩,⟨⟨Z928,(R (R Z4149 u50 50) u114 114),Z928,Z928⟩,(R Z1769 u3 3),Z2435,Z3424⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3710,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1148 71),Z1979,(R u54 Z2756 54)⟩,⟨⟨Z593,Z3876,Z593,Z593⟩,(R u91 Z1411 91),Z2214,(R Z2911 u118 118)⟩,⟨⟨(R u32 Z745 32),Z4089,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u91 Z1579 91),Z2368,Z3296⟩,⟨⟨Z980,Z4165,Z980,Z980⟩,(R Z1820 u44 44),Z2487,Z3472⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3756,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1213 u72 72) u96 96),Z2023,Z2814⟩,⟨⟨(R Z628 u69 69),Z4022,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2267,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4117,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1650 1),Z2387,Z3323⟩,⟨Z1004,Z1848,Z2627,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3616,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),Z1905,Z2679⟩,⟨⟨(R u91 Z510 91),Z3817,(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2096 105) 121),Z2843⟩,⟨⟨(R u70 Z676 70),Z4044,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1497 32),(R Z2326 u125 125),Z3200⟩,⟨⟨Z882,Z4137,Z882,Z882⟩,(R (R Z1743 u66 66) u114 114),Z2416,Z3384⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3658,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1118 7),(R Z1952 u118 118),(R u54 Z2704 54)⟩,⟨⟨Z561,Z3858,Z561,Z561⟩,Z1389,Z2170,Z2869⟩,⟨⟨(R u71 Z714 71),Z4062,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1538 32),Z2346,Z3246⟩,⟨⟨(R u91 Z935 91),Z4153,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1777,(R (R Z2456 u44 44) u64 64),Z3432⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3716,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1155 71),(R u71 Z1994 71),(R u54 Z2767 54)⟩,⟨⟨(R Z602 u5 5),Z3880,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,Z2255,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z752,Z4105,Z752,Z752⟩,(R u32 Z1593 32),Z2374,Z3304⟩,⟨Z986,Z1828,(R u57 Z2505 57),Z3491⟩⟩,⟨⟨⟨Z451,Z3760,Z451,Z451⟩,(R u57 Z1234 57),(R Z2034 u8 8),Z2820⟩,⟨⟨(R u6 Z641 6),Z4026,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1479 u89 89) u125 125),Z2271,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z806 1),Z4121,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1670 65),Z2392,Z3331⟩,⟨Z1022,Z1852,(R (R Z2642 u113 113) u123 123),Z3543⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3632,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),(R u6 Z1918 6),Z2683⟩,⟨⟨(R Z522 u67 67),Z3825,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u91 Z1354 91),(R u121 (R u105 Z2104 105) 121),Z2847⟩,⟨⟨Z686,Z4049,Z686,Z686⟩,Z1513,Z2332,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z898,Z4141,Z898,Z898⟩,Z1748,Z2424,Z3390⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3666,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1126 7),(R u7 Z1967 7),Z2726⟩,⟨⟨Z575,Z3862,Z575,Z575⟩,(R u32 Z1393 32),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2891⟩,⟨⟨(R u71 Z723 71),Z4081,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1550,Z2357,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z947 u67 67),Z4157,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1786,Z2462,Z3441⟩⟩,⟨⟨⟨Z421,Z3722,Z421,Z421⟩,(R u32 Z1168 32),(R u71 Z2002 71),Z2806⟩,⟨⟨Z610,Z3884,Z610,Z610⟩,Z1433,Z2259,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z769,Z4109,Z769,Z769⟩,(R (R u32 Z1609 32) u64 64),Z2379,(R Z3315 u96 96)⟩,⟨Z993,Z1835,Z2600,Z3505⟩⟩,⟨⟨⟨Z466,Z3764,Z466,Z466⟩,Z1275,Z2043,Z2829⟩,⟨⟨(R u6 Z648 6),Z4030,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1483 32),Z2280,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z821 65),(R (R Z4125 u50 50) u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u105 (R u65 Z1681 65) 105),Z2396,Z3339⟩,⟨Z1034,(R Z1874 u5 5),Z2647,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444153 ok2444153)
