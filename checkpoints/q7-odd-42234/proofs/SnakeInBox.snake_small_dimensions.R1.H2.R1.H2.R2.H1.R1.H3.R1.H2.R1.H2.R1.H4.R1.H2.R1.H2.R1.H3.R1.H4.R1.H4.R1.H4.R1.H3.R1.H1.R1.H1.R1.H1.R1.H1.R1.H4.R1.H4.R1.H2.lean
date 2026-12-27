import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 11275378728) (lf 286739) (lf 286739)) (lf 8412526040113757855876) (lf 55530505183301) (lf 53332622934096)) (node (node (lf 1433735) (lf 16912539772) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 129206375243971) (lf 16175112393)) (node (node (lf 31337759301653) (lf 109963242962996) (lf 31337759301653) (lf 31337759301653)) (lf 3825639465) (lf 50583239802948) (lf 1076488969238724782)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 53332555816989) (lf 3326223))) (node (node (node (lf 172037) (lf 15033475168) (lf 172037) (lf 172037)) (lf 1035923583015338118) (lf 8412634141899923931268) (lf 141302345474209)) (node (node (lf 1812111379) (lf 14362484822) (lf 1812111379) (lf 1812111379)) (lf 62125695672361) (lf 14832771277) (lf 7181459531)) (node (node (lf 7969714099905612644488) (lf 123157785346106) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288604825) (lf 51682885648454) (lf 2072795)) (node (node (lf 87046200935750735069642768) (lf 131956831289446) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691405487) (lf 123709890977997) (lf 3195173))) (node (node (node (lf 1122313) (lf 1187975) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 113812943986883) (lf 7181459523)) (node (node (lf 46732801155093) (lf 16912621692) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 16040845519) (lf 7584129101)) (node (node (lf 1946378261) (lf 16644571200) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 136903762043081) (lf 141304224686305)) (node (lf 2886000675) (lf 141300197744801) (lf 9298167940976811278492) (lf 3309885))) (node (node (node (lf 1679493) (lf 14362402902) (lf 1679493) (lf 1679493)) (lf 3020251173) (lf 43985364631560) (lf 495452590436827174)) (node (node (lf 1677910035) (lf 98967321215016) (lf 1677910035) (lf 1677910035)) (lf 270246767524872212) (lf 8855378520966094717072) (lf 7449960551)) (node (node (lf 14832345237) (lf 126458065109076) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 52233044189211) (lf 3260675)) (node (lf 88253503491431971867082756) (lf 6644342851) (lf 6376054863) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 12483338298) (lf 1204357) (lf 1204357)) (lf 56627600613411) (lf 97926681115943859833552900) (lf 53332488618016)) (node (node (lf 1695919) (lf 11275477032) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 5436448843) (lf 15369576617)) (node (node (lf 252215324504653832) (lf 123157382692916) (lf 252215324504653832) (lf 252215324504653832)) (lf 3825541145) (lf 50583239688212) (lf 17248952529)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (lf 4362592315) (lf 68725718605901) (lf 3293461))) (node (node (node (lf 1220741) (lf 15436128358) (lf 1220741) (lf 1220741)) (lf 22542605918217) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 5570224147) (lf 15033573472) (lf 5570224147) (lf 5570224147)) (lf 91882494582086001678942224) (lf 5436465223) (lf 495454789460115498)) (node (node (lf 7969822190145161560200) (lf 131953878499386) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864792845361676440) (lf 423386199232135190) (lf 1794235)) (node (node (lf 123708011454623) (lf 16644915306) (lf 123708011454623) (lf 123708011454623)) (lf 105015844126878) (lf 139103053766869) (lf 3211559))) (node (node (node (lf 110512261243017) (lf 11275395112) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 127008023044291) (lf 6778806341)) (node (node (lf 83418980840616371454885892) (lf 105563317338136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 417827) (lf 62128917192783) (lf 8389435469)) (node (node (lf 4093911069) (lf 119860189937736) (lf 4093911069) (lf 4093911069)) (lf 35738222026781) (lf 136904298930389) (lf 141303956250817)) (node (lf 3615787041520735256611) (lf 141300197695665) (lf 53332690034775) (lf 3342661))) (node (node (node (lf 918828892453732484) (lf 15033491552) (lf 918828892453732484) (lf 918828892453732484)) (lf 368677) (lf 14027399365) (lf 130857387475110)) (node (node (lf 5838675991) (lf 116559507521576) (lf 5838675991) (lf 5838675991)) (lf 103366442524836) (lf 6107603027) (lf 7449960495)) (node (node (lf 2214846487) (lf 138552693194836) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 423388948615282762) (lf 3211529)) (node (lf 99517145063587) (lf 3615931174303144902723) (lf 123710025195679) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 13422862408) (lf 1335431) (lf 1335431)) (lf 6912532515) (lf 117111747289283) (lf 123710025212065)) (node (node (lf 270353) (lf 12483436602) (lf 270353) (lf 270353)) (lf 16040452263) (lf 6241787981) (lf 16711753897)) (node (node (lf 84122774184073) (lf 131953475846196) (lf 84122774184073) (lf 84122774184073)) (lf 35737953443865) (lf 121510330671253) (lf 811059)) (node (node (lf 35736342749209) (lf 16644833376) (lf 35736342749209) (lf 35736342749209)) (lf 4362592303) (lf 53332555767837) (lf 3162395))) (node (node (node (lf 73735) (lf 16107217008) (lf 73735) (lf 73735)) (lf 252224121671548936) (lf 47834058006599) (lf 9445746396616225063072)) (node (node (lf 10403094675) (lf 15436226662) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 6375989319) (lf 7584178253)) (node (node (lf 50031738707987) (lf 116561118134336) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487963) (lf 122060220711062) (lf 8389361724)) (node (node (lf 123708011454617) (lf 16913465468) (lf 123708011454617) (lf 123708011454617)) (lf 292768064666468384) (lf 123709890928797) (lf 3260715))) (node (node (node (lf 237585) (lf 12483354682) (lf 237585) (lf 237585)) (lf 102815948431523) (lf 8486466157489704943750) (lf 15369543845)) (node (node (lf 99516339658901) (lf 119856968712216) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 10805813403) (lf 128656283091016) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 136903762026649) (lf 1157563659344150720)) (node (lf 1351717) (lf 9445602264933595545760) (lf 6510338135) (lf 3162443))) (node (node (node (lf 385055) (lf 15436144742) (lf 385055) (lf 385055)) (lf 12684992683) (lf 7969930299079227113608) (lf 15504023721)) (node (node (lf 87421443301523) (lf 125355600674856) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163456660) (lf 5839151171) (lf 132507192090799)) (node (node (lf 4228112411) (lf 126458199326806) (lf 4228112411) (lf 4228112411)) (lf 103916399665309) (lf 423388398255423514) (lf 3260685)) (node (lf 125906229436579) (lf 111063963566275) (lf 122610245099679) (lf 1105925)))) (node (node (node (node (lf 1597603) (lf 14362386518) (lf 1597603) (lf 1597603)) (lf 127005338427555) (lf 125907840344261) (lf 123710025113761)) (node (node (lf 1319057) (lf 13422960712) (lf 1319057) (lf 1319057)) (lf 35737416622121) (lf 14027432139) (lf 1117024664419893416)) (node (node (lf 101715631349909) (lf 109963645616186) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184565) (lf 120960574849172) (lf 17249018041)) (node (node (lf 53328528777241) (lf 131956697071716) (lf 53328528777241) (lf 53328528777241)) (lf 4228341807) (lf 68725718556701) (lf 3178785))) (node (node (node (lf 1122439) (lf 16912523388) (lf 1122439) (lf 1122439)) (lf 11879653541) (lf 56630687883331) (lf 6778806307)) (node (node (lf 46730922074131) (lf 16107315312) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 14966989007) (lf 7181475885)) (node (node (lf 837756402579759250) (lf 125357211287616) (lf 837756402579759250) (lf 837756402579759250)) (lf 279256166205636634) (lf 119311441764505) (lf 140754468700348)) (node (lf 2617548835) (lf 141300197744829) (lf 139103053717661) (lf 3260721))) (node (node (node (lf 1286289) (lf 13422878792) (lf 1286289) (lf 1286289)) (lf 1053937981860438178) (lf 43985364631620) (lf 60480052543558)) (node (node (lf 6641530511650192507012) (lf 128653061865496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 270246767524986916) (lf 132505178579145) (lf 62129856897103)) (node (node (lf 10805813397) (lf 117661971955796) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 136903761928345) (lf 3187075)) (node (lf 29140078370853) (lf 1597507) (lf 52232909938767) (lf 3211601))) (node (node (node (lf 1302673) (lf 16107233392) (lf 1302673) (lf 1302673)) (lf 846773498580123812) (lf 58829979639883) (lf 16711999689)) (node (node (lf 711652314142883974) (lf 16644374568) (lf 711652314142883974) (lf 711652314142883974)) (lf 34088618868758) (lf 1744981) (lf 1080995317913796814)) (node (node (lf 10805829787) (lf 138552827412566) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 1810525) (lf 3211535)) (node (lf 6641602578041397330052) (lf 46734412128323) (lf 1008928926440472734) (lf 1187973))))) (node (node (node (node (node (lf 548883) (lf 12080021509) (lf 548883) (lf 548883)) (lf 1368103) (lf 55531042054213) (lf 53332622934048)) (node (node (lf 1695879) (lf 10200743953) (lf 1695879) (lf 1695879)) (lf 4228243499) (lf 129207314784459) (lf 16175112361)) (node (node (lf 18143619768329) (lf 116560312827956) (lf 18143619768329) (lf 18143619768329)) (lf 3825639449) (lf 50583239802900) (lf 1974385)) (node (node (lf 12819095707) (lf 131956025983066) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401632412) (lf 51133398294605) (lf 3178773))) (node (node (node (lf 303109) (lf 15301640197) (lf 303109) (lf 303109)) (lf 1384489) (lf 8412670170696942895236) (lf 141302345441489)) (node (node (lf 3422724115) (lf 14630469649) (lf 3422724115) (lf 3422724115)) (lf 62126769446957) (lf 14832738501) (lf 7181459499)) (node (node (lf 7969822190145161576596) (lf 125356808634426) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184553) (lf 51682885648406) (lf 2072763)) (node (node (lf 87046201075363972919820304) (lf 16644882534) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105565935583406) (lf 139103322218715) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 10200743943) (lf 40134926082057) (lf 40134926082057)) (lf 58827831877675) (lf 118210990497987) (lf 7181459491)) (node (node (lf 46732801187861) (lf 92369177608216) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 1712209) (lf 7584129069)) (node (node (lf 4093878299) (lf 138551351017536) (lf 4093878299) (lf 4093878299)) (lf 1548349) (lf 119311441666201) (lf 141304224686273)) (node (lf 3422871587) (lf 106115557171361) (lf 9298154428528259072156) (lf 3350935))) (node (node (node (lf 1417373) (lf 14630469639) (lf 1417373) (lf 1417373)) (lf 368683) (lf 43985364615176) (lf 16040911047)) (node (node (lf 47830433718291) (lf 102265856147496) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 8855446076609906966672) (lf 61030076833871)) (node (node (lf 14832607389) (lf 128657088397396) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 51133398278171) (lf 3293443)) (node (lf 88255274378863047984037892) (lf 5033746499) (lf 6376054815) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 12885426181) (lf 1335429) (lf 1335429)) (lf 3154452519) (lf 112713432342723) (lf 123710025212121)) (node (node (lf 927837191354318982) (lf 12080021521) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 5167996997) (lf 16712081609)) (node (node (lf 252219172996694024) (lf 125356405981236) (lf 252219172996694024) (lf 252219172996694024)) (lf 35737953542185) (lf 121510599237829) (lf 16174948529)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (lf 35738356244527) (lf 68725718605853) (lf 3162391))) (node (node (node (lf 1351813) (lf 15704342533) (lf 1351813) (lf 1351813)) (lf 26940786663433) (lf 43435608825923) (lf 9445746397716005191840)) (node (node (lf 3422773267) (lf 15301640209) (lf 3422773267) (lf 3422773267)) (lf 91882494649641645491191824) (lf 6376005711) (lf 130857655943338)) (node (node (lf 50029859676187) (lf 16644522042) (lf 50029859676187) (lf 50029859676187)) (lf 1116998273120764072) (lf 122060287959238) (lf 138554170359994)) (node (node (lf 106113677893785) (lf 138554169589866) (lf 106113677893785) (lf 106113677893785)) (lf 1581121) (lf 121510733455517) (lf 3309863))) (node (node (node (lf 6198790635083801870468) (lf 12080021511) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 96218878664867) (lf 127008023109831) (lf 6778806309)) (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (lf 417811) (lf 53331750395977) (lf 8389435437)) (node (node (lf 6241394717) (lf 123158724870216) (lf 6241394717) (lf 6241394717)) (lf 68723839311931) (lf 123709622493337) (lf 141303956119745)) (node (lf 11476967587) (lf 141300197630113) (lf 53332690034767) (lf 3162439))) (node (node (node (lf 253969) (lf 15301640199) (lf 253969) (lf 253969)) (lf 499757) (lf 14564270277) (lf 16175128805)) (node (node (lf 5838659603) (lf 117659019165736) (lf 5838659603) (lf 5838659603)) (lf 103366442524820) (lf 5704933443) (lf 7449927759)) (node (node (lf 4228128799) (lf 119861129461846) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 423388948615282714) (lf 3178765)) (node (lf 125905424130211) (lf 13356277955) (lf 123710025162959) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 14227767301) (lf 1597575) (lf 1597575)) (lf 6912598055) (lf 125907840311491) (lf 123710025179345)) (node (node (lf 401425) (lf 12885426193) (lf 401425) (lf 401425)) (lf 16040583343) (lf 663629) (lf 1117024664420122824)) (node (node (lf 101715094462613) (lf 16644472884) (lf 101715094462613) (lf 101715094462613)) (lf 11511056563710483300376) (lf 120960776315076) (lf 679987)) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 4362592287) (lf 68725987057741) (lf 3195163))) (node (node (node (lf 188423) (lf 2031621) (lf 188423) (lf 188423)) (lf 252227970163589128) (lf 56630151028807) (lf 6913040483)) (node (node (lf 10403111059) (lf 15704342545) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 4058707078566841499718) (lf 7584178221)) (node (node (lf 10404224882845128286226) (lf 117660629778496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064422427) (lf 123709622509781) (lf 17249050845)) (node (lf 7084274890716363292816) (lf 292768064398032928) (lf 139103322218701) (lf 3309867))) (node (node (node (lf 368657) (lf 12885426183) (lf 368657) (lf 368657)) (lf 129204227498147) (lf 1646665) (lf 15369535652)) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579221) (lf 101553901283135817486237712) (lf 62129856929895)) (node (node (lf 10537361557) (lf 131954818023496) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 136904298930377) (lf 1157563658807279808)) (node (lf 29139809902627) (lf 9445602264933595480224) (lf 53332690001951) (lf 3244363))) (node (node (node (lf 647199) (lf 15704342535) (lf 647199) (lf 647199)) (lf 11879686309) (lf 1663051) (lf 16712081639)) (node (node (lf 118207768879251) (lf 126455112319016) (lf 118207768879251) (lf 118207768879251)) (lf 34088618967078) (lf 5839151123) (lf 132507192058031)) (node (node (lf 6375596059) (lf 128657222615126) (lf 6375596059) (lf 6375596059)) (lf 139100906021045) (lf 14967087323) (lf 3293453)) (node (lf 99517413531813) (lf 1613893) (lf 1008928926708973774) (lf 1089543)))) (node (node (node (node (lf 873787397950718084) (lf 14630469637) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 125908377215173) (lf 141302345490593)) (node (node (lf 1450129) (lf 14227767313) (lf 1450129) (lf 1450129)) (lf 62125695688745) (lf 13758980293) (lf 1925227)) (node (node (lf 119307817394325) (lf 116560715481146) (lf 119307817394325) (lf 119307817394325)) (lf 101716973658265) (lf 990910679573102740) (lf 16711884985)) (node (node (lf 53330676293661) (lf 16644866148) (lf 53330676293661) (lf 53330676293661)) (lf 4228341791) (lf 105180088500219139439820828) (lf 3211553))) (node (node (node (lf 1237127) (lf 139271) (lf 1237127) (lf 1237127)) (lf 11342749833) (lf 56630687948871) (lf 7181492323)) (node (node (lf 46732801122323) (lf 2031633) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497320592) (lf 13893198023) (lf 8389484621)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 279256166205571098) (lf 123709622509769) (lf 141304224751857)) (node (lf 2885984291) (lf 106115691389105) (lf 9298167940976811344076) (lf 3309873))) (node (node (node (lf 1417361) (lf 14227767303) (lf 1417361) (lf 1417361)) (lf 1053944579064422562) (lf 360328107062231048) (lf 60480052543526)) (node (node (lf 7822122132367603810436) (lf 131951596797976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 270246767524986900) (lf 132506252353741) (lf 62129856897071)) (node (node (lf 12684894365) (lf 119860995244116) (lf 12684894365) (lf 12684894365)) (lf 68723839311925) (lf 8265118743802991411352) (lf 3195139)) (node (lf 55528357437477) (lf 4765294659) (lf 6376087639) (lf 3342673))) (node (node (node (lf 1433745) (lf 2031623) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 58829979607107) (lf 16711999657)) (node (node (lf 963857191810515078) (lf 138549740404776) (lf 963857191810515078) (lf 963857191810515078)) (lf 34088216215574) (lf 51132995625029) (lf 1080995317913796782)) (node (node (lf 10805829783) (lf 123159932829786) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 53332555817045) (lf 3244303)) (node (lf 8412490009117514285188) (lf 55530505150531) (lf 1004422578034032798) (lf 10200743941))))) (node (node (node (node (node (lf 548899) (lf 12080685108) (lf 548899) (lf 548899)) (lf 25841275035683) (lf 55531042086981) (lf 436900847076114464)) (node (node (lf 1433759) (lf 10201735192) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 981897982156300482) (lf 16711983305)) (node (node (lf 31338296188951) (lf 117659824472116) (lf 31338296188951) (lf 31338296188951)) (lf 4362543145) (lf 46734747664404) (lf 7583965233)) (node (node (lf 14966579355) (lf 16644784218) (lf 14966579355) (lf 14966579355)) (lf 9298010295745849426076) (lf 68725718605909) (lf 3227925))) (node (node (node (lf 565253) (lf 15301910628) (lf 565253) (lf 565253)) (lf 26940786663461) (lf 8412670172895966150788) (lf 123709622460577)) (node (node (lf 5570207763) (lf 14630920282) (lf 5570207763) (lf 5570207763)) (lf 62126769446953) (lf 990906280989769924) (lf 7181262891)) (node (node (lf 7969822186296669536392) (lf 126456320278586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184537) (lf 47834259308566) (lf 1925339)) (node (node (lf 106113677910169) (lf 138553901154406) (lf 106113677910169) (lf 106113677910169)) (lf 105565935583390) (lf 123709890977949) (lf 3309861))) (node (node (node (lf 79790579942186610048679940) (lf 10201653272) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831894059) (lf 127007083520195) (lf 106993846205060452603936802)) (node (node (lf 83417800140907063963435012) (lf 98966247473176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 53331750412361) (lf 8389533773)) (node (node (lf 6241361947) (lf 116561655005256) (lf 6241361947) (lf 6241361947)) (lf 35738222026805) (lf 136903762043033) (lf 141304224555201)) (node (lf 6644097059) (lf 141300197728417) (lf 9298167940976408625308) (lf 3178821))) (node (node (node (lf 1679517) (lf 14630838362) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 13490512069) (lf 16040911015)) (node (node (lf 2080579607) (lf 105564391079976) (lf 2080579607) (lf 2080579607)) (lf 101716973625493) (lf 8855446076609906933904) (lf 61030076833839)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (lf 95507501207548606221221916) (lf 51133398212635) (lf 3326211)) (node (lf 88255274414894044026257412) (lf 6644359235) (lf 123710025195735) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 12885991488) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 117111478853827) (lf 123710025212113)) (node (node (lf 1187857) (lf 12080783412) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 630859) (lf 16712081577)) (node (node (lf 252219172996677640) (lf 126455917625396) (lf 252219172996677640) (lf 252219172996677640)) (lf 35737953542169) (lf 121510599237781) (lf 1153054011731607728)) (node (node (lf 1318945) (lf 128657893703776) (lf 1318945) (lf 1318945)) (lf 35738356244511) (lf 53332555767885) (lf 3211543))) (node (node (node (lf 1613957) (lf 15704563818) (lf 1613957) (lf 1613957)) (lf 252227970163589156) (lf 47833655337027) (lf 9445746397716005126304)) (node (node (lf 5570256915) (lf 15302008932) (lf 5570256915) (lf 5570256915)) (lf 106114751783085) (lf 5302214727) (lf 7584178277)) (node (node (lf 50031738724379) (lf 138550948364346) (lf 50031738724379) (lf 50031738724379)) (lf 1116998273120665752) (lf 122060287959190) (lf 2072701)) (node (node (lf 123705863938201) (lf 16644964464) (lf 123705863938201) (lf 123705863938201)) (lf 292768064666533936) (lf 123709890928845) (lf 3162411))) (node (node (node (lf 7379382255801213173892) (lf 12080701492) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082665643) (lf 7896134315035445444742) (lf 6778560549)) (node (node (lf 117108257235091) (lf 116558433779736) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 62128917192781) (lf 13429734147099646853164)) (node (node (lf 4093878293) (lf 125357748158536) (lf 4093878293) (lf 4093878293)) (lf 33539064504365) (lf 136903762026697) (lf 141303419248833)) (node (lf 11476983971) (lf 7121298999747529801888) (lf 6510338139) (lf 3211591))) (node (node (node (lf 385041) (lf 15301927012) (lf 385041) (lf 385041)) (lf 11879686315) (lf 13490495625) (lf 16711999717)) (node (node (lf 5838725143) (lf 119858042454056) (lf 5838725143) (lf 5838725143)) (lf 101167217803412) (lf 5704933395) (lf 7449927727)) (node (node (lf 6375612447) (lf 123159664394326) (lf 6375612447) (lf 6375612447)) (lf 139101174472891) (lf 423388948615217178) (lf 3195149)) (node (lf 99517413499043) (lf 13624713411) (lf 123710025162911) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 14228168788) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 125908377182403) (lf 141302345490649)) (node (node (lf 663569) (lf 12886089792) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 630853) (lf 1080990369708572840)) (node (node (lf 119307280507029) (lf 138550545711156) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703145) (lf 120960776315028) (lf 6577340466)) (node (node (lf 53330676293663) (lf 126459138850916) (lf 53330676293663) (lf 53330676293663)) (lf 532543) (lf 68725987057693) (lf 3244315))) (node (node (node (lf 319495) (lf 2031749) (lf 319495) (lf 319495)) (lf 252227970163572744) (lf 56630687899719) (lf 7181475939)) (node (node (lf 1220629) (lf 15704662122) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 14027448523) (lf 8389484645)) (node (node (lf 10404368998033204142098) (lf 119859653066816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 32439015923739) (lf 119311441764553) (lf 16980353213)) (node (lf 8264866511433774596240) (lf 292766964886405152) (lf 139103322218653) (lf 3211569))) (node (node (node (lf 630801) (lf 12886007872) (lf 630801) (lf 630801)) (lf 129204361715875) (lf 44535120453701) (lf 1892455)) (node (node (lf 117110136316053) (lf 125354526933016) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834773) (lf 132506252353743) (lf 7584211051)) (node (node (lf 12684861595) (lf 16644636744) (lf 12684861595) (lf 12684861595)) (lf 68723570860061) (lf 123709622395033) (lf 1157561459784024256)) (node (lf 55528088969251) (lf 9445602264933327044768) (lf 6510338127) (lf 3342667))) (node (node (node (lf 647215) (lf 15704580202) (lf 647215) (lf 647215)) (lf 12685025453) (lf 50033081294923) (lf 16175128777)) (node (node (lf 118208171548823) (lf 128654135607336) (lf 118208171548823) (lf 118208171548823)) (lf 34088618967062) (lf 6107586627) (lf 131407411994831)) (node (node (lf 6375596055) (lf 131955757547606) (lf 6375596055) (lf 6375596055)) (lf 106115557138605) (lf 14967070923) (lf 3326221)) (node (lf 125906229469349) (lf 46734143692867) (lf 1008928926708973726) (lf 1187845)))) (node (node (node (node (lf 1089541) (lf 14630821978) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 125908377247941) (lf 141302345474265)) (node (node (lf 1712273) (lf 14228267092) (lf 1712273) (lf 1712273)) (lf 62126769446959) (lf 14832738507) (lf 7449960523)) (node (node (lf 119309428007061) (lf 117660227125306) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280873) (lf 1761367) (lf 140754200232120)) (node (node (lf 53330676293657) (lf 138553766936676) (lf 53330676293657) (lf 53330676293657)) (lf 516143) (lf 105181121517887267174711324) (lf 3277089))) (node (node (node (lf 1368199) (lf 1187847) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 98530627489893313900199942) (lf 6913024067)) (node (node (lf 29139004497941) (lf 2031761) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827363070096) (lf 14966972619) (lf 8389484589)) (node (node (lf 1286173) (lf 128655746220096) (lf 1286173) (lf 1286173)) (lf 270248416591036442) (lf 136904298930391) (lf 141304224751841)) (node (lf 3422855203) (lf 106115691389089) (lf 8265136760400524181660) (lf 3211577))) (node (node (node (lf 1679505) (lf 14228185172) (lf 1679505) (lf 1679505)) (lf 1417261) (lf 360328107062231048) (lf 56631426072614)) (node (node (lf 7822230220957683957892) (lf 16644243480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 252230719546621972) (lf 132506252353737) (lf 7584211023)) (node (node (lf 14832378013) (lf 123159530176596) (lf 14832378013) (lf 14832378013)) (lf 68723839311917) (lf 9150593986187843141784) (lf 3219847)) (node (lf 55528894308389) (lf 5033730115) (lf 6376087631) (lf 3277149))) (node (node (node (lf 1695889) (lf 2031751) (lf 1695889) (lf 1695889)) (lf 3288719403) (lf 12175328513094859710530) (lf 15503794345)) (node (node (lf 1253401) (lf 102266661453876) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 51132995624981) (lf 1080995317913600174)) (node (node (lf 12819112095) (lf 125358956118106) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 53332555817037) (lf 3260687)) (node (lf 8412526037914533249156) (lf 55531042021443) (lf 1843297) (lf 10201636888))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482723845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751782947) (lf 97926681079912863791333380) (lf 53332622835744)) (node (node (lf 1695903) (lf 11274616849) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 1053955576194228418) (lf 16711983273)) (node (node (lf 18143619751945) (lf 119858847760436) (lf 18143619751945) (lf 18143619751945)) (lf 4362543129) (lf 414377900465750036) (lf 62129789599792)) (node (node (lf 12819095703) (lf 138553095848026) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 51133398294557) (lf 3277077))) (node (node (node (lf 1122437) (lf 15435874309) (lf 1122437) (lf 1122437)) (lf 31338833174565) (lf 8412670172896167501956) (lf 9445746397716005191888)) (node (node (lf 1812127763) (lf 15033171985) (lf 1812127763) (lf 1812127763)) (lf 91880723694654925561987088) (lf 5436465227) (lf 58830516477995)) (node (node (lf 7969822190145161576584) (lf 128655343566906) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 51682885550102) (lf 1925307)) (node (node (lf 123705863954585) (lf 131957099724906) (lf 123705863954585) (lf 123705863954585)) (lf 105565935485086) (lf 121510733455565) (lf 3162407))) (node (node (node (lf 79791760533807327459983364) (lf 11274616839) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 58827831861283) (lf 127008023060679) (lf 1876069)) (node (node (lf 83418980732527781374738436) (lf 102264782405656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 483379) (lf 62127843434569) (lf 8389533741)) (node (node (lf 2214830101) (lf 117661166649416) (lf 2214830101) (lf 2214830101)) (lf 35738222026797) (lf 123709622493385) (lf 141303956250849)) (node (lf 6644129827) (lf 106115288670369) (lf 1826911) (lf 3227973))) (node (node (node (lf 1679533) (lf 15033171975) (lf 1679533) (lf 1679533)) (lf 401453) (lf 14027399367) (lf 15503777959)) (node (node (lf 47830836387863) (lf 109962437656616) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 5839167571) (lf 7449960527)) (node (node (lf 2214846491) (lf 16644735060) (lf 2214846491) (lf 2214846491)) (lf 106115557187765) (lf 50033349713947) (lf 3350935)) (node (lf 95119098552483) (lf 6644392003) (lf 123710025195727) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 13422362629) (lf 1204359) (lf 1204359)) (lf 6912548903) (lf 125907571876035) (lf 141302345490653)) (node (node (lf 139273) (lf 12482723857) (lf 139273) (lf 139273)) (lf 12819226791) (lf 5436448837) (lf 16174882985)) (node (node (lf 88520954929301) (lf 128654940913716) (lf 88520954929301) (lf 88520954929301)) (lf 31339638497305) (lf 119311307415701) (lf 811091)) (node (node (lf 35736342749213) (lf 131956428636256) (lf 35736342749213) (lf 35736342749213)) (lf 4362592315) (lf 68725987057749) (lf 3277079))) (node (node (node (lf 1105927) (lf 16107044869) (lf 1105927) (lf 1105927)) (lf 216195324652584968) (lf 56629748359235) (lf 9445746397715736690848)) (node (node (lf 10134659219) (lf 15435874321) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 6375989323) (lf 8389533803)) (node (node (lf 50031738740763) (lf 109964048269376) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 118761685827734) (lf 8389369917)) (node (node (lf 123708011454621) (lf 138554572243056) (lf 123708011454621) (lf 123708011454621)) (lf 292768064666533920) (lf 139103322218709) (lf 3244331))) (node (node (node (lf 7379454313395251101828) (lf 12482723847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204361732267) (lf 8486430125394151096454) (lf 55531914428452)) (node (node (lf 117110136283283) (lf 117657945423896) (lf 117110136283283) (lf 117110136283283)) (lf 3959840787) (lf 62128917192777) (lf 13429788193593710182444)) (node (node (lf 6241361941) (lf 126457259802696) (lf 6241361941) (lf 6241361941)) (lf 33539064504349) (lf 119311307448473) (lf 1157563659344281792)) (node (lf 93469629776035) (lf 9445602264933595545776) (lf 53332690001999) (lf 3342663))) (node (node (node (lf 647185) (lf 15435874311) (lf 647185) (lf 647185)) (lf 11611234469) (lf 14027399305) (lf 15504023753)) (node (node (lf 84023517438318590189256710) (lf 123156577386536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241058964) (lf 6107619411) (lf 132507192090855)) (node (node (lf 2080595991) (lf 125358687682646) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 414381199000682522) (lf 3244301)) (node (lf 125905692565667) (lf 13624729795) (lf 122610245099727) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 14362001413) (lf 1597587) (lf 1597587)) (lf 96218610196643) (lf 117111747322053) (lf 123710025179297)) (node (node (lf 1187977) (lf 13422362641) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 761933) (lf 1117019166727536808)) (node (node (lf 119307280507017) (lf 105565599039546) (lf 119307280507017) (lf 119307280507017)) (lf 106115288703129) (lf 118761551593620) (lf 17249018073)) (node (node (lf 35736342732825) (lf 128658162139236) (lf 35736342732825) (lf 35736342732825)) (lf 516155) (lf 68725718556749) (lf 3277083))) (node (node (node (lf 581639) (lf 16912449541) (lf 581639) (lf 581639)) (lf 12416524455) (lf 47834057990211) (lf 6778806339)) (node (node (lf 29138736029715) (lf 16107044881) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 14027448519) (lf 7181475917)) (node (node (lf 120407194837147) (lf 123158187999296) (lf 120407194837147) (lf 120407194837147)) (lf 279256166205636650) (lf 136903762043093) (lf 141304224522429)) (node (lf 8265006124671624773776) (lf 106115691421881) (lf 139103053717709) (lf 3244337))) (node (node (node (lf 9887797121271134814212) (lf 13422362631) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 837765199746654370) (lf 40136939708425) (lf 56631493189671)) (node (node (lf 117110136348821) (lf 126454038577176) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 123709085556937) (lf 7584211047)) (node (node (lf 14832345243) (lf 138551887888456) (lf 14832345243) (lf 14832345243)) (lf 35738221977645) (lf 136904298930329) (lf 3162371)) (node (lf 55528894275619) (lf 9445602263833815416992) (lf 6510338079) (lf 3178833))) (node (node (node (lf 9961593105864873607174) (lf 16107044871) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992677) (lf 58829979623499) (lf 16175128745)) (node (node (lf 118208171532435) (lf 131952670539816) (lf 118208171532435) (lf 118208171532435)) (lf 30789681332246) (lf 6107586579) (lf 131407411994799)) (node (node (lf 6375858207) (lf 16644751446) (lf 6375858207) (lf 6375858207)) (lf 106115557138589) (lf 999920078253801626) (lf 3162383)) (node (lf 125906229502117) (lf 55530236715075) (lf 1008928926708908190) (lf 1089553)))) (node (node (node (node (lf 73733) (lf 15033171973) (lf 73733) (lf 73733)) (lf 1035923583082487942) (lf 7822338331541218279556) (lf 123709890961569)) (node (node (lf 1543675923) (lf 14362001425) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 14027432133) (lf 7449960491)) (node (node (lf 6789122479188201341064) (lf 119859250413626) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 52232641470487) (lf 2072811)) (node (node (lf 87045020344130017658339344) (lf 128658296356966) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 516127) (lf 123709890978005) (lf 3178789))) (node (node (node (lf 1630343) (lf 1105937) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 98531217785703672605851654) (lf 6913024035)) (node (node (lf 46731190542357) (lf 16912449553) (lf 46731190542357) (lf 46731190542357)) (lf 434227) (lf 14966972615) (lf 8389533797)) (node (node (lf 2214830107) (lf 131954281152576) (lf 2214830107) (lf 2214830107)) (lf 279255615845777434) (lf 123709622509721) (lf 141304224751809)) (node (lf 6644080675) (lf 141300197744825) (lf 9298167940976811344028) (lf 3277117))) (node (node (node (lf 1286277) (lf 14362001415) (lf 1286277) (lf 1286277)) (lf 3288703019) (lf 40136872591368) (lf 60480052314150)) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 270245118056103956) (lf 8265082710607389065360) (lf 7584210991)) (node (node (lf 12684861589) (lf 125358553464916) (lf 12684861589) (lf 12684861589)) (lf 68723839311901) (lf 1794139) (lf 3227907)) (node (lf 55528894341157) (lf 5570601027) (lf 6376087583) (lf 3342685))) (node (node (node (lf 1302663) (lf 16912449543) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 120410282221763) (lf 16712081637)) (node (node (lf 18143619768341) (lf 105565196386356) (lf 18143619768341) (lf 18143619768341)) (lf 4362543157) (lf 46734814781461) (lf 1080995317645164718)) (node (node (lf 14966595743) (lf 126458467762266) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 68725987057755) (lf 3293455)) (node (lf 8412526040113556504708) (lf 46734412161093) (lf 53332689952801) (lf 11274616837))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183c2b985f695f303540944af78136026456283d695eb1abc45a4af38e4e22d2578c5c300fa01e42d485af0bed2bbe3698aed8c761962575c079108201743fc80f9002e02bc210851695d30afc16c4ae5816a2b92573c0cf05dd0cae19580d506592b961f9851695c7027404d870c8b87017402c85c30ae616f2570c5450f012b7e06082dc95b31a1434888ad11122b563198a3b841e196a305c4cf0c01170e2e18ac7113a15e4305860f0bca229427488bd0e3a2b544588a3b111a2b6445888ad15bb18cc56dc2bf0e292b66343888905fa13a415f820f15ae22541928a7d11092b5e1ca82f294770bf43c08a35063a221444a8889147622b4342889900862afa51dc20f09d218cc51d88b90d16276c44c4ad58ce619b445c88ad15a71ab45664ad183ba0b62567c63b159b1c7c45a45c3958e017402c85c50bca170a0a3c1470c052b2e10788889593139c53c4ac780fa01e42b985fa958b0d0c3984ac386ce0ea2560c1dd14092afe336867f116222e455ec20f15770a941194ab9833a180a55bc4e715592ad615f82da9567139c2804ab1899e2abe2e48600955b03a42914aab89ce100c2824aa989ce140a518c19d14612a9e3708658954b0b1c17a4aa385e608941d64aa187ee10b422f4a9f89e21d6254ec0e915370e2417a4a39833a28e254cc7210bf52a5e107865c952b13ac27689c8952720f43fa808d017202fc4e44a918e1a19cc3804a8f858e1c523adc7ef0eb51de63bc8076951b03a42924a8b857e0bd2544c19507260eca543c6e10cb52a1605e82da95070d141d7476b8ed6015a540c6ad117129fe2738a7d8182140a4e5c2c50eb31d644e54a7b870e0d0c1e94a79886a148253bc35b0e6129d606082da8487090c123856b0ad204b4098847b08ee2722539c0c103ba0c3c16e47d18fda1f42212c3ed09361092508c37d142106be0d785b50c5529c6251841e94df128c2124a6d8132027445088a90a7a18ba535c30f00860432534c72114cf17344c24a658642297e0d8812694bb0de41754a4b8bd6189a524c41b0a9e26d251fc4470a5d28e61c483ae9457186c0934a29947220aa512c3c505d527c620d85168f030c7c38e445b9066116c4f887810ff6289452749f188b620cc4f88301145527c6419845b100628fc405874b103e1c5c17e87810ff6037c3fa87f1003a297c4f88a28947f20cc22d83051457297c3ff4a258a8a28ac40b49f18d0a19e452e445b9066116c525880288b7116c4f8880b144a28d43c08a2b0ff528964f8880b08b61e043fd831f01be1fd43f8801d0e96207c5158a5f0ffe2894514c04f024a0354524881293e3116c4f887810ff60c7c515871c944b19e45148a2493e3116c1d58023003e27c43a38a6493e31c5c3c087fb063e037c3fa87f1003a288c53188130ea603544f88a5f024a146c236804e9457154451f445b902e1e043fd831f0a8a1c7406f8a2b08b529964178a5f14c21ffa531c6730cfe2972515c023003e297c3ff8a2b105e298615282349457008c00f8a2b0461297e343867b14bb208c506882694b710d432c4a4b804600845254a5986960ce252bc315144d29562d78738943300940108a1894a70d0c1744a1586ce0ba23c0ca1510651d9e03b87670f0128560748a1494a30d4419c4a31899e181a516c4ef0b9215aa50ac81701be28b45188a15149f0bf438e4a31946214f429b881f10262924183880a949300940108a489463009400f852f085228c434883090ffd28b640b8a2d142b14dc409853d103e00940108a150a1128b640b80df0a5e10a4012801f08be203c5168a24949b0fac2274a498e7e286441b445b90161d24417874b103e009400f852f0852292440784cf08b529262978429088e29244134a4b857e0b72524c6d7145a197a523c6d7148b18cc32c4a43886a2906319865c947f288c4094a3d8c6628ee36b865a94731ad44114a37851e022a512c023003e1a445124a3586321c72519c5e50a5928c622f880e8cc31b843304a2f882e144a516c67914591e463f68790945719cc3468a2b104d28b641386911457083c3ff4a29841e209a3c9c7ef0f251c161d987050c0d289e15b83d4944b08c43ff4a23804a008450f4a21883a01a250fc4e70a0928761a58730943710442894a198b1e142250bc5370e3927f6012802113f928562bd858f10361c8441b4a0d8c662832509c5f10a6128461bd8068941f1cfc38e4a0d804a008c3274a0b862a0d9c0fa82e8941315fc3984a0788661962502c6330c9d280e011802105b9280622389fa93ff18ec38a45d989de176421d852093fb13a428249fb8a6a14ba4fcc37907ad1ec63f487b093ef0b041a882d893eb0c0416e49f38806193a4f8c0d5063e1cdc17549ef8aae1c724f6c5370a5927ae15f82db075e27a607f82f493cf1f443f687c493cb148c07488d293c703b407589c293c302d428149df816a0b724ebc76b13ad277607482f493b7100c28049d9841e0bca4ebc6c300ad275605d850293a7194c34381f88ef31de43b6c0570ebb1d743b649d18da6196a4e7c6ad131927363ac80bb13971d5c00349c9800e015c3ab87ed0ed5271e3f68756938b100c4a549c38422084c4e0c00700ee1d6c3f78778937f1de403b49bd8d7e263a4ddc1d10ca526e60678516936f07a417649b581aa145a4d9c0d701aa01a444283071129) (ReplayFast.packedGroup 6 0x1fc00d403f807e006a01ec03d003500e601c801a805f00bc00d47a78fe2006a041c083003500ee01d801a80af1f0c02b40078f86001a03bc7e100ed1d8e3f087628f131f843c447718fd21dc23b2c7e90ec91d863f487608f471fa43dc475f8fd61d7a3d0c7eb0f451e163f587848f171fbc3d0477f8fda1eb23bec7ed0f4d1dd63f6878a8c8b1f8c32240778efe01da3b8c77d00ed015e3ba80568edf1dbc02b47658ee2015a003c765000d1d8e3b180068ec31d84003475f8ebe001a4f5c30313d52afe1828abe93c700cc4f149c3806a270a4d9c02913651d5e01187568cc318ec33041af8e8a06ba077c03301dd0aae04982aa8553024c154419f8122067a0d1c0910345068604881a0818f008406340c980420322153c093054d079601181e483c3008c0f041e38046078a10ac035042910f601b843c887f00dc21f4407804a101a204c0250811134604a84d0808f007c0234045803e0112269c09509a5031601080c497370c6450a42bb81360aea4fcc73f13f1293601f8a4c94e300b45384a6f805a29ba272c09d09c9114601f8450889b00fc226444f807e113a211c02d0845013e01c804e89bf027426f44e3813a138a270c09d09c1036601480d881b700a406d40dd8052037215cc09b05710af604d82bc836702640d9404b8072012a026c039009906d604c81b481f300ec07c421f807a087a10dc03d043503ee01d80fa883f00b420f4201805608020dbc099036d088601e8220843b00f410e4421805a1082213c02d084d07fe01581fe83f700ac0fd41fd805607f20fcc02b03f1121e24d8486884b00b421247578c6618f431f800703c61d5c3f6879e857709b415d4b99833a0c341d74b978092049a5cacaad11992e4e4b289690d7e1a1c4af4b91860627725afcb5f12c92e3e0248128971b176c4ad4b8b82a20f423bbc77700ed2d5e21a8b56971310d45764b6596ca259a5c3c46108c60f6c2044b858b2a0d8c3984b83817a0d8c16d4b81829e0b6a3b9c0570fc21dca5bfc5db09de14825bec57f12b52dae15f80e906060bda5b2cb650d0e2daa5bdc63312bd2de635789688eb71d6c00347b5854e1d7602b875d0f691f1e3f587c696ef02d416d4b758e262ab25b9c0e911992dc635a896296df084431f865a96db0fcc3274b6b92be1afc391896896c72d8c4b24b69831a181a5b3c6ad12c52d5e5ab865896cb1a344b24b638d7e25a25b0c70f0cb52d7e357896296bb25945adcb5512d12d66277895a96af1c3c292436786ce0f323e5c7ed0f952d5635f895e96a70b1c1cb8338874b061c0c589ec87470e9404283a296a31c4432c4b4f91de263c4908b4d854a0e3c1d645b58b7216dc03445b38b6616d40344b4b8b9e181c254852096930bb4174815f01b52d1e493834b12792d16163838905e52d0e22a8600946f00f451b4b41805200b428b4b3f9236246448f8b3d89d2276a59dc2890e192ce629b8514966b18cc31a899e8eef1fb43bb448787da121a599c029005a1462594c2c105b12c962de8721165222e42de867f118222b43928b24960319fc4564acf8b7a1c8456788bd1142016402e85370a7a1712567c8c10b7a15e4567888d0e522b1c4484acf8b7a2b3c2cf88a9117a170c450852d15e22bec4428517166614ac4608b01166a2cde3a48a34966b22540ce83070e5222441a583ae9603230421488b916020bf418c831d112a22240ce82a507652c061768b010ca222b2567c5c3117a230404e809900b201742bc8acf0b892cce1cb8b2e966318ec3708a3a965f1ca44484b2d83ea194a595c1f504792c9e59388c0965323042de8b278d5e1c9445a4b258d6a22d2548c4cf1503067430445bd8b7a22f2536c1dd05b916f65928a6d0b7a22b438f88b51502027404d807b00fa2a4258dc68d16352c2604e809b16112c963998a6c95c71d1c45e4a6d8b860274536809900b201745714b23915a2c863a38b0295e72bcc45c4acf8c5e1d1c3a58895159e22e2579c6af15e52c7e39388908b7b170c04e8a6d0132016402e85bd15c7170431788bd0e9622543a388b9118215e4567ca1d0d5e2bcc44845bd8e6616f2380c4490a5516f63808a6d114a170c04e809900b201742bc862f0b7a2b8c45c8acf116219bc44c809d013218bc4548b1d8b9a182a567c09d013218bc45486d7013a025c2e6860b1132106c2388429159e1962369c67f11721c7c45a866d116218ec369866d11621a1c58dcacb0cb52c4633f88bc94db170c58885fd0c3a2c6c53688bc8e0301ec03e871f0dfa19ac3804b1b917a2c442ab8885114a2c662778b178bb62ab24fcc09b01320c644fc4b158e220bca3bdc77b00ed2c4e21a8a8c9623229402c805d0b7a2c442a888bc962322a444288bd0a6e2284587c4ef161b17245564b0b8e861c3257dc0791082035406780f895e3026404b831f0aa22be2575c4ef15592b1e1a88730938f001c4e387988b872b1c2e18afb15d6285c45e4aeb95f62bc446085c30af22bac45e4b098da21c32575c53715d614bc2148b01115a19fc3368687117222c44448b078dae2c16107865e96031afc45c868d0ce622244588633152d2bae29b82fd01be2c044568b0515d60c943c0889514ee2232582c68b16071afc45c4b018cfe19b434388b91162222436b820f05ee2bfe388865a95fb01e44208113015e03e257dc07d00f2)) (q (ReplayFast.packedGroup 6 0x4fe1a282db06722e641d7813f0142059c09a80c70f0a1e5243ec71f130221f43878c0d182719b44bf4c11872e0bd2606c6e10d0a196421a894890fb148c5f9887c97f70b0427c84ef17f61ffc4238c0d11ca0e3c1a287150a420cdc19c8b9907ca071c09681310eb21e0c0638c0f85fe0b6a606cbf3155a230a605c783018d2fee605866d17f618ec606867f1341303627784f90a42148c31d882710de22bc321864109de1a144a7843117d61a840988570981713bc2908c0b086a19b45ff4c0b8d0a1c7c4a84c038e3e269a5ffc71f133d27f63ae89b113fa244a5f5c0070eb21f3c3c1843f0c1616042be8beb03b21daa4fec97711f22f045ff8991130a1c3c3b0863b13461d84290852313fa19ac33789ad12aa133c303870702d20a6c6014c09882a0fc2601c8bb10f620cc335866f135a255430584310b0215f44df86b30ed927f636a866b13591d765e0832f13fa1d74478890b12de25f416084ef1336300c49c8c07871e0c2c602c34515462ca2601cbf3155a2352600c29b0e0d1d76197875d13f92ffe5fd898497fb0e6c1cc877897f70b045efc4ef0e292f1e38f89808ec31c7c4d4475d89f22f043ae897911d6205c44f885f12d624144b681dd05821c7c4b986350e2a13dc27a839706020bcc17a8b2905ba081c1a7834d0ebe1d643b787830afa031c07f8602855708c415582348ebb13e45e3881b10c623b4483898703ba0b0438f89810c6a1c5427884f3072e0c0417982f516520b7410380e9069e031c3b08786855709fc3ae82aa978f13bc5e38bde97f30d0c39c4bc789de2f1c48a8a8f0c6a2fde38f890e97df04c44e44bc789de0b045e388fb0e2a18d45e7c71f11e92f1e16084ef17de1c5431a86390c6e13bc29085230ad615a401b845b02622f1c5e74bef89de13e45f48bef0a452fd638f893c97e715445e94bf18e3e23625f7c45b03ba0b0427785810afa0c0455680eb16520b74063834d17db1e143b74beb858216042be876b069a0b7c594809f061e031a5f4c0950122181a5efc99317be24225f3c6350e292f962b58be50ad12f464c4896f0b9225f2452c8a50026003c00887b8891f148422ac60107ca12a42818501017611542478bd097870b0438a4a239446139c5e14bd3864a1c725e1c57b0ad212b45e949fd93fa2f0a59fc6ad135d27f65e089fd1242246c403884f124623f448f891d0af613a459f8501155215ac2b4845307fa030c05d8be58a42148c5ea816f0e2a04cc161875f0f2927f65e089fd1206242448588031096222c48389050af613a4280856b0ad2100c20283fd025a04c429084ad17aa1c54166875f0fa61dbc35c847c97ab18cc31c8bd493fb0b044fe895f12b225a44ad84ef0e2a18d45f1c71f12c52f3e256848d08f927f61608bc113fa208c435898912de25f42bd84ef0e2a1404554856907c202ec2458521179e12b45e8c4070f8a1f2c3ac863f087d2f3e5a1852093fb2f3c2748bc117a227f45f0c99317bf0b0438a8bdd8c6a2f6e38f898c97a718e431b8633006e1404554840301762f4a5ecc19f17af1d943ce49fd8af613a4160871513fa140455485690c6618dc31c8403017614845eac037095a2f4e21f80070f9d2f46274896d0af60b0438a85010c66100c4b88679128d2f3e4bd88ed12d60c0427381dd1146218c40d8bcd85821c5416e8b290c6e18e406180bb069a1d643b58bcb8b1a10142804bc988fa2f1e3af87d2978b18cc38a4bc39782259c419899111f221ec4cd8985125625dc489857b09d20b0442a8715155218dc31c856b0c0602840a080c10eb204bc3cc819e8f271e4c4df4855868a21525e0cbc112f6176c4b64bc18b9a17444b54a6994d226425dfc2c705e52ef628b83eb0a5d2eee4c8857f13092ee61c4834b07592ede419899110f622ec4d688dd0c0618040cc8193176b133426487789767035c1bb82ea976303a42934baf82fe06d25d6c2190cd12eae25f84bd07e12ea6030805f0b822cca5d3c03f007614ba5d2c6af11b527964f2896c950f18ec54348819102269c35a89989747133c5d0c04308c117ce2f984c10bee02140c486ff0cc614ba2fac02b00520bb22f9c5f5010e17ca027c097009d2e7e094846d009d2e7618283071185220635786bf132d21f607488d090f3145c0b0851290c300544304875958e21c635f890a90db019409c4869807e00f4334484d83962132432c1dd13ed2186067885d85da0bac13b81fa90b31084289485585820c2c568485187120c141d6484d84de07e2424c2c707120c144ec401b9062006a422c81910a9210640a8850907f2034426483990722122400c82110891fe641a88408fe320b441f47ef90221fc23f6c8050fdd1fae3fe87ec8fd320a43f547e3904a1fa23f0c8010fc51f0e40487e08f7320743e147ad8ff21ee23d3c7f70f5900e60138038805f1fcc01742bb803a1e9a045c2870575013e013804e8097009c025404d804e0132023c08f008d01160478044808f00c4023404580620112009c01301150046008808a801f003c045401b90f2006a42ac8610035214642e801a909b215400d48499102006a422c8690035210643e801a907f21d400d47f190b2006a3f7c84d00351fb6422801a8fd721c400d47e990da006a3f1c84900351f86428801a8f87219400d47b99082006a3d6c83f00350206040801a80ff) (ReplayFast.packedGroup 6 0xb0438e866d0cfe1a14602897f1306252446889ff099e182c02184fb08c51e2616087890c6a2f1a4e3c54517a51e260ee87150f1215044f989488f131c7417e864f09fe0b72369c6d3138e1e245f184e90af629f4622854517e1311638e8c3d064a23543368c1511ad30f660a8c408f130b041c7834506162e6419c8b2905b60ebc19b83ad140604b409881d303b2024414c82490f661ebc3c48773018e15f427485690e2a0f9c3af871f10e5271e6038c3d0a8a15044e3830f119a2354465867f0af630ae30588da938f0b046198a03185613a42bd87150ad629f43018643025a04c40978843138e067a615c2c11406257c4a28c2b13fe310a615c85b17d230ac621c66d12c130f6160871d187a13a42bd89ff14fa310419288d50cda235a620c9390cda24ea61ec95f0cda30544b04c078582301a369c8550da630f417e830f0e3a15142a088cd119630fe274857b13b530f60ee82c1187a0b0416e8a030e1e30fc2a28be917c603046204c3f8e1e0b0416e8a030e3a2f8c0608c3f064a220c620c843179930fe387889310a62f3261ec71509d22f8a369c2c10c6a1c5427486d285572ca41a7834d05551b4e3568965182a19cc4b045f391f623b42e688e90af613a45e788470ffe221c16087151866190c121856b0ad204b4098812f08ee11e43af876f0ef60d341cc83368393115436981c91326262448489910a6e1c745ed82fd0a6e0b0447781dd0c6a21f20e4c6d308aa07244858915120e2fdc47085f3122530e66198715154713dc3af45f38b9a222c42588030a6e1c7417e8aa303aa17cc47f8bf3118a0b1c1cb82f5177e30cc06f80e501c2083c105875f0a5e24343bd8429088e19cc23c86e7096624042678910954714dc31a86ad0c9e24441f986730d16144c48689010af22d0c55345f38d720e3c16381d505fa18d4445884b10061c5461984f70ebe2a8c1a486b70edd07263698455039230e42f9899d17ff1c7c4cb49df871e0d141d68b29044a2efa2f9c5f30b9a2f1c4c345f383ba0b0460a85f31362269429b86790ce61c744ab89af05fa133c300857913be2ce22f9c76117fe077416085370cf219cc38e82fd0a6e0b7405a8b390a2e16dc210801907d62ef429581890be617dc3348089043530e60e48bcf11f507263698455039223c447c85370e3a30e4479867318771ab447b4c3985fa14dc31a82c10dc21964214852f186f037c60841c98da6115416081c90b9a25f44c2863503ba14dc38e82fd10f92b96457886f0ef1072657281dd0c6a0b0438a864f07be0c0416e80a503ba18d432780250d721adc160887d165214dc1a7887b11761dbc3af8247040e0722572c97d133614dc572894d0cf230d660a899495cb1c7417e82c115ca26543398999099e1b5438382a512722fcc46a8397177e0bd4112860701fe0b72572c8ab10d6208c1608c2b13fd299e0ee887d8c9e2b9416e46d38da6264443e86d314cd30ce3208c3189ea1c52617c20d04122702616c5390a2521f636989910da611544d8887d122530ae27a84f70c761b841608a870cb2083410484330ebe1d9c3ac877b07360ce41a7834d0ed630a62be84ca90fb21f460a88f88997132c300487d90fa0e3c1a289a30cd6309e47c8c171359309615283ac8ebb1d7428a487d90fa2d044d1866b0cde22f44aa8941135a133c300857915db144c39c841d142121f629c85350ec2268c335898511f2191c27c8be9106623744aa89ad0086133c300887d0b0215f43e486b300ad27f61a681d905b121f6300857d170d1f163e587c48da7115433686d3122a307447d46d38a6e19b433f86d30b8e14ac214887d0b9a263c4c5871f0dae2bb44c6487d930625fc36b871f15da2602369c66d0da62384486871f1662243a3b3c4f709ea04bc4e046d3858214dc342866d0cfe1c745a0887d0af21b4c2da825d0e3e27f430087671306133c4a449fd91de1f3e60a898a8ecf0bf41608a030d0a19fc29b851d17d218044fe8bf90e1e13dc27a8c210dc22a1c32c84290a5e037c17a84a9006a0e6c1cc8767137e1f3c3ad843d0412133c47b4c21934e133c4a84bf98e2a15a42b589ff0c7a1224253812d08fa1f443b549fd8cda19fc5fd84cf134121f629b871d05fa2ce43aec0b517f20b6a22acbc10eba191c43e845512d2261c4c9891510fe20dc4bc857b0582123e273848f0e2911564fe897713fa244c5e089fd130a2644160864709de1c54290803712ce20cc2bd845493fb2f044fe895912d624144b684e9058215ec38f89730e2a1a842b449fd978227f260fc397177d301617e82c1064a24d41cb8c0493fb19fc3428c1f12062424483891113fa240260fc6850cda307c4ad8949159225fa60fc6850cda13bc60f898b14f2252a60fc4ef05821a143238c1f0a42148c22d8c20984703042bd8502984313bc01b8435128a15ec22a8714983f19b433f896117f626844fec57b0c1521f63ae8bc113fa21f44c3897909de306260ecc151349306e1078bbe983319b434289a514f2255a43ecbc110fa241c48284ef0a4219b4342890d086a24024f2cbf3118921f65e0832f10fa23bc4bd896d09de279449b8345061619fc5a749e597e6279260bc2a506160eb25fdc66d0d0a253a43ecbc110fa23ac5fd8c1585820e5c606c30113b12fee336897090fb0b0427c8bfb11da21f449a838f0616))) (q (q (ReplayFast.packedGroup 6 0x244c65a858f0e620d541a983971116212c40185d70baa0b1c17a8bbf01c2081c10583f8996b23142c7873106aa0d4c50e888b100632d465dc9050ba2139c55985230c0612543b2879d197305a40cf4cb5943a271c47f4caf8e4a243a623cc47039232d41808cae96fb163c5be4caf988e07246578cb591de32b44764caf988e07246578397132232d44ae82c106a22ca44fe82db10ca074c05a898912f632de453881f10ce0b041a88ac7092e15e42c5876f167225b42778715067204c4336875f0c7a262a65ac97b196716145634caf988e07241cb8cad130a32b465784f9192d32c60ae8128995f32b463e895a995b15fc563483b88fa1f5402b883b000d326e0b780a7026905de0bb85cf137d311e623855f0392326c47783970602229c40f8cab85820d44563849713fa32a66508145067132862cd87650fb9326e623855f03920e5c64d88e919420bf447c8ca5194f0c0c4614ca58aa21c72651c0110fc132863ff888705820d445c28b2905b62b1c19c833704c206ec05085930ede1dcc3b287a10f661e5c0f181350d6a01c41244c9b8602326a64ec0110ff1326e64d855f170a327c64bcb8505820d44563859313fa325c5018b2905b60ce419b81d301422fa43b6876f0ee6327264bcac70af20b041a885d11406325c44f8b771671325e5c28c96993f157c1608351158e164c4fe88bb1942327a64ecc730fb21e143d98c9c994320cc64b4c9f94062ca416d8339066e1db43b5876503a6028463987d90efe1e1c64ec07100e605bc0b380c704921abc303810b0086134a64dc30119332e1444d88130abe0b041a882f5158e0ce40b7859318e5325e2eb82c106a22b1c2c98c7306712fb65f680c68997164c2654c95816a1452649c6e1134532463cd89bf033e323e2628606991b02d459c4c8b8a6e15444674c898d460922643c41b0a2532160e989c8990713cc0538522990310542894c73858227f416d876501421e5c09a4b4b833e2d2a623c2c103920d441cb8c7d103e229c477899118e601c4623830b061e24dc46989c712da139c6404c4785820d4464182db10ca2b1c19c80c109fa26240b788d30a46311c4b64c8385820d440b9833898e723bc2af8c7299031c5456383370b2e166435181c704c61dcc3d9824898e7207c453830105820d4462489fd158e0ce42cb8c730f221daa63fc725131931f62c78ac68187030c16f4c738582312416d80bb0269275627689d488ab178429043f98eee0fe44df41c9839211546394c7b92221b5c4864c79921e1b544884c77817e0432639c72112290fe63b583f90eb531be2e88c4e88ab072422a87211325277e4c786d51319115622a8c6f11f6277c46f89b1061e31cc1cb81dd133a31d63368c1b134931ce18780c105820b72638c2070eee26fc3bd875f0ed630141fc4c19839a095a4efc8fb060223ec60c89df1285306647d89b118e207744ce89c712f217442738c1898e32ca447d89b1069a0d3c41b88bf10fe0b044e389790ba2139c1cb871509f6148c290848f07ca16343b582f3040e03ac3ac4c6f8e420722636c345173128fe2a18a3e98d70f8438a43f989d60fe42804c6987e6194a633c9410f6327f462482c114060e3c1a28c4d075a0ce419b8b2905b60a640dd80bb026a21ec3ca87970ebe1ec4628824898cb25cc4e388d898c71b5c49d4c619272310433f86d7127d317e4cc86d5132d317649e86d5127d316e31a897298b320644e387fc98af03bc17a4c5591aa271c4b74c5397d22f643014c5189d6190438a4c4f89ce148a626c345032a0eba3d1c0e911851e4e62482c1071e0d143c983ad06720cdc59482db00ea02840dd81350f2a1e5c3d087a30eca078c36082a89897139c38a4c4985820d3c06182da8f270b041c7834506720cdc16d83ad014204d413e879288ab072422a8bc98e4226c201ec013001e00f25cfc04308c527a64cd86ad135911560e4855f0e4225a447d830108aa171c2e8897913da037c1608c1088ab23ec22a8491133904fe160838f027d12463368c1c88ab23ec18088fb12d221544a181dd05822ca416e834f069a12441cb80b51182063422a88df0aa20c945cf8516892320dc45f86030c0e12442f9c0570fbe167222ac2c113d107260e484551226240c48489070af617342f9890b0d0a19fc480860b122117ce16385cd1096200c2bd84e90e2a140431b86390c6a15ac2b48601080a04c42538bc888ab11544c881c908aa25744bd84e90be5311e2a2871d0cda0c944c58849126d2f86122833e8be723bc5f085f313112f36336867f0f9f262c36b898e8be719b43e744fb83ba2f3222ac1c908aa13ec2f94c058b2216343b649fd858227f254ac2dd09ff1c3c27f864e89f713ec4b48987136217342bd84e9106e21fc160871514fa15a42b588df025a04c409785450912267438e8c450cfe0bf41c78345075a0a944d7478983a6076454a44fb858213ec4b386d3930a13a42bd85cd0e2a15a4350876089130f9c42a86350c721d6c003879b0faa067c3028489094e11f227dc2c109f617342eb85d512b61e244be8bc71146218c40d866d0d0a25fc4a4863b154e2a1c38a842f09da30ba27dc6d312b61e244be8bc71146218c40d82c109f615142a088d112920c3c06082dd05b6074c0ec834f17c61dac5f889ff18252fc627584ed0eb12f8e2c684ca89f7) (ReplayFast.packedGroup 6 0x13a42bd8243179d0fe647288470ffe221c2af82ff05820d141c78337165231341308792845313e40a381c901fe23ec39f88e5108e1ffc66b822911da0b041a2838f067204c4096833705fe2b5c59482db050207041308788845313e42af813f85fe04fa0a3c0ff0392051c50089690452301c4a14229906e21fc1608749135e0fe44c385cd09d215ec1148715176e15a42b5860b026204bc4ab84890d0a26721fcc749135e20dc45f887f0da60c041fc46d3875620dc45f887f058208a45f58b6912ae133c3058be30e0e181c2c8829b05421db4648839b02d21b4a5f5c6d5170f1c944d54b4b89ce1482114c837117e21fc160830f018221d416e81d103ba08a4634899c94031cfc39d872114022f5c1608931126a1734274857b0e2a15a43508bf494030b044b2898310ee20bc45b893f0b9a13a42bd838f068a0cdc1218c028da70c0417a4147858213e40a386d310fe20dc4c38a0112860e3c1a2830b16520b6c4fe83370672335c1d681d3025a04c414c87889403051c36989870b9a03fc0e48749135e280446f8551064a2e1c0278957099e0e5c1808c75188e237c16082dd016a2d2a5c3c0ff028e1b4c5b4c679183928063a489af0b9a20dc45f82c1061e21d44fe8a01170e255a500c30f05820e5c17a8c1501be03a44d28a0112f11ec6187887513fa1db2369c4f901fe072439f873b0da61ec45b48bd7871e2f261a28c1696d313e439f873b0f620b0449a880b112623242e68551072e0c0417a8c1513fa24ec33c804f125e133c5b481dd18812da606f82c105ba2ca405a809f069e0484063818d0f0e18142be876496972da409447b18582260c43b882f127e0e3c1a2830b075e0eb416d8b2906720cdc4fe819b053202840e98789818e1e0c3bf875918660922369c1c901fe1cec39f8cd7126a173449f8893061e27f443a82c114061b4c5c3892e8da7335c18782c10a9a19e4342893b12720774319887c8be724e43568bf489f7064c3bc414781fe13e416081c90abe0e5c3908cd312861d240a388df0aa20c9418082f505e6037c10789a50cf2013c63a812514b226720a3c9af117e157c27c82c1061e0bd417980df01d2083c4bc89a513da28042e389570c1627f41608a03150a17ca07fc0ff11f20c044c8814718fa259a0a3c99111f2051c6568984828f2e1427c8397193d03fe4c888f9060203fc4b389b105821b4c0e480ff11f226c44b38147117621ec41983f98baa175c62489fd05820e5c1798207041626fc60289d507f1051e47c814711f2259c2af8c670e8626b462482c10f12259c47c855f0f6231244fe88bb10660b0427d89550c16133c60286070f36067c1cd8a3f82d20bd227dc8dd0caa157c3d88c4913fa22ec43d88330582114c51f897709ce13ec2738521091e1c5460283e50f361f345a5843e8f1322ec43d883301820b740e881dd133631a4114c5090a0a16343c440ff996a2f2447c89b101fe051e60a89a281ff23e40e480ff0e86250442a866b133503fe07f88dd11f20b040e48755135a051c4bb853917ae28fc0278955099e0e5c17982f501be14b42978429097e17dc0bf8121016a0b740e881dd0452266c634845c97af0c0447c4a3f986e28fa0a3c3ab028e26125dbc58119a12d864d486351335051e16084ef0e2a195445d88330a420f9418084ef0a42148c4fe8147040a15f43b6879b0f9a2d2c21f84cf1972181a5a5c07316950816301860102d2067c2668bd681ff261447c81c919ae25043a1820513460b04187887513fa26b436b80ff01fa22ec4198b8712aa14d466a8579176e18041068b6117f103fe4d688bb10f620cc4bb84ef0a461c5407180e70c7e18f407f875905361dac2668706840b26b447c830f13fa21d44c288bb106613e41608655040a2fac5c3895497d730dc5004b87861e13e402184cf18522e7c300876f07e615e43e38519170e296605a8a6c840b26b418789fd10ea22ec43d8833058225dc27785230e2a148407180e707ca03fc03a829b17d6074c102822c81ff26b418780fd117621ec4198bb7176a15f4303876b01fe29643ac4cd7871e31b266ac513190e0fcc560899a99a70c2c09f414b899e182c0a58606828f0b041a78a85028e0b6a2f9c4970be53346096856a999f010c22f4ccd833e331e3b8879c997f054c05880d8996b29a44d84c4783ba26725c0c72111d92a16160834f170129660e982dc90eb0b041a78a848b27025404886088393072462388e1121232d44818593120e15fc43a89128b27311c0e48cb51206222c401890911c2157c65f88750b261654163839719961dac3c88a590612331c17a4a59858e0e5c66588c50aa22962665c3531993098c19b4a59918a0e5c2ca85931116200c3b587910e3a0b1c17e832505ea23fc64d8a58998f326c397833898031b7c6004cc587360e644df49e5898a10c42304875943a279443a890519870e5c163830913b921d629b871d05fa0e5c5df820f121a19cc3368875122127964f288fe98230b1c6084cc1871e32f265fcc47122532ee2a78c86996b238465a8309122632d4484858f1116200c47088c5060a23fc398835306aa271c65d4cbd869606741d74cb59212238448983970b1e222c42588030e620d4c1aa8cb5197a180c30084930ed60b1c17a8bbf01fe081c5f88502911b2234007801300221fb265ec90911c2)) (q (ReplayFast.packedGroup 6 0xc0417a80e918892aae160839706020bd438e80e9064a236229dc0c1155512ce390871f0c8e1d2c160866d096614ec2a4853d12b2339c4b989710f6313a44ff453b875614ec3598c15058222bc413886f12fe1ac4619839706020bd45df8c4501c2081c43a89c8896719b438f87b1058214ec36a83970602305417a8bbf1406253c457886f12fe03ac076820b040e30cc25989c08f6319e43428c350e3e1ab429dcc15133d0aae3a583ab135e20bc45b853b12a61c7c4d387b112ea271c46d830f008630544d0866d1332077431a82ab0802193a3d8c71f134e0b0466d87b117ce26625c0c5490e391ec666d871f134e27fc33689a08a7719e460a89a08347068c47c41c98bb62e020d7c5eb0a55068e66a853b039226b44d880470346171c41a88bd19e225dc0d787b112cd130e261862e95db27f46248cb88f630c0445d887b10660b0438f8721135226142ee85df09d2314438a86b31892190c3588bfd0eda1dbc3af89bf02622f821a7c9bf0d621ec20d7c5af0a660d3c0d7862b0c4e339428981b101b2127c00b84208ec300c401a886b03ba08c2263c09501261c1a1a7c53315d9068e0238955098e25dc3b088bb10660eac2fe871f13521acc358834f0a7e14cc46e8967061e21d402180c10f6229ac084879b02d2068a1a7c71f13521ac43908985058230cc45d887b106633d467c896709d21c54321834f19d21dac5fe86a70eb204c419f4cf9917a20d45764cf782b218c267ac8bd106a1c844c2871f135222ec43d883308f22bb44b384e919d233be321871495db16bc57644c792aa22ec43d883305821c7c39089a9130a1b54277871518661acc32186b109660d3c5fe876b0eb204c4263833e869f0b041a7812d067a131e35385708967131c21884790965170e2e18cee99e700a401688150b5e146a2e1c099013a170c318453b8a763352553c63b154d33c62ed8721130933be04c809d0c5d2076390881c99cf1c844b54ce58b5e1452671c7211145321e2a38c8699bb176c66c453b839226b44d882c1008e339446e81b10aaa33744bb853b12ce33bc4c284e90e2a339c38f8ce3135133be2d185e50c5533761608cdc99db1344675c0570fb533a62b88569026204b42c189c899cf22ec43d88331336077431b86390d820c0467340c385820d3c0614ce7858227f462482dd139b27343b54ce58582011c1878cdd12ee14ec4b380c105ba07744cd87210e3e26144d484e919c727fc670c66f134514ee29d87618ec2337e356899a99bb1d84390898509de1c544ff8635134619bc4cd4cdb89de3366390898299ab33544d6894119a30e3c66841c98392011a66ac30b128133461a28c248a7714ec643c5af190d325e498885512bd309e42a897c888f1c845e34409818229b20e4c39713621d144a08345184d011e0e480ff008e325c204874911fe0e3c1a5890911c228742bc858f0afe240c4838cc7118a154428983f319a219cc486867f088e242a669c4350cb21c3c2904cd18ce624343708cae998f0c4466044478c66281432d8225044e0eb2204cc97008e03fc445884b1006242447089110812171c2eb85d50ba224142238901099e3004648c777176b1b1c3e386c50ed51f1e2ca83550e61111e2a0852b0852111c583890c88130724023872d0ea60eac07f8911192e24244708bb5099e1b1c3e387071006222c36286bf08120a6c267884b0296182c303876d0e5e32440b38b528f8f24444848bb50daa1f1c4874cb5899e182c26586070b2a13ea3e3c60b0afe1c944834409899e010c5cf860b08c20f6c2ca858f08121f1c3b74bb592021afc342890a808f03fc0e48915192e1cfc39d891111c223fc484830511c20a9402384cf196a1c1a023c38f11c20a941d98195075a0d1c1a48cb71116212c4018cb50e0e13345da876d0ed2011c105823299731b043b64cb7862206741d942098c7e082432d4cb58daa2fda655c513193f0fb424d842099331b0c3b64c9781fe244a644c6410d9931fe274850098d319043af4bcf885a2f3a633c41b169f14d42894147813e03ba09fc5390a2903fe0e480ff027e207c45388ef028e264c5a78749126e0e3c6338c6912b931d666381a098d30c2c1a882c118922b1c19c83af0b0a165c0b38c7298cf13e4185838f06a2229c40f82c110aa262416d89f713fa32ac05a81d3196d2d3e09f81c901fe051c4c9898f072e2d3c4ae8ac70b0a1abc63f897a988f071c6444561958e0b042b08338969f13e41a888a7103e219c1608ac719960ce419b86c50d7e051465089890ed604c42b18715038e1d6431e866d13151e4e35f8988828f23bc197873f0e7624dc1a2830b169d04fe0a38793027e31f4474413f8f26051c07f81c9195a311c47b874911ca13e409f4c47995a30de47686af0e4a23d260ec6bf11e11e4e0a380ff03921e4c1cb8c1d0e9231f4656893112b60c2c64c4c1d958e163c5be8c1792ca2fe6357872512c52fd63298685083d2fae1878a748f27051c07f84f9072e32b43c94be38dd6281a5e7c4f10a412da635f88d49403008401182de8f270c0464b4789812a2ed2369c30105b5122635f894c87f31afc4ca42298d7e1b5c4ca414781fe0b040e4814711f61cfc472838f045223a41fc85c70ba223ac63688c30a8a14b406f82ff05e90fe639f88e5068a0e3c42387ff110e0b0419b83f911da) (q (ReplayFast.packedGroup 6 0x336e5fa882499ab1afc00d4cd1801a002c004868d15a21f8265cc40507fa272264bc6bf1049288e2e884e70fe600742bd848f0e2a288c2904c7382fe06da634c5330a29315e18f8c5581aa0baa624c4350cb9311621c843b138130f61bf838100d1308e2748c22987303042824c378e220b6261ac17f036520064548011001e200260ac63905861c52603c5370a55285618b8a1497fb060407c4be185ea0a1417b4aed89e210b42924a59816e0b1416d40bd86b60c3417082d9017a02dc38882c30c9e1b2436583f71391288628a851702c628824e8c63b13a1295632884a4949f0044009803a949706c40944a01805200b428d44d589aa292a3ccc52f0f1f12fc5264775812a023c23188968ee3176c4b7475789b618c22f9c2b507a51586274856a87cb02bc06c41a3856a1c32077c74114a9038e02380e300ea23dc1cb80ef158e161461b40ef8ffe221c2fe88f9034603ba0e3c1bb04c20922077c8e9108e1ffc443835105822b1c3638337067215e40a286c50d7e32843b287730ede158c09887870f4a1c540e381e30ebe27dc16f83e5016a03bc59c81010a4e23aa29dc4310a4106fe0df81e28393307447b407581c6011c0e4807483470d441608ac70d8e068c19c86c5028a3282248c6d7098d0d3e3a58bf283930d4416081c9072e280456386c7066e0ce436286bf0d5e05142488301069d1246035806d00de22ac60a866d15c90d3e160835113ee074c0a28a010ee61ecc1248281177d07261a882c10bfa21dc41788b7072e2b1c665833706720c040a284970ee61f943b78351058221944fb82db0d9a074c05086a30ebe30e46288ca083470d442b041678d5e26a203ac0e306a20b0402385fd135a0e5c56386c7066e0ce436286af060205141608351140227dc16d81d311761db43b587650fb21dfc3c3824900e201d414d8c01050231cc26882330b0a010c077c131025a031a071c0470346038c47d88f702ce03bc29e81c911d503be2e3834f11ca1c8417f88ed0bba177c2ed88eb14b223a41a2838f108e221c16082db018202ec17a80ef0f1e1dc414e83ac869f1cf4160839709221cf42e380df069e14b4475434f8b8e176c07488ed1186168c0d8862a82cf0b041a788e5068a059c2ab8549118623a40d0c30d14e9059e1a788e5068a0e3c16083390bfa0bfc16d83af0a7602d40a080a102ce339447480c103421e643ba8c568a7723dc1a788e5068a0e3c1608339066e211c2fe82db16520ebc1d680b5028202840dd826102ce0a7467288e909ce030438a81a10eae1e643be821515ad0d3e1a785570a9214f446188e9156e23aa1a7c73d0e3e23d41608397069e23ac38e82fd05ea037c51988ed0a7623a427489ff0e2a23cc31a866d11e114ee39e871d05fa14ea261c6ad11e10d3e39e834f0923293c17a434f8e7a03a45e988c28557139c47440e38346011c15580e30be60d3c261853d0e4212445eb893289870d3c39083010985296639e85af19ca27b452c810f0c55296639e85af19ca27b431580af02b20362261c491098617742ef8be114b2325c66882c11406224c429893903ba2bb416e878d198a030405d8c5694b30b0452c834505b602d46724a59927229646724be199a219b449d89fd872e306a29dc73d0a75130e66889348923176c5eb8934869f24fc42a89990cda21244d040e3869e26bc0718491133a077426189790e96171c16089c70e3a237c17e82dd016a03044b4852b10eb2ce428b85ad0ebb11942f1c3eb0841130e2ed89870bc2178c3a580e3092226742e3830103ba20dc45f887f05820b7405a851f12d2030457688df137e06c42618c008a3f167c28a40e3906e22fc43f85570a9214f42a988df12d225e40718956869f0d3c3ae44478d5a25ca1a7c4470a7a155c160871f0a3e0c3c1cb8a0310ea227c42f8ce712e617742ef834f04162efa28fc8cf0bb61c84468444786020b044fe8397088e280c28f82f5177e00cc0ba820b0d5a0b0428f874b11563154390897d0bba0d3a28fc71f17c1111e16085e30bc2176c1cb8a0305ea2efc019851f01d6082c1038715088e18d432088ab138127f6180866d0b8e0b045018875072e0bd45df80df041e14b44b848758bc617842ed8ce3088e0e5c17a8bbf0066147c075820b040e1dec63487148ebb1d7429e8cdd12e91d76180875d133207743a5871d064a236c16082dd016a030467289648ebb171c38f89a70e42260c2ed89750cda14ac4d084b388522a9a155c1a3055612cc2f9c9af17ae250a071c04309ce030418782c10e2a141408482dd10ea27f41ff83e101c63212259c4b317ae1d742f94aab8c5618c425c84e08ebb2f5c3238c3c8a7716bc3ae44b3980e24fa155c1a3008e0aac2598491133a2aac2ab85490a7a154c46f896912f214ec4ab4aab892226740ee874b05820e5c1808c15134a19e416e82f50e3a02d406f832511be0304074896912f22ce428b8bbd0b5a1082259c2c109661c7c55585570a9214f45fe86d50d661ab4263882310d623544af86b1061e21d43b7896f18a2139c627871501c6190c3af4bfd932e2364539896295571c7c3a582c115562f8436a86b30d5a131c411896f10d63154358830f10ea0e5c17a8bbf0ed6037c07082070eb228cc619897c97c31d2c4cb8c6503ba0c0416e80b5018233944b14aab87560b0455586ad072e) (ReplayFast.packedGroup 6 0x7440280090016003401382c70f86018441c8579140220542c287b9001a002400582c7160d0186014802b06e60bba013c02700c20e544064027804e007440282fd0be9017e2c28730804f0bcc0138834805b13a42c28502804f00744028061101a00a4006800b001200ac17682ef063a0d0c3f083ad041e0a94414867310610076030880d0052009c006800b00120bfc15f802d0ffa00741ca805f05ea037c090818d14ea20943e1405f8012003400582bf00be206400e8821005a1ff4030880d105a20d42a8881514461ee41ca82ff0052009c17a80df023e063453a8b078e521f0a416c00d0016002438d87f8904b003400580090e461ca441c8ba90f72316440a481d886a2c1a404c2a50d4f133c38341b786ae0b6413283ac80bf00340058009005a1ff43538061005a1ff400e81b701ea017c0148027024231cc29647f38a72145a0dbc02d0fe601844068395003a017c0db802d0ffa0afc17f8029004e04843fbc0df05e91fce3fe800d00160024353c5450ff10076030880d0012002c006801d10720d6c01687fd104a211429f82bf05fe00a4013839505ea037c090818d075d0076004800d001620944228b990bca1ee401687fd103a13a42e38061101a0e5415f82ff0fee1fcc00e87230e3e2024416834518661c5459483370c8609843538ce897330184406802d0ffa0024006800b104a211429f82bf05fe1c8c296880901be2a6a412c00d0016002401687fd192e14742ab8825064e1f84030880d173220e45a0c35b072a0afc17f82d905e608945a04c598b0a29da5ccc061101a0e54006800b001200b43fe8c970a3a155c41283270fc20afc17f8b9913b21fa25ccc00d00160024671871f0fe12d061ad83ac95070afc17f839301da0bd253dc1d9190929d617f838915052096014802700120494094881182f603ea0bbc3fd0ebd00b6006800b00121fe415f8061101a0bfc006800b0012209441c8177005a21020bbc35b14e900b6030880d14f60e4c1c8800900160034412883906b600b441082ff168231642a68819102203a415f87f70fe6007452c82d905ee2bb40dc875b02ee26fc2188bb094f70184406800900160034412883906b600b45cc8820904b0024006800b14f600b44108061101a31b44124a7b80c22034006800b00120e24412402d857e018440682ff005a342c06082db00c229ec406402d857e018440682ff001a002c004883906b600b42a48cf4805b0024005800d1072334440c802d005234342bc8a7f1a353436030880d06b60afc17f802d0052146c67aca751029334629e8b41102a030415f8061101a0bfc53d82da96671c74343832894f70034005800906b60d14412883894970d6c15f81a0904b1c8c3e14061801a002c004806119a2002c004800d00c220d441288411666002c004800d00562e6c3f68cf5168215443f58303104214dc40c85d10a9a204415f857914961f8402185d101d21fdc3f9801d0212336c17b8be113ca148c57680a5040e2702525c00d00160024346860b003520960058009001a00ac030883517361fb468e882514961fac0608d0d14f62082690c53d0a5929ee3a5868514f6204268fc20f16d529ee006800b00121a1c3f0804306060afc33687e9041e29ac11982db05e6063414b8a7a9a1b002c004800d106a34744128d1f1a1a1a143f74d1f80c2003400580090b9a1ca43dc4d0d8b1e182c33f883094973474412800b001200340158061106a2e6c3f682bf0fe6007452588210b1e34342a288190ba2123a686c83514962084192800b001200340148027025234340c6874900361a1440884cf0c11292e2ab8a4a9a3b002c004800d00c21ad439387f09a23086c3344cf38dce1dda66ec0a10265336e1cf80e505e93346391883880c3018464bc00d001600243fc481d8012003400588410a9633ca030c0090016003464b88391a221fb46688821103a01841818d1d108a308c4208c598a6e2d02030c0090016003464b883919a2208440e873f00c200ac3fe8c591a1a15642a88811102a15ec66e8cda903b0024005800d192e207441c4d1d901234661cb8d0f858e2772686c029004e002419289c7025204940d280fa99a3002c004800d1a221fb44048397058e3464668800b0012003439f871f105a1c7467183230fd2343c3f04cd190120e5c163800d001600246684a4b864a292a685c00d00160024420854919e5325e4048d0b192e34344024c97801a002c0048c970ff1334629e8557103227743f54c979a320b1c1a88cd1192d346e28b8840992f0b44006800b0012325c00d4a4b8052009c5254d198052009c17e83030ffa20d468bc5571495342e404800d001600244108d0d0fda342c5634d0d801a002c0048d0d0ff1345617683b705dd344e07685228f7f1d943df83649a1b00a40158d0c9a1f083c68782f29a2300a4015837905dd343e17e83010bea2012686c31905d931361c68c4c8bc30ecc0a483ac8a77178429d4d0b801a002c00485790b1e2ccc4204d098e2a19242804d078a7a34163a58a349a0703d40db4d018c6e18e43ac4cff8a8a33f6193871c99f71b2c31b8639139133e631687170c51334633f8cd11049325e64b80e290a30a944284cf58a922d0264bc687192d33c621a8aee99cf04a4092817b036d338e006800b001219b433988250d5a006a66ec4e713b5))))) (q (q (q (ReplayFast.packedGroup 6 0x11444a873f0cf6222403e807b00f227e4446809b013210241eb836d01c62242204c1dd05fa0c9444282bf15bd027604e88b908122b4c460409d813a34a42fd4409808a225408188a900f601e403e86bf0b1e22e43a48af705fa0c641918325111a222444282bf081102760228895013a026c36886d711721d2438643b584ce09ac1da49b3892e124c30447698baa323a2fdc6330cb516f646086bf0ce622e2022c045111217ec56a88b10b7a22f2382c6c10eee17844eb45bd8b7a19cc69845fb8b7a22f42fd88b10ce622e436a8acc8bf71b5c45c873b161116f60228889060a040c1d5809d0136230435f86b5117222d42de870d0ea21c5c33987190d1622c444c8633041e17ec37586ed072a20f404c8097011a1fd456b82f90cba0b2416580df085e049c3af888501ca1dea2fdc673163622c22e1c2990eed16f636886ef15aa22c22d1c3ef089d011645e80450d1a22e2022c8bd0e06040c1d586470b4601142de8885064e1514593878115a61d4a2dec0450c8e168c44e8395020622a403d807900fa16f42e385cd114a0c1c08188a90b86133c2018459085214c406f82f5058e2cba2e1c691113116f61838103115206741ca8704808b191c2d1889d020622a445085d109ce2c8432385a3113a040c45488a109ce088c04687f501fa0c9c69385591132133c201850108c601143618c050ed1168e08188a90d22226426785a3114216f44428551064e349a2dec5d1033a181a2d1cb250136025c03d805b00ba33d429b8b39084200641f5852f15fa2bec0ff867b19d5040e08188990b8622f42d188c10d0a2c8a081c8bd0b46230457a8af311220d2c2de8a93113a15241c785fb114233d459c83f3058e26cc69d82f5075e037c081852f0852117a4d9c3ab00f601e402d807d00ba26cc17f888c8bf72bcc4488af5013216f404e8a93113a152431485a3118201f403c851d0bf6147c05a834b00f60b1c5788c0f11192bc61d5805b00ba2bc44d98a9911092bce45e85a31182170c3a38af29a7701f403d8079152622744428af1111a16f44508b39057e2dda69cc35b156934de2778d2b8bb629e257ac5c31a5622522e1ca93113a170c2a488bc8b7b2a4c44e859f0b792a4e5498af50aae22f257acaf5112a34ac2e14d3586be34ce2cc8730963f165c1ff850095eb22f404c8a930aae025c2d188c109f22c9404e86290b8e34cc18f812701be2bd462788a095eb2a4c2ab85c30e8e22e42d188c1163e2bd2699c07b00f201f44468b27064e2d044444b278132025c02c8129024e02bc06e4b1f81322c9404e8a930aae18a42d188c100f601e403e85e5114a161450e8b1e85470a741514ae39a12101a549c8bd15262b8c442809d01322c9431685c7156d2c86556888495c72c8457188b8964301e403d807d164222942d18b2694c3010c1888a609a571d2c45e4b21952602642af85bd013a147403e80790bf618a438b88bc952722142d188c1013a026403d807900fa228456788bd0a7a34ac31487470bca22e44528b21115a13a42c286850cda1a1c44c88b111121b5c016850104121b1c1ff83f515252c862d188c1164234aa1aec35d0759168e2d1873d11792a661ca89dc8b47027404c85a30c5a170c03c807d117a14f454c4d3195a622e22d1c5a30b7934be0c986029a5b099c1d64ceb844208f2269cceb09a534ae29e85c29a53083c34688889a4f026404b80791a4b049c09480af01f5348e06a851496072c0c4604367813602641b34d1d9662249a68dc16114e2005c06d437186de0dc40344d0d8e621b141aa876a9a170a4c1d480870df933d629b8512954713d455141518aee1ca40bc81510271338e274871499a313742a38626992f1d2415a83ce990b132c3008603098a05243bc4c7380ae1f9c3664c378c9630da61ec18701f12ea606780d702752e9e44280110026003c3f54b99857e0bfc179458d899a16344124b49833616443014b2b94da0bcc17a820f01d2235a583c8e1121a23fc42488fc94db25c460d891c949f11ac5384a218136025c38d823c85470a8c3bc4009801230f2508c009149d28060048a20807b002401e40818012020203fc00900fd00ee004803a8107002404149d380122e9a01fc009007d16d600485b48b6700242d9483580122d22418c009142120a600489d280d3002403447f982aa04e211cc2390e7e1fe212bc26f04ad1eb60048828847320c441a87ad06f2002404082e904e608e415c48358012280403f80811069288e1bc83bd02b20baa500c37910620f3a434c15907a520d639183a88f5b1eb4418c3190ff11eb600487ad0e421ee43a1837900fe020441882b7056a1ce439185b50e3e1f0c42082e90fe213a40fd82c70cd627fc3f448318e860de439183a9079d20b618a8b2a90531b4436b88690fd120962e8860083ab076c0ea89c89043075c16182dc903303044064815886a13bc2e485208ffb010c3fe480589de2012406c1dd14da1c444f948058bb6148a3fec42f08bd17d627785c90a4512ae2c78ab2850b139c292421d8522087200ec1a90c51002e142800a801b070c0dc82d8801709fc1d64009801a002c004801d0ff1018616584ed0e2900ae30484ab09a500a604f89c8804f0fd44e4401d803a2014014802b05da1c6c00e8805005200ac17783430012002c0068027058e1f0c03088390e62) (ReplayFast.packedGroup 6 0x311c4b94d4f924e1abc49440d98a2e21e406c46158c2a183c2894b7196e2257a6a6c975188a25ba6a5c449007d352622486688c271854309870c98ef065c63b4d478f421dba6a2c6b513292116009800f002221126a1c6bf13493506034841d0a2534fe41a80db00c607ea69ec6b512a109ce13982b89a77152c59385149a6333344b94d2d85da0bac42e8a5506e91df60fb8652837306e414082610ef934a64be895f12de13a42904cf38dd233ca693c0d105d533ae2c2856e86eb0ddc1ba806899d3034c034422586b6002c1d682d9036e08943bec2150efa078a014c3950c7a00a266ec7810ab21a5261ac631186a189a557c57b155d00a61ad82ff057e0bcc17a8a77036e0b6c006814f092e00a2666c6af12e9328e1528cb6993b1d2c38e4c8f83e2194a623c6b512dd1c2612a801086d71c24315436986d60da40344c458d7e25e2195c2e906560bba617c6b512e501161358d2c801301140044a01808a2802008c0450021003e022800e8027011400945b5808a16d22d9c0450b6520c6022883080970114025404d808a0132034c04500d1306613587be8b4f01142d585a700d1303e0ad8c54980b01140098c9c97fb0e5449f4be9841e262a317c62b0c5e12842704371808a0dc25f2c27702c60e0a5eac0d1062e0baa2a1c52b0a62150c07c4b91808a004c6514b6b8d5e267a59fc52d165f02bc07c44c5886613142304b27808a16b42d8806896370c8c34689110e3a1a1c39f8b1a964b174453c44bb89760fbc2424a9383022a4a591c15903652c864888b1b95ca242a588c34b00bd209641289108efb1df43cf4b098d5a242a581c7a103c92c060d8862e95fb1abc4874afb8efe1daa0b9c56f0ad205cc66e48258d5a243a07bc0f700fd134e2c785d11592139c5598aa90a421cc44128405029a10ec36584d295ef0e5c16382fa95eb011c47e46198c321c32578c14110752ba629e852a95cb1afc48a4a5f8aae0c9452f4ad38d6a243a567c2c711f92a6e17f8a9a959724fc561c6bf12712afe49181dd11c52a6649486bf12452a4e0598138946f0c1c6604a11808a003c5084a2196fa25742c2897a89c712d424c84e2852301140088013001e20e201ec291008a00f237dc859133901d6111807481ff0b4407f46f9860e2a622dfc6f901121bea2ddc5bb00ca16fa4fcc4ef17c923062748ce8840b2fa410241d58046075245ec0371889038e16880e2917300d461748b181223332456c82715c90f9e1f38bd4915314cc67248a184c6311a2d1c28b1831095e25d85a28397072c12b489d81662ff244cc6bf134122560228011001e004c3f4487190e22442444c6bf11ed20fe0228011001e004c41f4859967e26aa0fcc045146d00f6008803c820725a4637897880b307e4329404580b2226402288ad0d0a22f203ec5cd0c05016645e885900b101ee1ad807985fe2ba202cc05908a6040c454807b00f201f445c8895117a22744588a4d0dae22244608721114a17dc2e68cd3180e2282444c8b9020622a403d807900fa22224ddc5cd116b15fc305489d808a19b44564895820622a445c84cf113a040c454807b00f201f44dd88c10d5e22d439288949377040c454807b00f201f43908895914a1734448c57b0c01222626786af116a1c94442c367114921660228b0086cf17342bf860084570b6417082c5018d016602288ad00b2228445e867f0d0e19b445c8889116210d408188a9099e1b5c38384610456197a02cc045115a016458888b881331c4456b4097802a036202dc2bf15ad016608188a90a3a2b3c45e8cf5113a0114456866d11621a1c4448099012e016402d82fd041e0c141848895110a27e42a288c10252163c36b80b50cb61c3c281405b917a011445686870cda14745678cf500b214745678cf5113a0114456866d11621a1c444820f00b6221402189bb0461016e02288ad0d0e222433688b1041e026404b831f0a8a04a409380b501be0bdc17c87110e260b1c1c3865d0a0a224422b8367157e225202cc8b11112114c04c809700f601e402c807d111a0c0415f820f00b60bdc44280df0a8a048406e852f002e113a41ec0c106060b6a3fac34b10a116f606a840986360bb21b6c1f5062a0ba20ffc3951731016e10782bf020622a42678043046608c417b8b9f08c20a6c0e983db0866016a04ec1cb03f5026e06a8518811b0e24552405d857e0bda02dc83d011a1fd407280e11381011645e8409013a22745928045112a191c02c805d00b6026c42c851506da2b6204dc05b008a225404d89f90b79026e04e889d0aa2221402d8045112a026c04c807b00f201f444681ff0cf622240ee830f057e1c6c1eb834305b107fe022836d1129016e204809d113a2c9402288950c8e01ec03c805b00fa01745498ad311422bc42a888851442005400b84210a32033c0ff888c9443288404d809900f601e418c83d515860f5a510c55115a601e4450888500fa2c9403d805b00b2017444680d90a32108400c81ff83fe22c403d822116d628845654af3857e2e42578c4090c8e011444a809d113a2a4c592805900ba216428a8ad997e628d406c4859802e2162569cb2500b2017459c853719ea271c51a8421159b005c06c4a93808a225439f87491605102633c88b10d1622e436b8ad911610db639f85bc813b027445885bd013a22c4339809d1162)) (q (ReplayFast.packedGroup 6 0x10541d18dd30ca20804341866b07520224040844f1c0a2b9c70f8dc295cf0dd45734e059ba60ea404484870aee02cc2988e08999f0ee413c446b92a223d44cf8973199e23621ddc3a3007e19441dd867f0cda1a1c342846b1c0a31242f28dea9c0b0fcc18c82e90686345405a8b5f0bca36de7028d890a0a36dc6de4b5f9c2a2d7c6f9c9ab134a37be59888fa96bf1cc42c78b5e88d7374c1d48089149a121c2bb8dc91a2a11ac6f5cdef1bd624126f7c2bf01c6249c6da89ff124937ae47e890f120637cc486446b8a6214ac2a2889c87770e8c01f8e19077635f4341866b1b8617946f743bb840200fc1d18e191ba60ea404486511c360eec710846b08d210646f583750bf20ef41744e2185120a3c3288699062a20b4174804d06ea104c04080cb1a2937ae328846b08ca103c4e9852f015e34521ddcdd30752022414983a3007e19443408deb05d20eec26f8e1f8bca382270ec63b13f5386e3358d7c9c33374c1d48089090e19442bb8dc91a2a38646be84870aee1a043418a4d1c36382268ec9251a3a238a70dc5310a56227429f8dc29c3319ac24dc6711c2d107e24d83ed083d2a4e54985769c2f24ac071891294db29b44754e15931e262c4c689d111dd384e1ba82ee9c2324ac48982c10671383e49680e31229383648e80e31209382e35789ac999f10d46674e09935225544bb8da31345381e58988c69c0b258c4ac894512c233c44b24e03927a37fe357893e9bfb24cc497893b19e224fa6e9c087090e374a6f8c2c1068a0ce26f7c967125626a44bb89a312260b046f84ddd8a7a31266e28bad95fa2afe0718d4e807f1ca401f49fb841e31223a8c7510e1a1a4a01fc721007e359a309c67b1b29113655f88fc822304442bb403f874637bc5d6838707e600fc3a683a901120a4c14782891bfe1c3430985e508d211346ce868d17e634146d48697922a25e457988de8223372428a403f874637bc5d682010752022414982891bfe137c1dd870d0e9237f45d683a9011217e41478293007e14540888465081a27ec057808082230a24147808907e6293434b852f165e04446ee823c807f19dc28a866907d600fc0678dce889b19d42264e019a8a267a5d6c087175937fe04484870aee37fc6b3444d8cd20fac2264dff9bde02146e4851505120a4c0448dfd0a9236726fec4df0e1a1c5c6ce4dfb93561b844d24df986360baa26fc469093e137a0fec1fd04f1344633d8d109bef335441c49d1841e27426f7c7291bdd37d617f89409bdf37bc6fa8183075137d66f784250aee062c1d443bd877e0ef26e4c0b11b9137ce1638df189ce27fa6e7c0471b9e23f26f7cdef1b590ef61de86309bdf378414982891bda1c343a483a290db108c213801710d937b6234849f084d37ae144829306ea0ee424f870c9bd3019403383829bc724e41ad890a9b6707b413c42019b662eb4008828d03f208046ebc651039d37564d088f711b6347c4ba4bad8316060c6ea857684031c94146828f07e6378c10081cf03a22eb43458721166a375a6f3c2a5127137463a9871c975b0a3c14681cf1bc60fcc6ee42019bc636cc2438bad00320fcc210844f00ce37446f081d1010a36ac0e88721166a005429b8b390a5e08043468dd68403080406a80f89bcb1ad44cf4de38e4237843398d669bc31c846ce48599bb2220442c4ddf9afe26825d6cdb3175a19446e88dd58e4a121a5d6cdb31baa11941f984251ba637443928011052607445d68b351bbe1a443278dd89bbf00445d68ddd83a2365a6edc74d0e1937664cb88f1166226526ebc64f132e267435789989bab0064211841f0ca2126c6e8cdd11ba7062c0c185769ba300440fc828d039d373e07f892d1b9b248c35a89269b97011c54c4dc982a604e26e3c687008e246448e89251b46249a6e0cdc112213716023892c9b87011c4954a51858229426e0c90d120a243c678890096f3258c5bc89649b7f0494093815901b936f64b284e712e936ee4b1863b12c136e6357898c97d32fa44774db78d5e139c4b94db5923a139c48d4db38e5236c60448087075136be39f8d669b5b1c846b34d759aea257a6d5cb350c9e36926d4cda51b4f2cd46d04da5932e25bc4ca894d1b4710d45534da18c9e1ad448781dd11e90eee1df83bb0e19367e18b8c549b3b26a44cd86b51361365e59a8d969927324c4d44d9b932e1b844ca4d998b1e14026cbc64f133536564408d8992ae36244d74ac1933a269447d8ac11229364e4bc85d1132535de6bb896e9b23262c2e889709b1f25d42e8898e9b1b10d44b94d8b91e6328c46b4d8992f226ac67889a49b0f25d46c2cd810a41360e4d08a87134d36064d0843512a535fe356899e966b2cd44cb863b132935f64d8816782ce26b26bdc9770ba226426bcc2b304f135de2e889889aeb163c4c44d7385d20bbc18d80da9ae3273c4c44d6f92be258c35689649adb25bc223c44712e935ae46c8d698d5a235257ecafd1221359e44086fa96132444584890e9acb266c4d686bf1361335666a87e29ac726942c2897e9ac3019403383849abf04a46aec687009d2c063a68b008dcb0834372865a8eaf1d343ab4d5b893e128c318449989320fc2693c06906ea349a6acc4a306e9355e05a81289aab14e46914d538a721fcc06a8515094616d40048d5183e60bc23f9c0d50fe52fbe0968bee988f) (ReplayFast.packedGroup 6 0xd0c3694dc7997e3a0c2bb4db78bca389225ac5750a2a02d434286870cda19fc6e3874b069e32fc24385c719e2316c6f98e0d1c320d446db44878aee189c25a84868da72b3c02388e30da623f270ccacf1c1a36dc07182db0602238a6dbc90119a624326a7c4bd1bc21a1c336867f0e4a37cc6a78ba581c62434470884911fd15d6342866d0a6e386212bc2570aea301a25ecbf5083a378432884bd16770c6459d44bd97ea378432884bd0e4a36dc342866d0a2a348c06b8ba515263a0e2f885ef165e113c2974ba58cfe1a1420e81111a4619b43438e8317490446270808709720442741c41d0a2a035c03480cf1a4619b433f86850d0e194461a87191b1233c417482710402073c1018d830d5e3a0649e899f1883212447a44bd9bc2194433f866d0d0a2fd434382570e4a121c04384bd096a301c6208db78a1e1c6c1764c418a2a348c06b81b30c522e963a98d890e3a0bf45368d1d1cd20e5c16389dd17492fd66f086850ca22fd4538841f00ca1c9462086870cda19fc6f58c490a7a17945494c41893e1a1453886870cda19fc328864707e6310418c82e905da0d0c6db8d0716bd36de05a8db695272a4c2964c4180ca37a473982ef05d2032c17e87190e3630d46f98e151a3a39a45d28cc118822cc44724e7f8aae341273ec99511e624ec42a890c9cf70fe44d04cf19232249467889289bab37544884e7992a227444734cf1923a33c449343b98772263a73bce3512c1390672089789ceb26bc2c7898e9c6b38d44d24e7385de0ba418f80da9ce328744a04e6f8e62137c47e8a77122d2e2e26f8b8b11f9394e3988b470d5e24a450e893e9bc31c846f08e531cdb19ac735c6830e4a26a447c8b31134539a649389ab131a24f447a8cc711b1399e48c838f125d39962a58d229cc712fc2274e619682245a591cb230c55397e49480e31221397649380e3121d02ce059803a9cb70a2c13c4e59925a24842c7891a9caf249472ac38f127518b60c4862c9ca71c946be462d830215da0bcc5e90aee05e43164d8d855a09e2631cc63127d0e1613a838488b3267c4a88c211b1a1162728c33702e204d2727c971155a235a726caad11b1392e46c89ff11ad099e13387069c930cf419c82830491391e48e8e41158d2e2e1ad891682ab05545c54a6d923a24cc1c48a6c9c8b25844ac8a79128921a60af88689c8724ac47c89a310922502720c96d0b1e25620f0cd4703c1379e6f388f09c7f084c71ec0eb117938ee057803a9c730e244984e3796ce257a71ac58f1315085e10b81ce83cf079c0e74cd580223352719c1f305d138c64de89889bc31c946f04e2f872a245a716c351067937266e482ee959f0afc5674e2b841e23e2714c957134a296c4bc4e2792de30bc4bc4861872e24b2408c12910c22044092444d9246249c22686350c9d38962bb862902f20442711c579199d388666786b50e5e2d4c4934e1f925a0e3c4a14ddd83ba245268ac59f14dd333e1df87310d6a2d1a01fc729007d2e265c48c5b98b61b5c36a899e97131c1c4d0895312ea2e244d34c5b93421b844d34c3d86320baa527c67f0d161082298c28d051209e224dcc5b12dd00fe392803e876f011c47188fd124a247468f88c683fb142c527403f876e00fa08bc96909ce25e201fc1fd0ca200fc251857907e6333c00b83eb081e10543908c3d022e1a1c68a849b0ea22acc706449b9bba14aa08bc6510946345424d86991c1214ac2988187074636c407c83a903f2045c1908289047934566cb8d15074530f6667803f002e1c840fe8415081e0fac32884a30d0619ac33f8dc31c1214ac298853f1879345668a837501b60c5c1744dd38e6226c26e1c5c51b86365e0b0816305dd333e0fe8651007e333c2cf841b0a22142c6cb8dd30cda0e8c6d88d15089e14ac6e34e058d0e31226e9c5a91af9365e01f8ccf0a2207f42cf86510d0619fc6e18d150745342e3578926999f07f4328803f094629c45fa86810e4235f259dc37505d11d4648d80e312051a5e16389fe83fb1c940fe4693953224b21e0c0110781137e1a8834b11fd0f06148800f19a90efe49183bd943a24e20fec1fd076f15cc01f429386ea0baa147c37505e1096e1498b3a83fb00fc1de85a70b5214442cf84a3077e07f4206868b0d2219e46e783a306320dd443082f103da08020fec3bf051e00fc251875d077a142c29585a90b4e108400c81fd1b2a342c68841fd84b61a341d182b50e921c7451a83b703f90efe01f83bd0b5236721dcc79313250a3e01f84a30eba0ef42d485a70b3e0fcc0448293051e0a3414484df0772103433483bf0746359c3a481a2877f1a4c3a88d970346074466743b9807e0ef42cf84a30eba142c29585a70b520e1c210846d1b3a1a2c34883a307722fcc51a869687730e8c144828d010a0e1c1dc83c1077e09e4692869703da218404046979b961a5a573c92d1286269442488fa877b1c841de47e98e7e271a2fccddf13290ef601f84a3084e36743458d66807f1c9401f43bb86e20bba112c8f7127e2d04488403f8e5200fa100c7f100361f844e887e8801b0034112403f8e420e8c6e9803f0ca208041dd841508361074702867f0cda0ea40448081090e13842278ae71c3e38842fc85490e960ef438e4e21967214dc057852e9c3f19b40888c071c3315246e34e059afa00fc1dd841d0836))) (q (q (ReplayFast.packedGroup 6 0x37aa147c5a51b2e381208ec5791ca637ca06dcae90a56171438d816102c60bc4147403f8e421c946be872504f21ca4088840f0ca2055409b803f0d063824251801707d614ac06d85790be604741a18dd28be7128c6e1411d8b4a187c30e85f300d1036e4d885791cde2b146cb82ef023a036a30bce71125515ce4ae84cf1289142e10788e8876f243c53b893c84f3378409b85a902aa128c1db85730eba301c392872904f210346ca43b79bc204dc2cf85a90a22142c0aa84a30cfe1a34527875d0032301c3928729076e373c42e831f10b10ede3a48bf3166e0eda2f7c63314b516fe2f789888ae710546e344278cda19e421344c18cfe1a2c213446991ee26841078d8288471ab44af43ed9232182c490436b988a25d212bc3d30e320f320fec91911ce253c424892e83f7248450e893682f326244e7898e82ab15cc09bc03f1b8e005c1f683eb1bc21c9439084230aee1ca40aa817903f6359c1f583ed002e0fcc328840f0cda1a1c2098e050b7e1fe46e48085026e18b47398a13068636240fe82571a16363a0fdc7290aee054467c8ae908d2127c2708ded010e194433686870ff237aa0bcc83502ab0fb400c87290aee005c0a883eb07e619fc345868d0ce6055443684271bda04dc3168067142607ec0bc836b1bd239cc68a436b8cfe1a34339874906d60c6417680b5098117c61638c4a8bdf1ad44c644c1943e37ca1b5cd6107a21c6c43441798e8e05e20aac6730d1a1a2c33f83ed00321ca42bb801702a20fac1f98c0708220dac0aa88591a2a11362a88d2282ab1a3433f874917e6185c65f85150e3605541e883d504ea01a21b5c54906d5108e394844d1b8e1c946f088350846359c328866d0d0e104c7028b3b1be634745af8b47069637fa211cd67106a130400b8651081e104c04484e10d0e013c2f2866d010a36242f78ad90be2303468e839706961bf438c861b08451bf63188781031a2e741d745f19b122afc6e045ef8bca171c59d866d0d0e38346e0875101c6139c48c8a79124913062e38baf098220d40fe85ef0be2004a260c4c10df92ebe2f385e900252b666fe893c8c2734f44a6445988b226320fec1fd0d221a1c30941fd87d600646888d671c2a0fcc20781fd13422fec4b08e350c1520d620a8d668e170da46c68068889b1c84226461786ea0c6464b81fb05d111366e383ed0e4a1ca430b8de10d161a3433f8019002e00fc1f9870b106a109c03280671bd207ec7398047089920d601f8dc7002e00641f68de10e4a185c394870b0ce61a3433f88350aa2216241acde1007e371c00b801907da1c9430b87290e1619cc346867f07e62cd46ec8df310b2348c6d0470b8ce61a34345867f07e61d243858ded084e21a438d806703f637cc56c8d2d106a02d42a28a1f9bb23a3435a8a1f12e52b660328d611b520f442a28bae90d328d46f980471b991c2e38585510a6e1c6c287885d076d1c2e38e83191a9d185e3908dc70e4a00fc6f087290ce617943a385e90d1a1a2c33f8019002e0fcc385861715b2109c032871d10d206cc18f8d1490d334144344ad9802e145438e815915b204640d9470b8ce617943a3868d0d1619fc1f9870b1bda109c31880670e36155c0fd883510d337cc5678e988e171d1c2fe83f30abe13e42a485150c621c2c434868b0ce619fc6d28b350d1a298c32782691be6388435a8ccf0d9205144598ca090d321a456c4e8d9d1a258a74ccb351b42257c625896e9b930dd43fc82ef05d204dc18b80da8ff31fe46e4436b86d618a274bc6ad127d3a563928d9c9d27240c0ee88e895a30d6c5684d8d849a3632748c39512813a3e0ee88f89d1b1ad44b44e8b933e25444b98c5b14b53a264b98ab711b12b4e569890a9d0f0e5449e4e8584a2073a741c2bf13fd39864a88b25131937766ee88fa9c4b0e5449d4e199cea25926e3c72904f136de1ca8dab92721ad449e4c0d8e36155c41a411d85de047417444598b1e258a211cd25106909e639081111bc212d422c8de104f20444211868d181a353e39280471a3934566d48df2981b1a2c527868d07e630343a483190e3a143c29b82ed03a21c946d54c0d9bd21c9462b885897eb26944ce89af11f62eb636b8ad490b337cc73488518d6a376222ccde10222116425ac673079511666f082790a92147c0888d1507e6108c345868d149e1d1c64f8065093e18c46db87250e3a2cd408c8c3506320f1c6ed86d11b5238a2211c11107971c946b342799bc2044421186790d221a2c392885882231c84088425783fa26844798851127507f670a8459154e2a1c0fe8d8112e907f673c820f086a23aa088cde10d0a1a1c027866d0cfe19441f98bf5083a04440fe85110b4e167c12b84b50aea21846a78325138e04a409283c5079603cc13c89d304a62eb2430cacf134a23ec48a88611819353e5678b071232238c4908929118e133c5cf4b0781c6243447088c51527083c18486d3872e0bca2bace0d008e24644718925103a24a225ec6d70cbd12d633f86870cda2c1c07188e31cc224b2147c7251c09095e12b8319051d095e2cf85790ea61c7417e872504ae15cc603852d0852037c62d8c1111c62c1449242579ca63622088cbf5083a378434286870cda19fc32884bd1a9e1c942ba8515016a12d412b81111b6e371c06980cd00d22a4c4e985ef0be20044156824b04f2) (ReplayFast.packedGroup 6 0x83c292c4350cbd139627280e31bde2462272cacf160e23f226fc74b0aae06c4192862f010e349223fc4e711fa31ec47088ff1202200c425888b09be0e3c50e843516a21b1c36285990e2a1dbc29282090c7a0ce4053875e8707011c72f8e0d124239642e883ec82df0e240b742018d7e038c48541838dae26ba0bac6d713310546496899311be250c48a8e1f18d904e63fc817516c600fc6f6855d0d0e1a1423087251c0e1bf4289871b0e2e1df403481830aee054409c8383010e0ba42728a548307194c0f8847f040105460a88577027202140c182b907a9381e5b18175007e38163be85a69bdb167c2a485129a1737b448d41758ff22d8c34387251be6342c39287f916c61a1c342846102ea341c6c28d8d8d5e3a0449341759b0a381462d8d850d5e3614493887311ea36344c68a1d0e6230841cb82c7041e0d5417d8bbf0cbe1c1c305860902ea0c24219829b116136164d38b3111ed342e39287f916c61a142308d890e4a1fe45b186870d0a11846c28e1b1c0e342c70386af12c625cc74084e7086a39fc54688d89c0f24a44d3863b1b65381635789509b0b36143578e8b12e61c3c7304d8592ea36f46c78d849bdf24746da8e069b2b0c7c2ab80d1035a357a69ec95d12b231962e88cd2988338ec42e4b6388c20f2a1dec00f1b2908161028b63077908161d58b63104626644af89891aea35dc4b784e70e621b1c1aa8aad04092d8e1b58b630d7e20bc45b84d3131d11863928460902339f4492448781aa0c7c2a8881088d70ba40e889f2877b35d41de42ab8d161c0c155880f112e252c4a284d3128d0aae3468633055623bc4fd896c85572a3c53186c9055611ac4fd8e4088d71f1c365846a85570aac475446b88d6175c3018169041e2bda235c63306ba21b454b84350866227c3bc44618ff21a346f9846102221fe43a387490e2e19fc6f78e230a2511863fc867f1a8a31943fc867f166a1a2c23089ab1bf638a42598c0688c31fe4345867f0d1a121c6328dd9166a310469e8e05124e20ac43988b312e626342e88be308c2011c22689730ba210d447a88b310e620ac46c846b08021b2c3e3876b0a4e21b407387769c0b1fe433f868d10a1310629b86b5124e011c59b8c4098cb1fe433f8d450ff2121c3468c651be637be3fc867f199d319624387f90d1a1a2c632892d12d2255c6f78d93159225e26f7c8fb1bfe271c46f4c658ff219fc3468dd90ff219fc34684870d1637bc28e86b5124e23d46328dff872e0c2460d4def9bde184c6ff896f1aee2b226ffc6b512e626342e88ac89bdf25644a28dff1c11369e2cf85491b37044428944878ff219fc6a284870ff219fc3468dfd1bb21ad4620cc41124d121e3fc867f1a8a38143fc867f090e1a343458e271a0e2ba42148d9b1bde26aa6cdcd9b16e2369c70d4d9b966a366c32c4da78806369a65fc01701f1121e2cf8549069e14546828513197e121a702c7f90d1a19fc3458e051a8938861cb891a9c0b2cd47028a5b1c37239c59889509c0b38143708435152e23d2705c6e112e5382659a8a5a9c0b1b844a84dff8dc2258a6fec92d11f621244a14d45933e35144d24ded926221244744deb934237a649f884911ed3106620893c9bc325cc4ee88d89b9f242c35689109b9b242c319890c9b93391c4824dc7877e370e3988a990d7e0d2c49f4293862a0a4a6d9cdbd151d0f3615983cc99ab004c0078cd49b5321244d14da5841e238a6d0c91b0a162efa6cbc8af011e225a6cac01100261f8a6c1cd831299363622c89aa9b0726544af8ac912dd35f6492891d123236d453c4ccf999e35d435a84588abb018c2ae4d59863604a411d82f083f7180c0fd4c4f81e600ea102c205189d353e2738bc29a871ab446c4c058b523012699c6ad124d34b672d82209a4f1fcc3788d591b3d34563578725132d3446394892c82b726846a1899482b305640ad82ea992f231c4648a1d11bd321605280c68de3153c691461985621bc430c437b86f61ce2400c01310010da61b483a107a52a5654a8714988b0c540f9823c981b24841608908980b00fc2894461886a15e42d3825d19a6149c39886030dda05a4642409593c6149a047c095011e227c21a8460975f10d45d84b91856e0c543a68375079d21a626d88688bf7084c2fd4b5f83d235ca5a3c32103620f5a59dc0cb08112c064928ad9943a24ea3fcc7210ff23a5255fc2531b652a6e04880930765287e0078b9089b313642524869822221a2509c5d50bae26fc3b68595139f0d7c398486d841a1bb42fd486989061684252435d806e00d432e429f853e0d72137c3631a650276137809c90b31c844d24835947623c23fcc7210e4a26c44d48e6b1c151bf6067851882df0b1c6f88a9b02de029c4e146278b32165c3b5461d8c7a19622aec0d70ab917ce1a882c1066d065e0cb87788b8b0afc48089fb11c116964ab843512f115762d3851889831abc74343c58c4e0f143144427862e349a207c00f18090a3e29f8b0084f30d8439841558a26146406a855c826f07dc1dd4111826e128c01f81110cda19cc21385a9079504763368d6682231c8401f87251c36367201fc72104f204dc251803f022213041e54111807e3a5206dc94106b6244a01fc721007e1a1c09b84a304f21304394811107d6005c328815501b61c94147811d081e0dd4739440f8d0e)) (q (ReplayFast.packedGroup 6 0xeca151c4cf05461c1a21cc4390c390dae21a8ba280530afc17f802915b5016e474830b0a16016a13dc591033306643014195832a181a0bac2ff15062e6417a8e3f0a41056e2ff8602812b00fc2f485e70e42171c04a83c102b609ec3908d4d16ba139c0ba8e89151d05d62738691151e18cc31f88ab104623c40ba820f0a52197c0768e3c812b1c8401f85e90bce0c643a58095112a17c46a24095807e025401f85e70e420c643a585e906d625e44b78845185e17c6158861907ae21a41ba436b807e1a2c2e385f10c662b244a640958d16257c4a289590b8e10d4319881311362a3c5f184f1012a290209cc03f0272249448d836b0b8e247456485998d0a24622cbc20f0aeb0c1456b436b807e246c2e38721124a24744968a990d16312a09cc36b0e4215d409c89a48aeb166401f87110bce17a41cb85751892227c40b893312f2211450e834b1a6a332c13d85971d560cda624c5c70c762b243928b868a531c3c294865715ed2e1e34289508b3315d42f8893310921a1c47545758d0e342a1b5c36b12c225c42738c49134a1c7c1f6cb35151d0dae39083ed126625bc1b5868d109223aa1f6c3ed0abe139c2ba87110c6624e44ce88ab10460d2c50e838f0b2e1664665876b0f221dfc68645758be20fb63908b5d0d1a342a102c90d07da24142f8890282071fe4081870f0e221c8410289611c6a26946848995027319fc09c420582061c8431d8b87020615d431d86330e1e081448e8caf12450816390863b0e1e08147388caf8d0a1c947304575820618cc387867f12de2624592868b12990fb631d8cae8207040c4b0897109ce0aae5478924820700fc2e3872105560fb439082ab007e171c2ba897912d2264c41b88bf0306139c21d81030a4203b407584391386196a2bac2ab1ce60aac39085750be239aa2bac5f116b90aae39082ab0cfe247448d8921125a223c40387030ae90aae390867f1a7a25e4155896e9a7b17c43908d75055625a25a8c6391a021d7c3b58795068e326c5a948af8cfe248a42cc9d111c913b638a8ac516c513ae01f885909d613b4492863b16a113b62f485c7115e1c8427689a5027225c44b085c71a9d13b639082d10c7613b472d8d3d07063a26319870f12de29e44a64d3d9a7a1c947444d5f9abe266263ec1b10aae3492457c7210e22179c2f485fd0abe31f47548827115e225449d89a504f6395c50e85970b32332c2f98eab8ee61ecc4504ea98abe171c2fe8c7d0c76396c39289731d4f2b244a84e5b8d1636d634880e2805300a456b4d4f9a7a2adc46b44eb89d636d456d4c4b95922462275c721058200fc42c85e905a213ac2768d4f189625e26f7c0e91195353e16885e909d613b472d8def01c61a1c6a7896e9bdf0b046f787149cb70d4416884eb09da0b0469e8c4b058220f44674d3d83620c942ab868b1a7913b62768e5996ba372634387509aeb19fc4af44ed8d1613b40d883250aae34f6346804f1a4913b63468e7689d70b042fe855f18fa353c44f881710be24cc4bc8a1d071e0d142cb85990e2a13b427584fd19960cdc16f876f03761d7a654c9390342235263ec2c11262226c4098969068a28741c784971951216642c872118fa249472d89a498fb18ec3908b510c660b440238687133a35d456348599a7a2584492898b18fa216269ec03f05a234f46e4872112f134f675385c71a7a1c841f6c929125a396454c868507d934f66a78ea705a2259469e89450d221d42753c5c71d4e1a2c6be4ea785a21a340234ea3801e004c7514ea589fa0b6a3f7c00f002600443f74ea380222102750c2d11d3f1a1c0234e1b8f2e326a686c3971c352f563638d0c86ef0ddc5ea4d538636354a675c4e919d517fe04885fe9abf1c0c1004029806a00a22e2c7110b8911561878ade887710ec22a43c180260f0230dc6851abd01d616880748c33186c30c46e58c761b92622c2b3188938b61608e2c86f71d0c1bd4e9d8b52144a68dc5111a3522f624a84068bff06542ff88bc9d371b644df4e9985520ec274ac0a11c913a364ac8931153a2332745c40312312dce5b989589cfb21244774e77923625844ac88cd0a1603a457b4e7392ea1abc738c72512e52a7e2798a9e9cd725844b28d3d0d0a251269ec6d71a79396e73b8ac688b31abc22c4e5386063462723c9ff121d387e1cb83510e6216642cb8e1e9c83083c1828b15962a28ea70fc6c71c3d296e3708a5a9c5307d42044e2792ba24c465e88cc9c471c944404e1f8eca1dcc3cb87b31c370b1c5a98715066e326c450821315ed2a7616383071539383648688f311ae20644a74e0982f606ca703cacf0e29206618788189953332c6544def8d7e36f26f5c58f143a0e5c60d88e48aef39dc2bb4c49932a1c946f24b6b84ee01a25b1c71313c20baa45ec8bd0a412d46392892695b323ec6ff88de8dfb28744984577924a2b644d2457589a6248a272cdeb125100fe390803e89bf34cc491447f92462eb4471446193122eb447743838d0e038a01fc461007e269409cc9a10e4a2daa01fc139007e1fe45b1868708c20e0c57487250852397c5778e5c870704e43fc8b630d0e11843928c48807f1fe45b186870d0a00fc09c8461070637b42ba43838ff22d8c343813908c2383c09c87f916c61a1c342804f08c20e0c27284df1a16397c70686d708fe038c47189190abb) (q (ReplayFast.packedGroup 6 0x10cc4e041998b0206620b4c4cf0296181c0b4819f19321e6a157c95f12fa15ec4c442939442261c4c9857b12d106966808c88832f30541618cef0d99061e62b80d50e6e002420b851a82330eb41d78299032d043e01d8559021e1a3c344871f13d226a2087c03b0ab21a2408741158ba22d2a01dc03b030d03ce4be80f18d7e260a01dc0f10e421a3c01d80490642049406580d50526334411c8b57034a110400982af088611142148a6501e607e41d08bc1105a1a443d540f380762d5c0248321024a032c06a829319a208e40d2844100260abc221844508520de4532872302321cfc5e080f303ea1eaa079c049064200ec09280cb01aa0a4c60740f180920c8401d8125019603541498cd104720de453280f100d207cc62282b30cfa34b2078c40b08e21a3c27183f0807704540788d2701e603d4149818719a200ec2218543022a19f434887f901e2349c149818701e6334401d844306f203d402482f1142217dc1578745168d0bc604484b9044211c4622840b00d10a4e19080d103562e3a0c3c6890d22043e3478d6481e3045407880d50a2e1bc4251829281e319f434887f90d1e1a2408a80df064201240788d250362043c52e842481e31a44344868f0cfa04541908049010e03c40c381a503122e3c06883cd00ce0bc4232846708a20fbc24c85bb0b6635922ddc62d0e521c8c2dd462d807e16ec1bc873307a112660c384a507990bc60c383cd05e238ec205849908e10bc60c383cd03121a44344868f01be00646688d2905e211c427184a10c5a10961dc89850bea25da178ccd100321094537862d16be0d0c1784d4b89d2139c4b54d2989ae11c4537862899a307a4607c3791ae51eae38f87aa879b0dd41e6806885e326c45108730822b0c8408a86890ab21a3c60782f106f23592607c3210ab2045434781f514ba35924e4c3751aa201a23d5c9a91a521ab471a438b85320e2c65b47a9814605344e445cf86322eca21bc0d7063e15446078128842b03cc6a5866880ef08543d487ab0eb601dc27885cf086e148251fc74119a105ae0b58a3e8417178438384a90415344e68989669cc30c1c46e4c758af228725eac6bb0d7a1dba3f8c013001e00443f8420b854a082c63a83b28c4f25b449b8a9d11a517ee363862717a9086e36d85fa839b073410d4e5b826a0cf271acb351c69395e0fa831b05d10a1601b8033050a217a71fc19d119538f635689509a272554201899a938b25744e289889a130b1c68445d38ba6344a1a3c3470ed938d66d9892887a715cc4b2411987a604641e74889911223ea6faca05133929164ce8a4513492e5e6fa891296af0c845cb4a4392ae25e4521899c95db246449185ef1239277654f8714849f093c355465d8e260ce21c9c43501d22a345768b570e1e1c4c27986d90cba27741c989c28f171e2c4df4dfb81aa0bc21c2c3d1070a0f526f5c19b075d36364d78d8d127d379618588c29bc7033428b49b58aa204444da4dc5927e36e656189429b1b236c4c78a371251362e2a88cfc9b1327ec21a870f1519361e31989fa9a7f34fc42e4d7d977e24a2434c869127935d64988945146223326aecde70759355e1ca89429a9f24540ff89429a8b1cc435f8de28d27266446d88f71032254a102c20512c913ae4a986d512a10da66a188da840b1b544b14095820602542f281398e5200fa04ac10306d21ca42758139040a1c843458685012a1a4a1dbc3b711bd342e35f8ad511ed31f64d289af11f627444d54c49934a250c48a88fb0c3a2da615f89d8907b1c9c6b3436982060da439484eb007e04e410285c70cfe02546be45e9974e287c1de87ef1d462064446436982061ca42758139040a0da404a87210d250da60818139007e17a42e3872116d21a1c73b87251b1234c42738d870d5e20f2102c20511f90ab6156836896d30c940d885571aba349256cc32518f9249e2ab8cfd0d2920f64b18ea7133d17fe03388288bcf0afc41e43b796d2236a0fdc6af076d040e39281030d1636b434281038e4a040c39481fb0bce1d24390868d138e2b642ff8dd91bca376465786b5124e37fc47a4ad98cfe179e3928dad0e521c9401f85c70e421a1c2f345ff934a2b6449645e79c2a17fc4b085e712c52b7e415887311661de23f6c82310d622ac3bc47eb90821f843f187eb14e61fb244fc30315bd07ee394803f0b8e3124081889f0e42351433f81fa8aef083c47241fb8d16013c0fe85771a9e151418f8dfd1aea342c2c783bf03f6100c0c68d570a1135d64908e7d126d353e6a78e21150636826a7cdfd1a9e245c49b88c911ca0c246f54d4f9bfa35d42c78d4f192d35d673e89209a9f06740fd4d458d1a312269ec9a5133a18cc4f9489f8e523124390868d1b8a011c57a889f1682238a539c2bf14e5343615f835b05fe1c547528730995f236435a88d498930f2c3948c4909c9312e4c5893b1cae362a624c72907961c843928d8d1be530be3568e809747257c2858a3c951724844ae893711a624241a281a087971c8434383ca950724c418388cc913f011c48b45ff88d237cc2c785fe8a5314a44c74869931a269c4a88a3111b1187617f830511c1186617f8a8a8bff182c73c894e8be324ec4728b311279179e2858a868a5336e44c941778e2a140416582c902ed0e466fd89a5133a2b5447d41038e52040a14ec391053a) (ReplayFast.packedGroup 6 0x1a1c6fb402f847221141de883f02d220040098011001e00e4508802f0e7a0a4410582bf07221be405a8ba7064e155c092420b82d22004017873d05220ef441f8b41143d00be1de883f0876287c1858011001e004c56c801b054a08e442281690f4e00bc1ca82bf0f5a0f0427d88a509de176c56b880501da082c29044fb801e00440098ad908761ca407187c288770b440b488010022003c009803914220f045d383271b16155c6df43c1877a20fc1ca823915e621121dec239108a0ef40b488010022003c0098ad9003634143d68c9d06460c9450f8ba701d210ec3f78d89112a19b42f48805078110ee0098011001e19e4342889515aa1f8a1e0cda70f710aee44a8239108a004400780131082025427382ba877b05a44008011001e15242ab85530e360ef4336867b1a7e17a21dec239108a0044009800f02d220042a4884109ce154c3f78895012a0aee69588a482d305a43f78011001e004c56c801b0cf2225436b81690fde19e444a81690fde195415d8239108a2b640088013001e139c27788410f7215343428c0507810aee11c8845087217440b48011001e004c3d382bb0876148c1de89e30cb50ef63f786330d0a0ef20b4c239108a0044007801315b2006c0b48b75112905a6008800f002605a433d87e082d305a40218011001e004c56c801b0cda1f8c2678239108a1e9c15d802f0ba21eb44f28b9f0802099c383814b0c0e0a6c27d4169847221142e880110026003c3f5866d15b2006c3d68011001e004c56c801b0fc6133c11c88450f4e0aec40482670d82052c300816919aa1d9440287dd0b391fae008800f00262b6400d866d0fc6133c11c88450f4e0aec27384030ba21eb45e58b9f18de20240b442398022003c0098ae313a6151459982390cda19ec69f87ea8473274c29e88010022004c0078ae310820254452857b0a8a2e9c2a087ef15b2006c548883f110a20e411c8c231119221600989d30a7a00440078ae315b2150400d88010fde133c04a888496671c6c4e9c013001e00444e94ad995b21a2c3f74ad9802600440078c0f077a2b6434387e095b32ccc007801100262b8c4228c0f077a19ac44a843515b220fc54b820f060a0262607c00f0022004c5998ae3108a1a3450f8d87181d2cce0088013001e21043398095114a19fc3f188950d1a287c56c883f166620e439188490f852cce27484030b0a14023f8c71f0fe12b660098011001e1a3450f874915b2223418c86730d1619fc3f787e3166621145708ae31a7d2cce6c3889495b32ccc60c8729114a1a2c6228ad90cfe0ef256cc7ef0022004c007884109d20b4401c8647080617a456c880118af15ec2804c458d161fbc0088013001e30644208a1f05a200e4508867f0fc620645d383250a8a36fa60cc74917e62e9c007801100262b8c4228a1f1a3e303e339889496670044009800f0f8619cc1cb8a1f06020afc4ec889495c714dc4e9439185fe34e20a8c151072219cc47d894311be0e544c98ca3135d05460a8831d08eb1a346e8415182a22ccc33f875282a3054433d89a486af10d4523415182a233f4346875282a3267431989151286264c46f8151065e353c10882130e520afc1ca88bf10fe20dc4c38ac50e2a12644f580a9154603941ab83590f2a1dec3b781330afa11d42b64391934a0e44571867f18f90e464d2839115c71c9c6fe49d58a2e128c59c49cd8db231fc4c344cd86160a940ee8395057e2b5c1d682070e2a0d5c1ac86c105ba18dc4e641078af619e433d8107163a253211ac0bf0a05041e2bd84e913b619e42bd8ae11196239c2e686030c02066426684c910ae225c4078309032615ec27485010a060ff405c810703aa08d411882a1053631c2350c537063e10dc06a8b5f024a04a439f8d02834b1afc4c34197991a0432001c4e900be1404135814d092a1dac3b280570f0e1f243f386a10006031416a8197034a1c52001c00301462b8a350c4e90a02125420183f50d9a065c06280a301421c543508cea832f140424a89d5032e1d62257c003014233ac2b084af08f92e3e59c8517083a17025bac6d718c92d7e2a88437136a1fcc6918b59894617025abc0630b812d1e58788d4868f0d241a34ac58b9a261a537caad1191299649b88d3153a248252ecac505d127a63928cce93af17444e2cb750df1182639d87388b870e540ce8a191a6a180c30485930766124c1da85cd0baa175c3b588630b8623b2416c95d138a1402313c627124118b63168d4b12b11eae1cb8e2e8f3325f44c386b513011b664ab8403133919f61ca89348c5b352c5ac45bb9286161449845b38bda34822a1c425149a021c59744e3841e10cc36c865e88cf1cc4246814318310366297852b03120362232c3ef165d11160c48b2e888314dc220440b888a1a3434386910cf6102c6a9873f08ca16d467a84670849119639f853708ca14bc233c0df0e3e138c23389390932242a271cbfd127e18644884499872a1862233cb090d5a3a1c30c893c88cb019c3ae84648817111420584658e6633d2205c67b0d221a1c205842488a338cc03444258a6e1092222c5370d221c746c586870cf60c74220c0af081610963cc89ec881714dc06c83ef810e06241e6ca4d180d036659780f90a2a005c2db8420815f145c06c80af002e0e864f68e630a5d0bc62a88de285871b044eb42b3885e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d4345871f138a2a3c4928b131239289e25988010aea19cc39d8ae117fe30fc5134bff8e762fb62ab8780944f262c695896c90031c8c339868d0cfe289a304c20f15ad165e15f85968aeb1c84339868d0e2618243168b49179a2004274820f17da1fa42ba893497db200427488418e4219cc346872313c9200633987210c122f3433f8ba70d1a2004498884103a23a4c18c837905d1200638988009083182434686730e422f34285868b17662d24316873b138e2104184804304612f364bf84e912c12ece4a484e912892e9e4be84e912bd2d2647684e911d1210646684e911a1039e07388b88c131a2c346804f0cfe18244208b3394ba2b8e24384b294bb1cec57084b290831cec34586730cfe1a3439186090e422b8c52e84410e3e14dc38e82fd01b210a415d87ab0e262ccc4ca897f129e24ec47989251316235c4cf85cd033a21041d786b905320d2466d88a998521da445642bb8b5e0aec4544b338f561c4c4ec8b15954e23d206cc52b0a5e03640c48b2f0a2d297649988eb12e2212448e46098e421a2c339868d0e7629745718b15120a143618c8a3506f20bac2868608962b1cec5f9868b0ce619fc29b8b3708812b8e38784ef129223b44fd897e94bb1cec5f9871f0d1619cc33f82d108821c8434586730d1a297456cc8eb12e22cc44b94a5d89de252447688d11b1225fa50fc673057e19fc38f889e896719cc346867f096623c44ca8b3117fd12ce34686730966243449d88f30e46215449244b38d1a297425988e5041e0c0460f8723122d12ce52e82ff143e0afc34683950c32276406f8ad90a7a1c7c47a84b30a5d2b6634680470e46238a52ec68d11c223fc424872311f9287e34586730d1a1c8c0fe87230ce61a3433f8a1f144f23c449189391092265250fc7230d1a287c39186730d1a19fc513881094b71c7c59a4a278d1a1c8421a8633152e23b447084ef15b9287e48e8905126621544754a15929a240448c88e710aa24ba508c7ab123a25b4467890518da24ca4fcc96f11aa2bac4be43ed8ce627944fc83ed124527e633989e507da3a2c1f689d312410fb627483ec93cb23b4468891f1bfe25fa4f1caa30edd274e2748c569397241c2748902938b233c46c88cb14b6235a4dcc935071e247a452c8f511ce368c4754839907225fa44fcb350e29115e22b88d6912b25c42ed897e8ee31dc44be488d918a241c58b8904910b06c43a683d6908b23d435a88f0807300e44664841871e32da253c4a719d920fe0688cb09073276447648219c7e24ba3f3cab9127d1b3e3f386ce903b0de4009480191d2142c2ba47f18e3a1a2c3a940c98216043404f80c88fdf1cc42c280f287f71d6c1fd876c8fd7128c28b47d381a6058c28a44058aa20c7c06a812487fb0c94507435d8e522f020e1c721178102ae31983fd080a00942748a3d148e1c541ae81c30ac215a405584ad0ebe1f4c356847c8813070c31985830b0e1b0c65c864f03860afc0f042c58cf61a34343871f0a9202543918b350a3a18b45478cf0837b088c31984e90e2a28341ae89f30d861b0459e81bd0af6161c45381e10ede291c162842f0ebd0b5e33d84e90806088c38186470e7a20dc45f887f11be269436b86330e2a193c52281bd0d861b0421782d70b0e0b0c4e581e085af100c32382d71642193c28381d1016a10223f1c6bf12f91f862e685e9034a260a3e1c9530912255a3c5c1a512f90b5e38a89f305ae141a37bc9a10c16253a271c953167a2662247c82f127e21dc4c182bf18fe2d2424c848f07fa03ac20189f888af02544b08a7f0e46358a150c2bf113d0a6e2eb8c90845b25744ad83d306cd0796111866d03ca15144698043045a24dc188822f97d22aea116c54511a619b41118be9061208c40e88b9b183e24820acc159036907963368bcd0dee262c10482d10c8e114c111804f114e219c10784e314761c3c388822d05360a8411788d300860c241188cdb0f160792117c319141e28d43508095052625744f08a350632289430d422d9316083c32f8a3b0e221c3c18c8a0f132628d42298223009e08b418488d30d420254149895d14ba074411784570a0108b6107823313b208b4021839703a2234c50a89208def2f34336898b044624dc5f48099860a026451d402789d200b42808b1f017e02e401346178c7a30c214ac6171361086600882190e121bdc14a401d8bda00723dcc421137201fa128c06704a20dc41a047ad964e35023d3c0d70b62145238dc6d511b11bd62e6894a8bd326242e6897c88a31bd437b801081031b544d6407f80fe0202041c31517660dd4228408181060204008459d92ce16144c244fb8bb6261a15cc92512762a7446b426d84da0ae221dccf71869103e1638ce28783201449a43bd83ae000441082d9029a2fb2190c6730cf6038a171c321144d0aee17186088473176c564420b926a309c47641698632283a01cc403119500be2678aae803738f44a640138e8a1ce2008c40f001f0044007801315b2006c1058839005e1f8c35687f0805f05a440080110026003c1058839077a20fc508802f111a08e442280390e4222942ed89c5174e155c18f81250d0a19b406a82bb0fdd0a461078b1484170a44396820b143e08e44228011001e004c56c801b0cda1a1444a881d0fdd0a463968011001e004c56c8df684172b640098011001e) (ReplayFast.packedGroup 6 0xc942ac8911007601e44d08685141e26644d7863308d208941c0c727153108961638a8f17be13a44ba8d2712c90596348868511ee01e44d0816513322b543938c5a834f0c1415f8ad082cb01e4272412593422ff44ec41158a3a156403c89a10d0a1c8c08a8999125218cc0c38db2822b15643c04079901a01e44888679063e04542ab867b009e049457c86211a45049603c89110cf20c7c08a85570cf6013c336899912a614244b28dbd0806141405a8129024a069c07d801510b9045640687170a1201e408a8dbd12ca244433c8953063e20344ba866d0cf6266402784031566141470c80b50e7e339c1c082ea822b244433c85090cf619b4027848680f3203403c83ab064a1cfc3a581150aa219ec33c804f11ee059420085091b1e263c301818d044910064c789af0af215fc6cd8982844b19b44cc81dd0a12363c4ba812701be148c387864e82cb26bc2848d8f131e142433d85510cda19e44cc895308020fcc178804f116e20bc3658b850eda1e6c11280fd031a067c093816501f508961f986030af2144a08ac80d00f21cfc4d785090e96263c4ba8965095619b44cc84030cf2254a03cc0790cda266203cc1150a1208944d7893f0cf623dc18581dd12ea03f443b882f057e01e41ac872113062f7c24c86370c7203ac3ac8c0b05b9089633d82d10449045649f82d1022a100c4a9842d135e31644c187290d22397a216c2d1101a14244ba873d0d22263c6c78e5f01fe1ca44c1857b091d0456284897509ce24fc168880d116e21dc41785010a0a053c05d8b15135e1cf44c78bcb0af6260c39489291cbe0b04348811512a610b438a8b5118dd2c56168858513061ca433d8e5e901b203449f866d13322ccc17e8327063e23dc48882bf03ba2c544d78723125224fc42a8910966719b44cc8ca50cf225944a98403166626bc38e855718092cce284866d133232944b2867912a6100c4ba8b330aae303a599c80d0cda266449f8781122219ec15f82ff15a223da406c50912ea0c945f9866d12ca2664599867912a6100c60c85571a0a244433d88f7009e0c0468b80b5101930664d78965181f12ac4c74b33864a19b44cc850917e636f44b28679141e254c2ab8403131e1c8462b898280f3077403c45098cf215144a98b330f0219ec336804f133228944b2850908061cf4602c98f13a63362512c31f0a8a348c350862115f1142633689af12ca142451285851c46260a512c9af107a370c4cc450992a625945998d071cea151433d866d1332100c0278781063e142405a8a2502512cce599867b0a8a0c945078e5f0cda26644d78bff8d6a1c9c4d34b33922224fc17f866d13322ccc4d7835b1616259461b8d0c966719ec3918e5e962b0d6c16c4b0b94ee0e44571c57919191e763928dac8a530254390871d1b4e19fc3a986850d0e2a2c33f87210a5219fc04a81110a26169c12e857907561c8457189a7116620ac4d5899f11ea30844a8890f16ea0c0410782bf12e61cc417980af06c60e7c1ce86c501fa2b7c3b285d50f3a067c3024ae38cfe1c846f986af08d12a2e04a81111c0a144a52ec0d519cd289e074805c943f0e5447f4a158cf602524f9c72113c31a346b349c5893224424dbc31d136d22a60ad8d84913f1abc4c048418e062b5c0718da49003195447f88e118f60e54148462f810e06a42f6862e8e771cec4648de511891cee39d830f061a239239dc8ff062223822bace83131914364b189ff12c112ce723890c87db2b3c545438b92ea233c518896c857729e4482415b87da056c346867f0d16013c59982ba82b70fb41c5815b0d1a23a449888490e46246a1f6c38b0576056c345868d0cfe1fa41f6895f128a23a46c3895887db1cec5f9438b8576056c339873b12c22fcc1c58a5d05750e2e0ad867312c20aec345868d009e19fc57142bb8aea1c8433984b311ae0aec4b8889515590aee25986730e760fb40ad89610e3e267c286893b0e462494163872112fe1a3447988d706121a2c4a7867f132a15d429b871d0576262c2e6819d0d720e2c66d8bb7115112ce1f684b30a1a19cc391868b0d1a07f439186730cfe1c7c2ba868b0d1a2004420450d8e761432420cb351082083c59a89c50612227c21a8c1f1239227e59a8a9690832a3c47148018ce619fc259871f166a1a2c346853701b210a454b8b1489671c8c0ad868d11d2233448d850b061238845df43ed8e4615d433983ed143e24321f6cacf07da15d45e2444186020bda1f6c15b0d1619cc346867f11e225344ca895f11aa11046c4896e82b7056c33985750cfe1c8c38f8acf113d056e0ad85750e760c641bc873905d615e44f042ab9c1a26520f0c2b11615056e346868b03c2239c497815b11960c44339894f0e4624647338c1a82b71a2c0f0868d0cfe056c3918bff1429056e345872103c22524339867f0d1a15d439d894b0dea15ec391892f1296253c4a6863311ce203c48c8a1515c2251c38a860110da0b3c166815a83c315d439086730e7612cc0f0897f10822b845ff896b164a25ea0f0cc05144e12cc400872305a215d4339868d0cfe1cec3d58a5b07da14f438f871d05fa078446b88c31836231a0f0c2ab0f56303c3ff888711c623d45df89db0422161c2c186b903c227ca607cdff1a390fb63918721144e1a2c346867f0e3e0fb2602ca270ce619fc52d87230ce6)) (q (ReplayFast.packedGroup 6 0xb2c1648d350d8a1dac217875885e324940b589171232039c46383070cfe24a434388e300862af20b5c0e702d619fc494416b81ce1154490816b05e111563a582f107030c944f742f1924a2464178891d086a05dc48d8095123e13a454688c685e324640bb891b01ce0bc4490874b1a0e14f434389c711fa238c463830f01822b3c02184550212074406f852f0a5a1e3c32942f182ee246c04a891f04f715ec58e417782ee039c492827b12520e041788685122e238c182820f123203ec463804315750bc61c0892502ee238c13d8929041e039c342891905e2341c48e86d70a490bc6073868504f624a4492892109be14dc17844df81ce0e0418c8685123209ec4948921099e283c559892d06ce247a1c0c0e70d0a137c490892502ee238c13d892911fa165c48b8381118e246417884cf0a6e02bc290c3f3173d137e492817711c623f42cb89170702231c180820f01ce152434289191b12247423fc0af084a0ff606f805c8703039c0b5834f124109ee33f80e682ef1a1c0734133884a145a08ac1331259039e0bb868d02ee238c34589251246045448e863313f62462054c5210a4e290405480e6822b05dc34688e3124a083c08a8537124609ec06f852f0852290213dc177124a0454107853704f61d2451a871d159e0bf417b427b924a083c48b87ab060a0be20dec4290a5e037c17c4177953224b426f892882671c7c6994115924a025448f81151246246c463813309d218cc403888f109e09ec1c0815b037a24b448b85851a6a1b2c36481770edd0e06463891b09d2248c3198807111e213c49486d7175a1c540308a3d16de10242818501017e1b0c65c427b924a13a43198e06837b341c48e868b04722462099c921124a18cc403884f0b9a15ec274817700c21e542b0827b13c604ca08ac0951236247c2748925124604542a281bd124215ec54488e3175a2cf4494868b123106f649286331496238c5d689290e8e1e0456d88fc822b247449289231236025448f8239123213a43198adb11fa0e04496815b037a11fc08a43818d162a620cfc55907f905ae33f892902d6246c04a891f0af61734305859882d724a419280fd124a0eac403888f0aa22a5434288e31232013c17884cf0fd20e0449688fd1566247c2e6857f0c0a1cc436286c702921db43cd8acf033e0c040b54ab38e4a14a2178c5fd05e12a56492868d0d0e24a436b8a99125a1fa45594a898d1a2a240dec687124a2a5448f8a4b02b624a436b892315a21a442058919037a246a568c92515671a445764a4b924a1a3449486d7149624b439e8cff0d221a1c5764a4b8d1a292a54ac7210d1a2a264968a4b8d0e2a6251fc9b50129195e388865705ed12e6270808709722c8a512c44b0a55137e38f84de82f705ec59748af89d215ec280868b1232100c45749e38bae34ba001c00300592726387871315291c161528a890e0912de3bb82c2835f138425b81ae855b16b4593860f0c220ab24e2c993099e26ba08cc31102310aee15d890c87270c1c1c944d38d7e134a255c51d09551ea601087a881bb174429340cf8b5e28fa03fc0cf00fd0336066807e8197032c03f40b1816201fa00bc01701b904ee00b813a802b005409d40f9802a03e24dbc9af11f6250c53089568b9323b42c288e88b7716ec49a44e58b92133c55886070afe1392454c98312fe25245ba896a90bb26944c389571a6e25e2406c03b11b5101646588d3080a30aa3f5c9d912fd1ee62c28a7e8e2f26bc01d891111b624fc52589648a1324d4274893089cb264c4a1819d11bd12ae727852314f237ba247cb9d11920c24472448792d2389c48d442d98962682208c8ef0b9a23b2202c8d30b9a2342200cd6312c10ef64bc8aad11bd04961eb812507a10bc648c892116ea2472144c5fd1b1d04961448272807701e44d0803b12a6049404a898305e215142ab8975102a263a178c2f100f2049404a898312ca00ec4a983bd0e7e1cf44c789d3080626643438404877b0bc403c89a119fa1c7c45442f180f2049404a898312ca26bc2c284e901fa22dc43b882f0006140a0b2c74b138d04961de81250222260a092c165077a0bc401d8079127e244417f82bf134210044ba84ef024a23dc3438bc51331100621280df13890596178807902ca1a1c20044058e4613921dec3bd05e201e4200ce5f0e4e11a21dec2f1122215442898687133201e44d086330af20afc1de89af08163a744ba8bdf13050ef6178891102ca29dc49f42f18aa2035428b803b01f60bc406a831f0aa216f462a89b703e601fc20887d300d10bc62a88015002e0bc459d8d2303ea128c3dc40fb81aa0c7c027843701f60e04243841d18aa2dac1764381944a2b8207dc405063e154457c817b05e21fcc07d41659332154401d807906c226bc34a816500c6034c0d585150b562c9c0b18983131e35644888cad17fe2a621b0c3250aa2283a0b2c03b00f21a54192855102ca03544e487eb1a4505964d78d6702ca1c944c14165869e263c4888cad070100ee01d898300f202543428999136a24444d0855902ca089615f86330602299a0b2c69111ed00ee0b28079134200ec15f82250d0a271c4cc89750c662f7a112c2250d0a2662112c1650e7e26bc01d80fd00f2268415f88b710ee20bc319869111ee0c040ee82d906c20d8c38a8a950d920ef44f1403b82ca) (ReplayFast.packedGroup 6 0x2ba429785ed02c32cbc65f84210a2d022e29e812101162ba429785ed0c1e2cbc634408b8a7a04840b086150a2e144c6f685ad097614f43d389ed03022c9c39e87191a0a013459f8087010a0e940b28695089e07cc00c8221047a359c37f808b0d550596593873d0892199c03f82510329058639e853d1a0a04843ae83eb00ce16b424f8c691b4e01fc0b085eb0bda113c33d82bd107a0e8c10c872a82c314f43d38d0513da382467c41218a7a05843c0831f0242348c3f980d50c42183c2d6861b0eba301a090c1610a7a1e0439e831f02ca00ec10086470d0e19b46ca804f012a13040738ae705ae048426f81f103ee1944627806909020fc421484e10dae31843fa88f289c32b9c327865f09c20d2c2bb44e18e6217243fa85ba89bf05940b0853d0f021cf410086870cda025426080e715ce137c18f82e889bf0d0c39885c90b76212420044c18cda14f434387810e7a00ec3938c7d05af130462d86af127a267c72088f48403058429e87810e7a080439386fb040200ec35f872709bd080607382010a7a05843c0873d0d2a2d7404a8165007603f46e287c309c21cf44ce82d7130d13861a587ee8403058429e87810e7a0c7c0b2803b1b7219ec027873d04020c1444488f08403039c29e8c1101be04820b0c03b002e058439e892719fe1c8c100890b0d5a1c7c72e42018642039a0b0c165002e058433d8b211b8a0bfc15f8a03072a00ec29e82010d7e2a6c4ca8a7700522c2c1c884fd16b908066e2899d134a291c214852f01be355c30c4161802e00ec100883d002f1a1c01d80170e7a1d2c0b041fb91fe243430e880082c319b409d872702c106b66ab8c4882c331f457e86af11ea267c2cb893c82772e940734121945614b200bc66d0a7a1a1c027803b0e3a271c17e8799146614b42d9852f0bd62934227801909c2005c0d686110276194c414884d04ee1ce43cd8727068231f457e83870d5e0afc47a89d9133d005e336803b024218c42bc8161002e16bc3cd866d0e4e07ec63e44e18bfe13823ccc53d0e3a0bf44e3866d0d0e1e644e3853d0d0e19b406f871d05fa0afc17bc2f705ea0e542bb8e248f37039c07187999002243236dc6db1d351e3e3918d668c9f25fc4b08b111275193633f8ccc8c270c0418488c4804f161401345bf858e039a292c20f1689111672f820181ce080470742f981c623fa113c2270f36184a16ac31b14b9089e3968d9d037b220434684530f1e311c39681bd0f32089c292844505aa36ac4e782f8888b21042bc857f167233d42df8543084a111457442f9911e211410782d51b56089c6578307100e19344cb86cb15aa36dc37686eb15be039417c464d90822142292c72d037a1e645b88585145213a41138caf13b622ac4208b3510d6265c35e8524844f1cb40de87990f1e311c229888109be15141138ad30d1a1e0407d874716e230fc2df422789be0b546d582270c9a01ea113c84109be2cd4440864f03ba231a0dec8810d1a0b543968db7111e1e3c6238841012a14dc59a8845044e083c0de8a968f1f223c21a8841166a1e3c54b88448f1f1a3444042d5911e1e6c309872d1b3a0b543c78537188e154465788811b12231e34688448f1f1e6c3c78ad30e5a367416a88810e92223c420868d108a089c10788c7188e271c23f48c78e5a367416a88810e921a34422879b0c26223c6c48bf3195d1e6e3968d9d0d1622023c7c72d1b3a22043cd878e909f1a3407d479b91021cb46ce82d51032311c3cd888f14f2213c2778caf136a1e62427c88f11021cb46ce82d51032311c21a879b1761206629b8b3685ab1cb46ce82d506322dc442080950f3213a42c28b3509d90b56569872d1b3a210404a879916e22cd427485850e621c5416a802c8f3722043968d9d10821e6c5b880950f3217342ed85850b7e311c26f868b1a0e184c569868d109e211440c8cae8f371cb44408d9d111e210459a88c70b7e137c2a4868d108a08943cd48c78e5a36744408749108217342e88799188e271c3458537022222be59b80ae911f2104700479b8f362b4a427c4030d160c94274868d009e345c05a850690831cb444086731b39201e36486bb132d1e6e6838c470d1627ec309478f8d16184a2ccc5ad1671149638a82c9004d000e2c2800289bf2204339868d1bb112de02380e6844f36742cc822709be12dc6b3868b0e9219cc4e3861301f62dc404a87990b0a2fb433980950c5a140420185248b33089c422830115a514965e88d82844f23ec11383011229089e47d84df096e359c6ce868b01f61d24339896915c226944ab8a43044e34f226fc4df11f60c144a144df908a137c182893889bf211435a8305127912de25b88fb0612237a25bc845061232ba0c0c4b70302005225bc0b3030204ea22ac53314490bc6251842085c719c43fc42a383621d3417142538cf606be33c80fa832b37b4593872b03da094c0e741778a92341467a87a7186a127c0d7416b8bae065208ac2a30dbe12da073c0e70cda248c33989290d7e0452073c0e70d0a05ac490891902ee246c04a891f04f622bc494416b923205dc04a891f123624940b58239123905ae0b5891705e2292c471830501ce249433f892908aa23f4567884088ab05ac48b82f11496238c073867f12520c14492820f123205dc48d8807111e213c570873d125a1b5c56b86c70cbe))) (q (q (ReplayFast.packedGroup 6 0x145c43c804b00fe01a422184708137093c04d4277887a12b4258856884531e940f141738eca1dbc3cb875f07ba05ca0cfc27702be01a2095c19f0d0a04ac3a983d7052608a42a08ae102a237145ae83b9076e123c2e1422987ae04ac149819f0d0a19e46e283b91a9a0f8c5fa861113ae1cc405a83b706860c7c175412b8cf204aa0edc77111aa2adc4b7412b8bfa067c3428453012a37145ae81db07c608a4233883710fe22fc47d899d130e269452282a510da1c1c36086c3095213443eb87d90eee1db42c3812b0ac1119e69a86c50d7e22ac4be88231bce2e9c2c286c70e0e129c2b442298452060a1f1cb5d1b8a02544c189af0b0a287407383e30e4e04321f1c9a111ee2b544cc41db8d0a2d740cf8dc5012a076c43b882f116e23dc4cc8983135e268436585df0bba1614364886d0eee273c3b541db8d0a076c1fc8685033e371436b86bf11e20c141078ad70e2220d20edc68517e9067e0cf85531a09067e18c86850cf202540cf8b5d0526185430d869b03b60f8c4cc8983134213a431984ec87c702541d582d10d7e22ac4be899511e221ac4118ba70dae1cc41a18c3d016a0824362856b0ad21b1c283846707ba2fba0edc83711f626744d78987134a060c27486330e2a02ac6fa8a450412141c2b585690d82076c1f184ad01462bc230dc685033e359a30ac7e10771067e18c873f033e09ce0be815986f20af41748159010a09ca308c2930c5a140c5ad460f872e039a2ffc80d12ca260c3dc89748bcf039c5678b068bc7236c49f8a9d12e916fe4bc8b1911bd16665c689588b2f239460d893a8943236c556897488e31284238457781aa09e2089c113084915d656380e68a8714dc33988ae82c314dc603852f03120582275c727044d11be26d846e89c71c9c07344e183da073a237c5ad18690f4619281b107aa0f446b0827500d2058c0af86311a2e11bc02744df8e96011a260c72705ad0f5e33c8094836b15d44c5417d8e7e0c641bc83cf07ae05f451181b48977227c4c34485928e233c518893287d714944d042059822039a086c3eb040a12140868c5d0e7e2fcc25d871b101912ee102848507d6043462e87210976130436a84df12e6176c4b9873f17e6393226fc3eb021a3174102848509c2316a260cc5b040a12141f5810d18ba19b462f89a70c6a130429b816915b631e2260c97518b619e41f5866d0e4212ec102848509be2c344ef410d840a12141f587210976316c33c866d09821b54406810d09bf022c1c5cb1712e9043662d867b09821b5447b880d062219e427580430076081424283eb0e4212ec4ef85cd033a275c1c5810d15c6180a260cc5b0cf623d4102848507d619b462f86790982263439e854901161c744b982fd0e46039c42a8c79063e346446c44c1934e1b7436f8c5b0cf623d41d58205090a0fac39086790cda317c02785fd09820f0c63c830b116620ac43983ab1d0e1c12102c3eb0e4212ec62d866d18be19e433d804f0e1e1c4c27484ef040a137c47a8973011614dc4ef84e118ba13041e18c7905fe299a270c5370cf605a43918e5c89bf0fac39084bb09d2081427787130e1e316c3368c5f0cf61b5440688f712ea14dc26f8c7903ba0c3c43e44df87d61c8425d8c5b0cf219b4274820509de25d404589df0b9a203429b867b11ee22dc43b84f509ee1c3c62f81690fce15e42c0857d19ea07545b644bb93061b544c04485890a0fac39185be890b081462d866d18be19e41f58721097631e424284df134e21cc41588b31302254446c84030e2a1b0c28286370c7202e43af8501017e160c3b744df98b619b45f38c5e898326042e68868890b0fac62d86790e4200ec36a8981090a1cf44ef85cd18422242242c03b18b619e436a83eb0e4226043368bed15c2277c2428d6c8977081462d866d0cf219ec16884bb09821b5462d867b1cb9130639183ea897700ec349448598422aba22cc57b09c5112e3568868886f20344c1898f161e25d21f8c01b12a50fae08e8c5a87cb152468243c3863e154421b8a5c8307060c4d241a7834e24ea1d1c3510bcd0dfe4f3847c82071cb429b853d0206386422c853d0a6e0dfa081c5370a7a2884339810286ff1c9451042bd86f2049417442ad8a6e19b434280ae84f30bb40fb8a0105d5000606380011d2909464648bb1086a24ba127c5b506fe16d40fb82ef0b6a07dc2888652844315fc13c405980ce016210cc913040323fc30e8201118a23fc0748805120e1ca404680e6840324141008329118a287c47f88e1043219cc4888ca3121214f4336871d12161cf4572421991fe187450f88e1121a083c1798727159d0806470890f04022cc44864201921e19cc48886ad0cda242a0cac89f1305022e090853d01160654100860f0b5a16c44f68c0707ca178c28b42018116048467a8c6904320fac2108065012e38ec212867b0116065439e820084330484634853d15d214bc2f68b2e832b048429e819515d214bc2f68165165e16620cac1950a7a21d20cac53d0e3a022c09081951a361d742a180651ab6127c33d8c3507861ce4100c83d0889065629e871d011604840578ded0a2621e433d844b0cc611242d68b270b5e025c19484851c7618bc4f68011055a093c395408b824214f4045871d02ee0c742d68b270b5e1a540b2875d0892199c28b807f05ca3a140ca41658a7a) (ReplayFast.packedGroup 6 0x48c2aa804e800301e403a83510e62125c16082df00420004323814f017631cc0528715072e1a8c2f940bb85820f42052c2c106a20b7c398814f165201e427e80a50176098c665833d02e2158c09a87950f0a031a05dc0a509fa053c24b80210eca1e1c063400185820d4416f8731029e0084594800109fa029406383510e62125c03c82c10f061e1c3c8876504c6332c19e839b0ac604d2000c2c106a20b7c398814f092e008404980790e2a000405b887b19f6266a000c2c1044e1a6c1a882df0126266c1a88731029e125c010807905821b2c60a87650ee61e5c3c387b3000239242c280ba80eb024c03c835105821cc435786c7092e084c27c826f0abe162c03a8b2905be008405a87650ee61e1c3d9800102022eec221880512ed01d613783510e061abc3638731092e01e42c580230ee61ecc14185630f4a0b0438a8075037d0b8e2fe8ca084df0cbc16880930e061afc4c2899b05c6385a109c079012620cc38189670bf61dfc3c8826f08ce0d4439882c100ea084c23882de8427008c35f83510e62125c36386af00f20b043b2877301421e5c3d287b30e2a078c14180ad0376394205dc26f06a21cc416084fd01761c5409a8171042511c627e80bb0e2a084c1cc839b1142396a109c5f314a2084c450446786a2024c398855f0b3903ce1a887310b16125c03c82c101e6119a0e3c1c70be50a0e1a882c1067238b414181c688cf028438a44438af231a42ce40c380f20d44398858b17aa125c03c83510582030c07987148187190c35e80c2887b257c2c2897c87bf18cc4b7428190f620cc4e0426181262612061cc330d46030a079c563154606ec71640c397de0cf2050c2691a8e06fa049c0f301261d2c06180a10a921c7419180e281270284049893f0d7e24e4168868705f1028604980a104c219fc49c42618126028434683df11c9028607980c30ce61d1c2a4807906a20b043468bf3041627dc16d80b50a3e0984432867f12fa0a044358b53072e02842f942818c2e19fc4ca40a18d1a1d1c5f9820b05b602840a081d3140629ec3af87af0d76071c14082f284c30d44160820b05b627dc50180791186211c47988ed16a60e5c05b86170be609840dd8bef0eb21e7c36481e284170b443098ca681e70d4410580f3087a26242338b290602110a233c1dd08871a34477443d8cfe082a079c20b0cfe0d443988497170a082c38180790582089c34d80f3104631cc1e8c397199503ce113869b06a21cc424b8b851412082c06180790d960c3440d87730eca1ecc3c380f303ba1a3447640f389f20d441608b2901e60b7a186c725044d09261818c10841701e41a88731092e082c35f86cb0d6a263c406882f141216543b987650f661e5c5a98397060617cc4fb8a59038e084e03881348417082c750898884170c8475083510e6216545048079132a208c4cc86af0d8e2ed43c8877f06a22d4c1cb8c9b0be62bdc1088213049103ce1818000818f0c0c06340c381860254079820b0cda257a105c0f30186025435f867312c903ce061809501e61afc16083510ce619ec4068beb11ed03ce06180950cda0b44339867b1abd030e049872d018616ec56340c3861a03cc1a8866d07a21afc3398965041620bc43b80c287a3017c4af43a38e960e02079c66d0ce603ca186c09300f20c341e8895b12fa25fc49a843d08860e8c46844438e96206c4ad89c70cfe18b470f8982887b1cb41f3c293158d0f4618682d1065e32cc4af867f1b910c36186882712c221bc4bf8bcd01871ad436486cb00f20d441608bc3182a18dc3258bef1c92030c57d430d81260d4416086bf0c661c54284820b12b6260c186868d16910c360ee84ff05bd082e2748965158e1d24274862d06a21cb416082d1065e0a4c2b1810306721a341c38e930b920f44594830f1199024e1868647044e1c9453b838f01260c343398a51075610f432382c105a20cbc10583e7102110f63468092861b024c3818a77071e29440a284970582332c03c83510e5a0bfc50182db0ee61f94366869b044e19ac18684f909fa02544ff8400861b024c38182c1071e332c53b849700f229440a282ff14061dcc3f286cd13ee17cc35187a50376078c11180570fbe08a653b838f14a2051424b82c101fe1c542fe85630b35024e53b838f14a2051424b85f30582332c03c83510126008405087730ede1dac3d287b30f0a1e4411481a10d7e10f4594830d018e2c4427e813500e2228438a443d837610f40f141a192ca0684406443d871e0b4419782231792397a114ca77092e0e3c52881450582332c03c83510be6024c010876f0f0a1dcc3d2876b014202d42bc84f91672031c18689f7037601d40f181bf0d7e21dc4ee897481270b6c16f830b061a008c0dd880d0ee61afc114407980f2224c049809106a20e3c1d8407980f2226c45d8443087a27dc346888703ba19fc4554443916e22ec35f8383115510f63a48bf30606220a1f3c63307ab158c38a4079958e13e42c288a3117602541ea80c1110601e4455867f070501e603c888707bf0c0443240798d1a1afc03c43d589f20254037806d00d60154028805306a20b0416f866d0fda077433d8886837f192c0df42b187be31aa12dc2b10e9a06c412d83d487c30f842b48b4b09160f9c25684070f8a10fa1f1c6770ff10f5e26485cb0c01012e29a87f3169e)) (q (ReplayFast.packedGroup 6 0x25844b8840114fe235c1118325134a25844bf802d016a345c027868b0d0a0fe42ff42338bb6252458988d08463083c0218309046208cc5b78265004d186e4b889750c231b5c2ce45fb8d221a2c09545f388820a122f7c8cd12b22c4c4a245ed9332056c4ce4409881228f22aec39b050910f601d85ed0dae10f41ca8098887b24cc472855d125d026636b843d11d6083c04c443d887a1b5c72045ed809e25c44bf893b1c4a23cc2f5c305054a201406f8127031a0eca21ec8ed11ce08e447441d9887a07620d3c1a71329172e47588e115e6230a2e4c93b168223ca2e1c8eb11da23cc69b88e68b7725c44bf8b1911ad1676107865b16de197c38787110956205c4a388cf06120bcc66d8657073a0384159459b934a060c2d28a4480a30144639417380a22f62018c03100a205ca001c03100a2000a2c9c03100a21b6a08ac03100a20452054c05101510d1e0288346881300c402884088587014416143fb80a200c41fd429b8062014414d456380a200c453d42b3806201441594027806201440134555806201443d4451f8062014465c40778062014403b41198062014408c44cd80a200c4266439380a20e4a27fc031153d05d6028817489fb01443da402980a200a227dc0510f7d05be028816e89db01440188a1289a700c40288bee89a300c468044c98062014467944c780a2134a25ec03115450756018805103a902f60188051017912c60288bb4895b00c402888c0894f00c40288cb4892300c45f8447d806201446624471806222c2233c0310f11117e0188762800f00c4003445d80621d6a22ac03100a21d9a221c0310ebd1106018875887c700c402889be87a300c4028877a873701440188776870b01443b242e380a21dca02bc05100ad0b7e028876e850f01443b6428580a21daa141c0511171090e018805104850a0602889c284fb0ee46e28d4d13ae0eda0e4c309039109be49b85d1126509b649789d7119508be5d785ef11a908a6482893314ee25e2109c90112ae29dc49741d9921624e453b899c834f243447981a71349071e4068b19130506fe4068975161a263a0a7c2c71255051649589a3133604f63198a8e8207083c4d240378196313c0914035850e09b2008c5eb0bda0042018c03110f500ce2f58454806304f443781c7006a00cc42f8031006e040c2ed85d110c6219c6f683f308bd040e019814f10bd00d6019885f0206216a019c14510a600cc42181bf108e0c4409e886f006a00c43398abb10ed06fe09e867b10dd051609e886f0cf600cc421813d10de05140df886b108e076429e853710ce216c539884b0ce621dc35688730e4a041c43141d9828a28d442581bf0066210c1878760806704f44378145006a00cc570884b057e19ec2208846838f19e442b4145828a1cfc429815b10ee04f44378035006219ec4238305157505160a281c710ed074e2bc8a76838f04f4339886e828b05140dfc13d0cda21ba0ddc53513e105c6028857f0e6215a42b5826b091a050c639414f806600dc293414590fe1afc435413d806a00dc09e8a4110d504f643d867f10ee00d401b84bc820714741424101926e263c11788ee81e7260c0ad8984818f13ec4bc40bb8faa11f2056cd450d7e10f2048c60b0911023e34887c2803f014400f80310ef1014645d8051110e024434688b680df16b43ab406d849e146420e800905dd01ae06a85bd03e634ea028c0511175015638380538e3e0432028c06b00da014c037805100aa02b4456808f117e056c24888b6811f023c45b809180d601b4029806f00a2015405684911159023e05d88930e9202b4048808f11161a2c44b87751b2e0fcc4e385431106226c0608a6a811f1a2c035806d00a601bc0288055015a22b405d88930e92225c0478a351a0e040c2c988a681770c1405d40ad917602b40638673116d031e381810d098d030e127873881770e5454d40ad9176014c02a806b00da01bc02880ad0fda19cc45b871f0d7e22fa056c66d117500ae0158602814301a45938a2e80f31c944f94075864e035462a8d23136a145c3e98b5880e31c7c3a94001812602841a88731092e0004134802300ea01e4160887b12820e3c2f98a51037605143b987650ed61f943ee80ad0e2a158c5f88071044608a2056c2690c961a8c36640a1812601d443d80bb0002008c03c83510e6209a424b80ad072e17cc0dd80a10446077463986a30002008c1a88731092e09a403c876b05820b440618715008e2fc417140a186a21cc424b800104d2008c03c876f012621ec16080a101e601c438a40ad812601d44d683510e5a0b04168832f027a16540a28a8513220ce417e874d03620e1c1c24071800209a41a88731092e01e401187730f661dbc3d087650f2e0b040f186b51c9202b409a807102e2071a05dc075012626b40008023012601e41a882c110f623740638985017623e434186771336268c0ef81d70c2e18cc38a86c915462fbc3d786b51c9102ee0498001018e261403c835105820774187899b17062964340866b017625544d184950086124c080843308b904060498001018e0b041a881dd1336261403c830f1706296405d86bb03b2008c43d81d30cd6268c30b875f0f5e3924097875b0d0225540218cc511720a042f9827d0465031e73683e31d1e266a05dc87b0046077453d899b0cd6185c4d140a5823e) (q (ReplayFast.packedGroup 6 0x9a44ce8ddd11f606b446f830905590b562148ba0855b26bc134818312ae022c4c982dd158a02d459c85790c15060e0478183035f19ec47d418392f206b446f80e9030620140544183835a237c1848d191a21023e1348bf504d2060c229808e8307060c0d781ad04d2217429b82a7811605420c1c223035e02a4134899d135e26940c1883707561a444ab885d0116264c4e286150c1616042be84fc85371c9437d41af84d21e720d6c2690aa206b411186911b1619ec4ab868d035e264c3a983ab00ea24543ce82bf04d226744d28633030626bc41b80a90e2a1b0c10d8b6f097a1a9c3db82a6835f06b433d868d0d2209a4090859a835b23ec134899d035e269410781ad17e61d2451e89ae835b06bc13481ad01f61a2c5fa41af835e19cc13486fb0e4e383a134c66d134a09a414d89aa84d31c94342826910b90a6e34282690b4a2a9a145c66d012909a633f868512ae26bc14582690cda0a0e4c9809505050a464c9828385262b1430542698cda1a1c14589690d0a255c4d281830242237c29e864711f6010c14882d11a0a250c1888c7711f626bc4a182a5106e1c64104870704d2124c58182de82170c44084810b157602e40c8828285231a1409088df12ae23ec021828b12d2245418780c10522037c08442918a7a14bc21488fb134a060c582428b8d0a0a2c34388fb0522341c0908915055a19b43098425134a083c1fe4291935e1a144ab868711f6013c4c989c50cda0a4414d88df0a4233d42bc860b158a171c09c429b96be2182148c7271be50a2e336868715ce1c9c63e41cd85160732144c7271259098607c8cbf1881069633f8226827319b409c41958b8e06545e085d1034a0a2435786bf12e635dc3368727007d06965e085c70ce604e20cac35d0b8e2f0401f86730cda1e4c6c740f1862e37ea024c049063620fc16a40a9832a25f423f898701e202a44bd81a504c21d2c5f6829106d619cc4f2426188fe261c14880e704c2241a0d2c19512fa0a6c1b588ed126a0c1414880e7058e26e40ca897d130e1afc4c186730fd503ce0ee82bf06020b62054c5fd06d60a440738047034a260c0de895b0bfa0dac05488d10aa21b72054c1a501e6261c14880e706d623b40548cc7126902a60ca897d034a260c339897f06d623b431981bd12b617f440d868b103225244b58bc1008610d45f18aa101510a460d280f3130e18940ca86b512f906960ca897d052206920dec47f032a25f44c380f1037a25ac4c3819512fa206c33984c712fd06f64c384f90bfa0a4c0ca897d06d623b40de8935097619cc4bf8ad50dc21cc44c0834b09c506f64c3819512fa03c44c3836b032a1a2c3a48949138e19cc4f287270379119667a8465167112ee4c181950f150dae1b5898708ff03cc148c195052225f21b5c36b0d1a260a1b5c1950fc50a6e07982918d5a2f1a0cac4bb0d0e0a441b589350e9625ec0ca85d50d0a25243a48983099e039c39f8987103623b4600829a832b0654148836b126a1d2c4bd868512921cfc14987490c16260a0cac29106d624d43a48687032a1c9c073847f01c6241a0cac29106d624d43a4873f032911fe33686df11a21a1c07388ed06121d8a1b5c47f0d0e23b418283ab0d0e19b44bf86d711da19f41078aff1071014e0ad8052852311fc1b589350cda25fc31188d1060e0e5436b82910d0e23b2311cc130d0a1a1c476836b126a0e541078b99120e2b8407d867f0132260a0cac195130d0dae1b5847f8cfe260a1b5c66d12fe1a1c47686851292188c5f988d108fe0c641f28a1712f60dac4b5447f8d0a188c5f987610d0a188c5f989070d0e23b4468830f0cda25fc10789490c4636242a4847f12d51d86343870312f623b4468866d0d0a22a44a48623055a133c29046238ec2188c4bf47619292261434388ed0caa1d8446883090eca1d8c0734765930a12ee33f89830e461c9c25d4763858e0e5c41c4761864a271c38e862d12d6155c5e08a788c4b1c9c4c046238cda2612092c6230c4a04923afcb2d083a020a2d1c30913b108762d186ab0cca0872009c83100251d6e4188d788eb3091c22047579196252c51b892e8e6f26944c588d711e6331c49d43c181d21be41e0471b941e0bf468c42f781be0bda232c46508491c664db88de89fb28f413384fd0d4d0fbe1f784248e0b128c0b0c75d02c11bfe41486df8aa20c7c2bb46dd966e1a2c02783c2830f1a442a6815b030e33721e6c5f7079913f613f84fc8dab03542da87370da91b6e0338b568dab0c6c6a846cf80fe1452366cb4712f916de12384d289b316dc20b84d8868f0d1c1f146938892302232bc0d51c5118be06b877d00d111f61a4847980ae1b3a040c10d010226a222ec6bd0d760a120a4c4790e4624ac2fe8a69130a1174354895508f60524166860b0aca0e5c19f44798bfa29a4320864308ba05244aa445d8d5a266c3178ce0829326144c884cf0d5e26c435986b110661c8c49584d30c9e11e432b8581176e1c4c27b860508ba052423e83388caf0a141cb8441059e0cfa327c5710ada12f42c082de8c5f337c54386891c5508862a685511196234c3fd857f09de174c5c282211852314a310c44307a10ae615c897084db09b44a3435986b237aa308c90509de241a2ffcb7b12c10f7e1ef8970846718b4119896b120a233c2c28a7c8803088c3088dd484cb) (ReplayFast.packedGroup 6 0x1c7c4a886ad0cda2532046c08d1206026408587210151042e274810b0cf63734703410b823a0eac1004099823a0234462890310061c844e5888d0e3e14f4343890f0cda23844868043154e10a421784330a5e037c085408d8e7a1c7c39080e707560474046871d0a7a18b41638715013235ac1e0849a8133039c1c783ab0d0e19b404c82b8811b0c7417e871f0e4202a4073838f023a0b1c179808d08b605046b580e102ee265c4b181ad11e905de61986b30d62108c1d584e90d5a1c546f381c50bc217ca0a0c0e70e3e0c741d5866d1d020bf4073871f011a116c39080a9058e30cc18e81770e2a190c1d5866d0d661ac40a0850c82ef1c84054815b0cda09a20b2c13b011e0304073811700c21cf40ad89110e3e1c844d380a902ca25940bb853d0e3a0bf418e88f7038e17b433683ea838f0b1c2748be682ef056c4068721015213a41c541658e7a1c840ad811d0b5e05dc0e3897482770304030813b01ce056c1c1413b811e030407383450582018408b873d027605942d785490e3a145417e8b7683431dc44fc416581ce0d1416083ab023a0594654895e82cb039c38f872101520c8459a82c10e2a13a45b3413b811e030407383450582018408b871f02b6266439089a7015218d40d0808b17be25d2060c72300c1023e030872300c2045c08e873d02b6039c09d8721015205440b281d50a7a1c7456782fd0646077448588d5129a208c04588f1072e257c5d380c1011d077639e853d0e3a0c8c17e80e702a20594567811d0e4202a438f815b0cda0774134850d072e12cc29e8e4b01820a0c413894f11e6023e28283f507fe0bd406f80e10a5a171c047856305410a0e4ff89d911e909a6274896316922f344e8896483bb04742d7846483ab018408b813b02a21c84054871f02b60754277896f0d0e19b40d741d580c2045c073813b02a2059408e81d512162354729896e83ab056c38f86870cda06bc39080a90bb6047425541af92e625d447589d112e1059639e815b1a0a341c18c816503aa25ba0b2c3191a0a1cf40ad8687035d054639080a90e3e05441f28d0706320de4316816483ab0b140d7c2bd0c3e20720b2c64702ca251c24d846b12b105960ad811d0bb6393435684a082a3191c39080a90e3e039c08e815b02a2022c2a48acf02b6111c27787150c6a1c6c46c41518c8e056c38f8d6f0e3e04740ad83690c8e056c38f83f10e4202a4274815b0e3e100c61c88248277056c38f813b12721a1c33680c68283039c26981410d4a0914256856f0bbe17742c3855c8283039c3d5833e82771c7c49e815b1d2d04760ad811d0e7a249c5f6872302b6039c1908dcf17ed047639e85570e3a0c940ad8cfd17da1c8c336813a822f0184081c1030e46183a081c15b0cf21a14348871f0bf236140ad86790aa61a14348873d0e3a0bf408181690e3e17e408b88f516d2243a08bc6850d22130c0ad86790d0a1c7c4e885f8820719e4348868502b61c8c38f80e70bf237a46178dd8818f24f449f885912750186030868b00c21a4406389af04d226740818a3d1349040e33c8060818f018447d86790205023e2c38503028215aa030c269011e25a436c8957133a018408e88fb018e155c2a28979022e054404a86730a760a0a0a8c061018e155c2a28d93011e25e44ab89691592269433981ae818f018404781510a7a045c0b280c70779059604788df00c2054429e811712ae25e4589816513490546134808f02a212d404a415184d226744ab808f12d202a41498b3c823b255c047811d02a21a340d7c291135d05460478a14823b0474030808f0a7a16fc50a8986823b01844ab808f12d2155c2a289791b2619ec56489a480c301840d7806104d2023c4b4899d106e04740ea8151128619cc26689ae82a3018433981dd0e5205444d78957011e0a443a58bd283bb0474111815101ce07744a1832501ce0b4426f871c83bb09a442a899c83ab09a44ce81dd0602023c4e48968823b01840ea89870ce61c9408e428392f226bc4c989c51b2630043618bcb08c6174c0a5801e83ab01840478673135e255c2af829102a224540308673135e0c7c111804f1a0a04844a18d570bd625e2030c061011e25a413481510db2088c560808f012a02a413489690db21e0434a874713a6264a0a8c269011e25a436c8957133a237c0a88943060e0a0c4d28095015213a414482cb0536010c50287fd18ee07542c1850085370a0c030c8fb0d1a0182144c269011e25a404a80a909d226745e289a480c3023c4b48095015213a4134899d134a18cc41b89af0e2a018420489cc8507237c0a8894312ae023c4b48269133a19cc33d89af0df623ec0b280a9051206b62748a8f0c9629820b2c2690ce60a6a0a8c95702a226bc0b28323011e19ec38e874b050505964ab8269133a054404789690db223ec0218a73122a34144e2846282a3023c4b48269133a1a3459b88fb14e62452047c1510d16023a0a8c08f0d1a09a44ab82ad035a14dc04782a708ca0b540a885ad02ca10a44d2899d0c662a5c47d42d58e0a150a156c269133a0a9c4d2863312f20ab44fd88fa855b1a3404742a78ce6023a0c1c4d10585023e047867b030614dc04781ad04d20ab433c82a6855b09a40c1808f035a19e40458957138a23ec29b88df055a0c6416a82618a5614bc0c48260855b383c3948915057e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1447a40b3934e2a9c4d040b18a6e0ab44f6852f097e1a1422740158a6e0ab400a80b1016606ec099401582a61ca40c08015030a27b2159c72901510ab639180610e4e19b411342ab91862c3c47542a7832a2bac4b642218e521c9c03081950152088469841618a6e08cc0b085168543180430184cf10410a6e27580608523350c406428b80620302144c7230d5e0182141c9310af624da110c8050a9203a411088c484d31274355426594ee023a119c53713a908c6390822b844e01820abc15b1bbd054e0a981571671008e3168e448043008401182e08453039c49540a388f611dc2f9409f8146027a112c2b315dd084e06a8df883bb1ac414241db89fe1e7a0e9c41d0ca60b9c28c41c78a661eb2006c35b17320afc00641c5856e0c541e741a78d920a1a052c0b50149053650d86ce82830b9c28a410f8362152c03783751b3d0126087854f00921bc2095c2b7110902a6054898482171b1c25340bf93161a1436f8095129e25844bf80310af617344d2815b0c16268205ec2bf17c102e60d885af0a9601bc1bd8ce90a29023e047803901fe039c056c7270be1023e346893f0e5a00e46e2868701fe13040734039811e24ec01c8549015a239405c867f044a24e205cc08f015a038c0e280e6815b023c048c72d0d1a1a1c6e2408f807215240e9805b992a0e4201cc0311262258401c868700b500e6018872d16ba1a34018872d16ba257c04a895b007216242c5893106b6204c16888e91d261a2c18586cb128a0e143c380bd045500e60188a77126100c627c808f00620244056866d012a02a43438e7f1a0e00e409585c3017225d44b88947102e233c36b810a817313e404780910062341c056866d012a18b4054812b1cfe084a056c031007202b44cc8d15011e02446838e7f03b502b6048808f006204ac6838039061a02a42c284f90c5a1afc4ed8952806300c4056830d015102b62c28039006202b204fc09f05e902b611387271b8d00c6336808f025613e401c8687012202540188557063e048421e403189f20254054812b00721a1c01888e5119224bc49d880b18c608c2018c12b007213e434380950152123c2c28647015a23dc46d8953105e00c44d040ad89f2025405480390d0e0b5c3938b1101cd00e633f84f9011e024433980950e8e2fb40568d07007102b633984f9012a02a42c284e9044e1c9c0738d09077d00e6054858509d204ac27c8a630a0614040ed80390c921b2c05c80bf0e2a0b2428f408f812202b43a58381012202b43a5808f025613e43968141029a0c8c33d871d012a1f0c590853d015235342c285751a6e115a0a6c141011e21c4071814c8283023c05683ab0282069c19780a90b0a13a402f826b038e2b6c401890b118a1b2411a84fa83b3125428041c7828202a402f826b011e04ac3468673055618cc31f8823129a009c46a41a781521614274812b01ce2b1c48589db12010506047830c815b02b40e3808f0e5a13e4339868d012a069c0ec80a909d22b72056c08f038e1cb427c8717028213e405641c7811e1cb459088ff038e19cc346890d11c2187429284e2838f089c047c6870cda024409581dd038e02a433f81210bce1c9c08682290b0a13a40128afd057e023a114c58509d2009446d895311ee08c44d042138bb612aa0eec67f038e1a1c3368213038e19b40ee421381521614095872d012223ac114874b070225c427c82330c35080601d8dd483bb04ac02780a90b0a1cb4048820104ca29fc69b880503ba084c06f8a5e84cb024427c872d11e609942e44201920234dc48641dd919e232c69b88d6838f13e4145412b8d0a1a2c39684f9025613ac348844482571a440954025804a008428341c58e4e380a0dec94f0d2e25420b2c8c31982239208ec6cd12dd000e2c78a190005024627c8091023a059414581bc82cb0244336811d0b1e17342748569091a1cc4135856b028602443238165038a00941ee80570f92101c3058b4313422a9c0b841c5823a13a46cc41658cfe02460b281c7061a02a4048811d0b9a13a41d5858f044e1cc42b4856b091a1a6c0a1826b038a2cf4407894f05c618cc3e08715151e0afc1b24091823a0c3405481650ce617342c7809108b1075635f880c838f059408e858f03aa071c05441d589f2025439486731b8d071e2c782270d361cc413584e90b9a15a42b5848d0286071459e892f143a05320e2c94d1046182c02840038c0606740014165823a1a4433c868b02c905de2d188e482cb13e404a80a90b9a1cb42c7868502562c8415f816501fa00ec60e830107f21afc107860910461cc417986c70d8a0d8c1ce839f02e6119c30241658e5a13a42c78a7d076d053627580e6823b04743428e310d1604720a0c7290277024c073411d8276047433f898e8063010c63b84e9163e00b42808731143a02e4135803100a20b244ff413b89f204ec04a80a9144213a427c882c8277262433989bc823b1afc4c4894b0cda13e404a80a9144213a4281898b0d0e23bc38187cf04121b1c27c80950152288440f84e9163e140439886af07ea053416f828508861f442574117929634dc4b6410b84121b1c013408f9c961abc4a8899f046223d2046c06102b61cf408b811d011e0eac060813b02ca02342d785490a26145404cc43b093e12e2046c0e7011a1c7c39089511766026434b894e8133) (ReplayFast.packedGroup 6 0x2334188800d01ce0e3c3398da112c101ee090874717d900e60468031002e23a400b808d0062003407389311d1a2fb43a389650d7e2124621895e802f00342a480170ce61d1c346871d05fa00e418f87ab00f601e600680e7058e2cac60887a314d900e604680170ce600e448687470d16240434685490e3a0bf46d38087015234dc4824017802e01e4046872d0d221a1c0458d4c80f3005c3438079011a005c343867b0d2202a439687c316fe34dc1fc8d80802f02c400680e7015a0e3c0488017016e02cc044880d001a343c07340b78a3a19b46d385c28167003407387f5011902c6058800d01ce023400b8093120a048439d80868163024436f8017091e02c404389748163024436f848f002e02c404388ea81630034073808d0fea02b66d380a9002e024405689330242123c04340ad801a039c2ed84ef05f21b7c5374091811a2b2c04880ad001a039c046834b071e1afc6ae4091802e022c01d8090815b02b4044893e815b023456180ad0119005e046872d0d0a005c6e280ad81120c1460e4089901a0c4447b40178112003407387ab0d0a0234406882f11ee266449f834b0cf226841d7829f002e06446e386eb092e0462048c00d0bc6039a044c00d01ce1a14046872d1b8a1fd460e408780f614f400680e70116021c3d387ad0efa19b421282c705ed021e00680e7011a038c5c588e111fe2d34488407b8e8e285c346868b0ce60034073808d072e003c2bc8e6f01f62c0400680e7058e1cb450e8177192d018e00680e700c603ec023406382b600342328579192e00340738397058e05dc0ad806100bb003450e80e680b724cc4678307001a039c499834b147225b2014c537142e33fc18e800f0d0e1c14057400f8a6e145467a811308c9003639382ad001e01ec56c800d010e1d24007805b0e4601840ca803100f60ab401488f311d21a2c5f988e7175e230a014c00d010e1d24007805b0e4601840ca803100520ab41808063104e25843458bf3129e235c02180e902122ec45e780b708620c0415f805d19b602f4103862080c700a4391806100620afc156800f0e4e018c00680870e921c9c3458bf30112236470e88ca8113083c0148301144d021e02d807b055a1c9c04480871c29022600782ad00f600a41688200810f1c8c03080870afe0aca043c05b0e460184393800f032a089c30586af170d003603d8029001a0ab4393893d1276023c030815b10b224fa03dc07b05162d9203dc05b00520b44006800f00f61544391868d044101ee03d80610e4e1c84054800d001e021449984ef055a24ec49e8e83005102161918a0e80f71c9c396868713c1016e01482ad011a00e4018874b00b62d941918b8080b71ca40468727044e0ab40078085112a01ec393867f0d0a043402d4085815202340078727010a13bc4b988eb1c162b54326896e810b0234393822701520ab4014807b057e0b4400787270cfe1a142e184010e2a176c31d897280f700a40468031055a00e415f800f0e4e0d3c031c7290c5a1432014c07b005202340068063012101ee0068063055a02b2031c029011a00c415687270746018c487890d1206152458d8b3111c1018e04680310e5a0ab400783e50e5218b44b085fb0bdd00a6014815b010a0182014c00d0e4e00a449f8289127900a639180291736018c0fa829a80c71c9c6b386850e521c9c00782ad00c20654018810d045a03ec02dc5c30b3a16ea014c00f055a1c9c59086851b8100560ad8d6e801b00343238727002a1c9c00686470f1d005e685808c801b03041ca8063002e021c15f8a7705fe0d6c5a08b99140601ec0db800d0af227ac108802903c6016c0ed8c8a810f1c9c1138395001e0ab4486890515fa1a1c34088e10c3a17144ec401780c61c9c1138085021a005a042c7270349018e39382270062003c15687290c5a16643428e44802f1ca41ca800f055a1c9c36f86870d0a16ec72088a4801f1c9c00780150e46003c41e401582b608aa007c0c10d0e00c400782ad12c2142c156803112c21c9c5438962801f14dc00a8019082a320443c800f0dbe1a1433f8017010a1c8c031408580ce1bfa031c6870dbe15e4156872700c2170429483250161003e29b80151902105428b8879159a1ca40318ba9167e2eac2fb800f164e09341b781f70a620d02031c015082a14dc43c8517159a1ca43918c8100321c9c04283a500c627b42d98185010d018e04287290e46145c393889d00c6021e36d82590ca60b9c1a040638efa2c9a00ac2ad002a1a14031868701f6022407c80870312113c60340898a6e0e82031c0150d0a14dc1568063015e10941f780f880c7005403181ef1d0a1ca43428537055a1a1c10f8089010a113c29585f70cfe005a031c063002a1c8c03082ad0d0a14dc3938069083a08cc32980af016a07440f5867f00762bf415f86af13ea23d2058c2ad04ca07ea031c0150e46018415686850a6e1c9c43c842507de03e434380d3009e14540ae8129064a19fc16b803a802b005429b82ad0e4e02c406f8c4f1c7603dc0dd85170a2a02cc03185ab0b72058c2d88061079a022412c8341070e0e9c2e786870e4e19fc57e82bf04160bd2059c0b11c7608cc0348137016238ec11987290a6e145c62782ad0d0e19fc328872300c22e3c0598039043102ce15680610e4e04343858011180e10a405986af133e)) (q (ReplayFast.packedGroup 6 0x3407385d10baa175c1378d77102e04ec467402f802e00bc00380790d0e1a3413e402f805e0034073801b142e0bf418e87ab0b2e1c9402e80a8805f001c00d80170ea600bc02d810900c5016e0308007002e016c00680e700c2006c00b8195000e01e434380ad01760e3c3ab82c70df2132c3e38ccb0ff60a1c15c8435045e149c37586ed01da0f8a05dc251127501e600d800700e300343d5848f00f100be006801b05fa0c7403187ab00f1008e06a8551063e005c1e1800d08da31541768be50a35001e00b800d01ce001c36f8725026e001c00d86870dbe1a14056815b0076008c4b086d7005d008e00680ad0036001c34286870e4a056c01d80a90b9a15ec30581fc800f003407380170d36006c0568071147e1a4405485cd0046056c01d809d02422a3c27a84f709d22ecc5d38bcd10260f4c36b821b16de2f8c13386c108aa001c05d8024824317fc2bd860b0dee0406319894c813b362c36a844c804702b400d8a3f01521734348831f002e018423a80310a8a15440114071801a039c00b801b00e20184018809d0d1603ec05fc09512620a4c50e409d8036005c3a98cdc80e3003400d807101ce005c18f80ad02b602fc01d8095015218b45e08a8f013a0f7c2bd860b100a2aa430181fd01be02d40c68559024501c600b831f00362b840908070813b2e8c4b04053801a039c163823f013a294c19b401b8202014c336801a811302b405485cd002e00bc2bd840505421f9a017c0b712c90096327857d0ad9006e017810102b602b400d893f101a19e40ce8953004a102c04488f700861c8405485cd0fce15e40cb4025803604040ad867912ca02b439084590151006e08080ad001a039c0a986790cf6006c39280a9016e15ec01240b79262251440488e8804b1734274860b0ac22a3c0128bb7129a04c40c1401b8e4238dc05b801a82a7040438f8101005e102c0ad82530cf202b400b87210152173400d84cf0e0e112c6f3413b8d820c1c0ce829d068e28e2017c02f0202056c336871f1ad9040601780ad002e01840188679020225640ca82530ce612144ba41018cda19cc0068061002e04046e3857913d2044467a4101801a02b4054857f1b8d017603080ad0afe0172060c0610062005c00680e71c72121a017c017001a039c0608101005e04de030829300621bf2017c51d0182005c0ad81010c5a02a40df851d018200bc080862d015a17445ca80c1026e114c28e800d01ce0404054862d015a174432a857b100a116c0758a8f07c2274a09bc0c1005e040405480ad0ba235d42bd82a0805f19b40ad803b0cf2030408080a9015a1c7c71b802f003504ce30386030af615ca080c0c10ce6040401d872100c200c43368b5482031474060800d01ce3a3401880f98e420182060c0c1001a094c00b867b0ce61c9439080611b1a1abc73440c1801a094c056801701ce02a4060867301f219bc38f80611b1a13943ab40f981821c7c07bc0a9015a01842bf800d1b8d030612980c1015a174428e89f9015219cc5758290818302a427780ad0ba2147433d86730cde043455682ab1192203440488ca815b005c00680ad01fa189c06080f7015a03f4194800d01ce0b1c00b80f711de24dc056831101f22fa456b40f98202018400b80f9131e03dc477867912961c7c4c686ad03ca2622080c00d01ce005c07b88ef126e03e44c782a5015a0c445dc40f9802e24dc07b88ef001a039c33988491315030600b800d01f203044b640f981f219b400b80f711de02b407c86851296010c49b83110242040207cc00d01ce005c49b838f015a03dc4778311103e262407c898b10da04844c787cf054a291c38383b30bc20b0c25481910735048600b815b00c615043f840f9802e262449b80f7015a19cc33c898f0d5a263407c8071142d03e64778989001a039c356898d1296257439280f8822f1afc03040f9835a02a207bc01701ee03e4084895d0062018408b8113023313a405e4117802e03dc34380f902122574018806117ba2622089c00d151e039a084c017081614dc23a40f9815a03f418e800d002e03dc07c806108160fb207cc68d002e1a1c71840f7802e25b400680c1815a03f453240bd8e4202a2056c0bd002e02b40ad871f02f102b63368017018225b405e80ad0d22252c4c58435154e2f6a060c0ad017a005c00680e70cf6102c343898b012a25744c480a90c66103a056c0170072005c05e815b015a203433689890d5a2f6a056c017015a02f4060868512960254054898b11de056c40681e5022d030600b80bd02b62034230898a815b02f400b88d3015a02fe07d86df0cf2061a05ec0bd002e0184343868d017d02f605e8060817f1e4c40640bd802e234c018895d001a039c000890907861b7c02789890d16075205bc27b015102ce479893b001a039c72a806313420a9400b898b17ae32dc48688d7017e1a52031c15b00c200c400b800d01ce018c498895d012a2df450e406382b601840278017015a2d7c031893b131623cc46b800d198e039a058c12f0675018e00b8062815b005c01cc00d096d005e00b803901230234018872d0d1a2e4a043c08d00f7003409d4039801a039c0468031002e00e404989028073005c046803111d20034073893106960e3c39680390bf601ec4668311010e30944b24087802e023401888e9126200e439685fb00f6) (q (ReplayFast.packedGroup 6 0x8e00380170042251401880610e4202a40ad8953011a252c39f8319146a0de4011894f17f619ec08382bd0ab601c608d82ea8047001c00b8021128a00c40308379063202344a5815b12a61c8405486f50af62ecc2808b630ad20f5c05582b1091622f44ff837e80431a1400b86790042008c00d8a5b012a18b4089402380420254316800d01ce056c03080310bfe2a3a010c68b000e150400680e7003602140b48103008d006e030803116b9005e00b801b0046008202ec169022d008e00380230d1619e42a681690d0a018473d800d01ce0e5c16380070d16153401181690d0a349c1db80610d2201742d18c1c80bb00340738397058e001c34580230a9a05a43428d27076e1a442d188f680471a2c0118685164200346da80e680470034073872d0816023402340218cf2153434580210d0a3532010c0070e3e02140d7401b802e251c29b880f000e006c4a58021103205a44a980610046253c3e186d70d0e239c01482090d8a00e4054805b8afe003407386c70f8e0b7c50484bd0ad60cc430b84d2807314dc54540298b8e173409c80a88047005c4a380070042206429b816900c2254c3368488804300340738901000e008439f80628043003407389010036005c4a38007142e0c8c07f401b802e251c003800d01ce02346838020802f001c00680e7002e006c4a5808d07ca00860008900803719e4003868b0a9a006c0068319159e0c941918b0701cd006e00386850e3a283c3a583b8802f001c00680e7002e0d845f980610e92000400d890101f6195c3e1401b800e2fcc3a4836100c217f400686910d0a372c6cf89b5068628240544017800e0034073801700361a2c2a680210e421c7c3428a0f05fa0e5c054800d01ce0b1c2fe851d086e37845878d6880431a2c3428061001a039c1db80e90392304200dc01711ce232c0748309001a081200bc00d01ce0b1c2e8868d0d22232c4a9880f01d217d4054872100c20e5c06e8af70a4613cc27884b10f8e1e443e584ff0422070421f833f00e604d2003c021005224cc00b88c901d2001c47f800d0492039a00bc029004224cc011893f000e23fc00d800d01ce00040308691125e005c4988721007234dc0544017815a00a40108933001a039c00b8023127e006c00388ff0d2224bc267826f0c0e052c3d580fd10162b3c273858d0ba614ec0b98471069a090419b404183860182010c0290046016c4ba805d05fe001c0068acf15ae039c60880df00e20d1459481d703be0e2416d809f016a0084056801b002e28444f58327189a0d6453a800b028e119c0c686910f1a047c4a383fb0082118a038c071015a008c02e82ff001a039c1a283890036088c0148007159e005c4b789991aee208c6088ad701da03ac19b800b03821a444a680770dae334a038c6870035016e056805d05fe003407383450712006c1118007159e1744608845b01da03ac56b800100160cdc03081c10e4202a4277805a80bb001c00d805d0d0e242a02ec00700522414011891100361a4448083570cf6243202dc17500ed00a60038017001a039c0238687001a039c01480710caa0254054805b000e2b3c01180ad00ba173401d86d70c2e048432d87150cb22ecc5d38509139610cc506816e80e300a402d8023015a01c404a8961015215ec2e686f680e319ec00d4029805201c449d867b000e00a447f800d01ce008c07140718052001c47f8017001a039c32a808f00c2102c023402980b6008c00b80710caa006c2058753005101c602d807100ea1a1c05940758cda01c603880071216008c48886bf00c21c7c0038023161101c6003800d159e039c1a282ff05b602d429b805b0466145c2108bbd01be1262031c00100c1016e0068017000e039c34880468073008c05680171b1619ec343893b104e36444b8894f132a133c3a986010e4202a45bf857d0b0205ac2188114805f134c01240238d1a006e00b8039000f005c00680e70036001c0ad868b00c2016c01880be800f00bc00d80630d0a001c0c38022800f006c0318685000e2cd400680e7012a02a4207802f00c61a140038e370075018e003810d005e00ec00d80ad00b6025405480630af602dc3438e3680c7006c02d8095000e00340738063176606f2031c01b00b60254054802f00762c74056405b805e005c1e18551009e027403a402f80c6006c017831d00b601e4038810900b901e6346806280e31a1c031405b80c600bc038806102b6016a038c0630d0e001c1134063803600bc03c806300e101e603c80610062001c00d80ad002e00340738b790ea6022405d8a1705fa1eac16382f3018e083c51b88c28177006c03840898036005c006842c80f3003407382c7091e001c390802f0036056c08680ad002e1eac23482f3018e02242168071041e119446188e70af22a42017c685005e006c4ca80070456006c0038156805f1a4400d8007005e23c447a8079187500be00687ab091e003460d80e6800f00bc003871f00c203040188a8280bb025405480ad002e01742e6857b050623344b2819d0265017605680950152173400b805d0542116202ec9650ae61802017c02f0d22001c00d868500ba01e60ad800d0f56005c03080e7058e123c056873713b2059202ec71f0e4a03da017c71f005d016e00680e7003602b4343826d0bc60ae436b805b045e121202dc0ad002e) (ReplayFast.packedGroup 6 0x8a018c975102e25b42678c01098a042a011c05500621954390803b004602a202ac01b002e114c01082230caa1a544068007001e00541f2803111a61fec36b806116ea233c038802900b602a2018c0210446195400d8015001e005c22986df0d290086003800f002a0f9400b8453004200c46458a3502d2015403a80d50d4208cc027823b06ea03c203ac01b11861a1c1db40718036005400789b500720eda018c02100362034003800f002a0f9400b8023015226d45ba88d2804734dc00b4021802e001c007801507ca0084477801b11ee133c3ff80230e1e03f432a80310dae2f8c669865b00761c1c133806104fe129a010c0230e261c3c07e86550036001c007801507ca005c3438031004200ec03083b900e202a427b84f50afe182c054857f002e2f8c00d882f001a039c1cb807d03260a046be810505f501c600d83ca8043003c00380150d0e006c1f2801709de10d4054872100420ee2011c02301fa195400d8007001e00541f2801708a600c401d806100aa01c434a88f711de00e4039c60b0afe02a2038c007001e005432a802301fa00ec02a801b07ca00c434383b901fa195400d8015002e114c00680e708ca15e4305813d1331015600d88eb0d0e353201dc01b000e003c00a83e50632005c229871f0e7e05f450b829712ea25b42678b888063001c007801507ca0c6401887210e7e285c5e040318b8e006c003800f002a0f94006803f0c2a1a1c2084023802e1474003800f002a0f9469b8a790152065407c401b800e003c00a83e5002e20643468023003600ec01888eb164a23ba01dc0230036005400b8453000e003c427881907ca234c59288ce8063008c107800d01ce0e5c1848bbe8047005400b8453000e003c339884f0d1a206400680e711ae23cc66189708037005400b8453000e003c427868d10320f9400d88eb118623bc21a802181d2037200dc70f002a005c2298007001e213c40c801b13f6233a00dc713001a2a4c0734015800e003c00b80150046006c0ad87490ce60184570809500620654316895914f2258200dc023002a001c0078319002e114c00d872106f21fa4054803b1782015433d802108d618cc4c5857b0ded0086003801b002a1c8401187e9178200ec03882af0042262202ac007001e006c1bc81690e7e008c18c80548077008c00d807100761c7c71b401b80e2006a02dc6c50412016a038c023007601c40308031002a005c22983d312ba0d9c5fc80a880e3001c00783190e7e05a41bc868700ab01c415e4023802a001c0078319004600c4030815b0e7e05f402a868702b1015600a8023006201843908055055e26242f4802080ab003c00a8007004600c403087210152005c22981690ab60de439f815b063211ac319863500aa1734039857b020e1bda039c15b1805015600a8bda8047005c00a881312ba2334011815b0cfe1a3433980610bfe257c474809512c228845f186c90d9621b400680e70f8e0a1c4f183e28047005c229801507a625940078007004601840be829700a9008e00a801708a6305c1164015800e003c00680e7011a341c73f8031119a02444748e21058e2dcc18482f4801f0034039808d002a00c4011800f0cf61d42039c00f001a01cc0734063854e234a00ac00f0cf60054011c673001d00560068e5f002a005c2298023000e003403180750e421c7c1b08151015235c43568973161e236203ac11700c700540068063132e1c7c22240638d5e0054011800700c202343908361023a2622011c00f002a0034073801708a619cc0458072802b19b4007c00f002a0254346800d01ce018c011859f008d018e0078095002a1a3400680e70a92011a011c00f1b36025200ac00f0e4a003c3908061002e114c00680e7002a024c6e04015801e025400b8453000e14dc6d6852902220c94057400f8046018c00780150046018c481807b00c1005638f8014801f008c0078063120601d403b806102b61a1c38f88e9021a28ec4b0407780f6240a03ac5fd001a039c6dd871f07ce0182031c063001e02a400b800d01ce01d40308cad120a24343088b2480eb0034073839700c602a400785cd0bfa005c229800702b61c7c1b084370b76100469b85cb12e61a1c35681a080c7003c2fe85370152001c00680e700c60d840308cad16362bd2031c00d001e17f40548537002e114c07380af08ca10941f784a301be32fc210868700c601846568af480c700340738007141e0bf4608400f8046018c007895d00ea001c00680e706c22fcc3a480470d0e0ee203ac00d01ce0e5c29b8c0d1212005c22988d3015e0c0c3fb8424801f008c0078075011a1cb400687031cb101d6011800d01ce0234481835112ca19fc346895f01e623a2007c53d000e1d2c00b8453001a039c50b8bf3001e0c8c0578acf0b5a1c1420a8a4f160d018e054801700c6021c48286110bb60aea031c075002e24244c5896d131a10d4577800d01ce263c0ad806280eb02a40038075010e241430883a30bb62ab44624075801a039c484871f00c5008e018808d00c2008c48480a909d21c7c0da4023815215ec018808d001a039c2e680231d3e0082011cc3f002d008601880170c1617b200bc00d01ce005c01089450062018404687211766008c4808075129e011c5e18687020101d600680e70042008c00b894500620234039c67b008d)))) (q (q (ReplayFast.packedGroup 6 0x56323801b002a02c208ccb31007d005603986470036005431a8119151d045e19780be8217164411a40a38e2601ec03c8089017a15ec08540158c8e006c39180bf0c8e042400a801b0e8601cc08b87390af21c8c11480bd01121ae435b863500f601e41cb80a302361c54352811c81470e5c05141178e4608a405e834306f2015416086b90d6e18d403c83970e2a13d419c85b7066d04565988084802b191c00d80150179044e02a80db15690056323801b00b60054058c7230451005603b838f00f601cc35c86b700f20054051c5cd0dce1ba434f869d022e160414383e3025e15c4389833e802b02c4323801b0e6601dc1c7832f00f6173403986b90d6e1ab431a8079002a1aa408d8245048e160401282e3066a0ccc3dd8113022a01843788053147206741888e98802b01dc1c7807b0b9a01cc35c863500f21a9408e8bb7002a159419f82cf059a028a00ac07b0b9a01dc1c7811d065e15ac00a8714816301dc03986470212006c35c86b70c6a01ec03c8723011202f4114838f01621ce42bc811702361a94547811d8e26159c19f411b8d5215a412384f5005d045e37386e90d3a15b4097812d0ab902c603b8723045202f4044807b06861cd40898009071e1ae435b807902360a1408b869f0162132208bc6b900f21adc1c7811b05c61eec3568635022e018437884d900a611cc51c819d0d520c441d882450551046e5db812d0cb9045e35c8635022a1c4c16782cd01461aa419a8570822b1adc35c82df050e18d419b83390d4a0914123812f09a612f41f183f708560fa2089c07704520e3c35c86b70c6a01e402a82c102220f546f84111871e043616083371be2090c12384f509a5005611482cd0029042e085847b0ad1042e38a8561059a134a084c07300e21ab401d4107871a04bc19d8339075a0ebc12f82470e260b3c0c7816d014615c2081c63b0dc6281a080c305010900a62ca802881f7157c2e040f98abe1caa054c5a9015103de2f280a881e7168405440f18b3e02a2076c4830151030639080c081d7161425740e98afe2872032c06508dd02862a380a081cf019c3ad4007800e324a06dc007172d031e0038d7a8183001c0a440bf800e053a05dc007028902de0038b608167001c14a40af800e374a056c0071a2502ae0038da8813b001c7484099800e036a04ac00702a9024e0038d648123001c708408f800e390a046c0070655022e0038e168113001c5344087800e0cb2042c00711f101ee003899080f3001c4194077800e250203ac0070ea901ce00389a880e3001c4d64063800e26c2030c00712a90176003897680b7001c4b34055800e244a029c00711b901060038698807f001c4d1403b800e266a01cc1e9042d000e00389911362000c2e680348007001c4b3858f143a08a43818003056500d639280a88053066c301402380fe1b3c1788516801f003c6aa4021800e39844a0401b800e367200bc00702cd00560038833125626a4098812d0145003e3f984a3042616f46a9837117c90036003874f0131001e0038015001a1c7c03080350152003c010825300520f9403180390036003438f802300c200d405480170afe2c3c305880c8073006c0038015001a1c7c00783e500c200d40548029002e25b44dd8974801b008433d8039001a006c6b3800f002a0084129801b000e0f9418c82728073003400d8daf000d003601a800d00aa1caa01ac0210e4a19b41184021804200d405440218042006c4d08039132a00ec030871f1afd00ee0108039132a006c44c4039804200a44b88007001e00541f2898b002e006c4d0805500c215fc5584035804200a44b8800f002a003407389b511ae00d43438cc311e500d6010801b0e4239ec03040298042006c003800f002a14dc0b480610052268401a803907f100d6010801b00522684003800f002a0f944c5853702d201840118073002d00a6003800f002a14dc18c8169002e114c00680e704a619b433d816104c20e5c06b86630892199c03f8053039e07b403480290e5609a4018ccab0d5500a600a800f0a6e005c2298007063219b400682530cf60584130844900fe199c073839700a6073c0f685a71b35008e00a8007001e0c6400680e70b8e00c40118c0713da173401480a9007e19ec224866718820e5c0888cf50b4e014c2704031802a008c007800707ca00844c5866d003614dc4c7805d1311008e003800f002a0f940ca80408043006c003800f002a0f9400b84530caa0084111869500aa01840118195005207944c740238036005c22980210446195434a801500b6043437586ed0da20154030800f006200e4054800707ca00ec4c7857f105e003418c853704f2035c01184cb0332180c4f1818d07360a1412e8069083a33d4329826905ce00d40e5828d04ad016e00d801708a6008411186550d2a01540308015001e00c401c80a9000e0f9401d898f0afe20bc32380230086003407384c50412132c0cc89e300b608341cc86e50cb601443888cca80b70f441cd84bd08ba05c201dc0150036005c22980210446195434a800f006200e40548055000e0f9403088b503c900c600d801708a6008411186550d2a0154003800f002a0f9401d80610046010c018403b802e006c22980210446195434a805500c2001c007801507ca147401d4055802a003c003873f06f2030a01dc195175e) (ReplayFast.packedGroup 6 0x2c1358cc88057001402d80bd09d2125c0ec40138452005c031800500b602f40398071017e01e41cb86b10d66002e2748c510e2a190c35184d3067d002607b852c800b01cc0218057002601dc0218005002e018c2d7809d008a3204289841d001600243918d230f4e1b3c11480bf00a6008403481f105d20bd454e808d046e037c02e81e70a5a092c008400b8086004c00b8063000a01cc038809d00ee0114323802b00c201e402a80db057e07fc30c8ce5016a1c8c05e8229068a37c45eb833700160b8408380a7048e08940dc40458a66152c02e8053153a02c2009c043005601840028045002e018c2d7874500261ce405e837906fa107428985190a66152c02e80971a6e0164338803e808b010c003c66b007e001c03940438056001400d80b7021216bc0778723017a02fc02180b90026136c5ef805d0a66036428983c5097e004452686f303c1010e05e80ef008614cc2a5805d1632014a021c5af0e82145405a804301aa019400440438686044a015c0050a8e00ac00d8109019e1d042d780ef0e46137428986310a2a057c1148417081a05fc0508013033e06cc347827104ea01dc0668085039e1c3433280aa805700143408017190e018a00ac2eb05de07d4043400580e6001402d802b0452010c03d8015002e01c40408063011202f427480bd00f2090c060404380f6163c2bd80bd00c500ae00a80170215005601580150cd600ea017c671007500ae00a803b00560014021803f00b601cc017813900c5010e042811900e500be3d880bc800f1a0c08a4005800a018c00b8015007619ac0028063002e00540398007007e18ec0178a3b010900be341803a800b1c8c00240258c160182002c073002a00ec03d8229008600fc3358071010202f42e680050d621acc06086a5005d001600a803b00e60114021803f0cd6020403886b30d62011c1f98229017a00143388084800b01ec337806100f211ec32084f5000a173426786b318020fa42158025176e04bc1cd8134808f00ec335807b017a17341148671011600ec28c866b00e201ec3378c8f012a01fc1ec869308e600be03c802f0181010e05e80450452010c00a803b005601ec039804700a61734370863b0e5a00ec03c89ff09de13d427b805d0332319c0308c2900da11e413582630d52159c19e406d80f203043ac8134808f01ec37089ff09de017429c813f185a348c069841d0ca2011c034868301ce01c411f80c0808b08a400a803b00e6093c02a8045007e19ac33880e2808b1b8431d807b015217342da825d0af2011403880578d060484042404580f21ac406086a50235010e00a803b00e601ec03c80770086018c02b8053008a00fc0038089017a1c8c114838f00da15e412785b500aa097407f8345021a1a0c358807080db01b465d806080db18ec03c881500ba14e469180550cb22a1c081842f02dd011602b80530086018c00a803b005601cc391806d00aa01dc03d807904520d1402285790b6a02a412e85cd02221ac43358070805f091c0174045817a022403b822900da01541a2838f0cde036c56b8203066e0244022823f048e01d429c813f1902144c6eb80cc80eb018403d807900ba2f3c61484d280db035404d865100d9015e0218063002a00ec03d80c300aa1c8c1278099045201d40518077071e06741d783491366015a061c0c30452010c08540c380ee335c03d40578e0601e402b826b08f1026606181d30011015e03b80a31471010e03b8015005601ec0398079002e1af435d80430e5e165416f878500ae0674051813c80af01dc27c80730076014c02b80550cd600fc31d8715190a0e42021c01700ee005401d802b0086014c02b8a7700a9015e03b86570cd6021401f809d02022762021c073002e01dc00a803b09f201ec03c819d00ae0b44051809906be047c02186830109010e35e86bb05be1e1402180c8814703f4010409980ee051403d405781321cc2015c073024604740298137010a028c099814705a213e403b831100f6067403c811704521c8c09d80630d5e1af4398835f05be015c3c287db0192010c0154147823a014c0918077026e021400a807b00f2125c0a38229071e0c440ce83b5194632f423e83ae828f0474029812300ee04dc042831100f61c8c031872f00ee05160ce813d813a0eba09dc6bb02171c8c03140a380b61c44039810b002e01c403186b30d62028a085c703023a016c029812300ee04dc042831100f60674389801500f204ec1d7826b13660ecc14c813d021611e209ec58f09da2ae209dc123013904de00a803b026e04e63418016809714d420d8b4f191e21e4127804b00ce03ea08ec11d00b6048c03b8015007601cc05f82bf05920b2c02a80d50e46018c00b86bd0d761a04030813b0fe604e209dc41d0ca20eea09cc07b00f20174063802905be2f3c221411d80f6047403181390af602f209cc11d00c6048c03b8073027604e404e87130a06011417e82d300aa2d8c1b980be82771c4c0ec413980c61c44051c723014608a208ec12300ee005403d8073002e1af435d858f14ee01ec2c7803b00e60154335803f023a1cc404283431cad0476164820f023904de0318723017d04d635981dc82670afc02a4123857e015405f872300c6005c00a803b1416021403981218cd6046208fc68100c1047638985030a02198439883db0aa9)) (q (ReplayFast.packedGroup 6 0xc031801700060224005803f00c2001c020800900c601e436b80c100d6028c114805b0b0a09ec11c873100f601741a98b6f0072004a005c00300c6005c00180630012002c00d803f0dae02241d5801d00b616143448085004601742ed8a3b0e621b1c362863f001d008e03180030036147401f80890d120214005801d00b6161427484530e4e002403180790d8a1b1c10786d7045202fc398871506aa18f4143865f0f9a09da00ec0030d12106c019400b800600fc044801b0006018c00b872700b21a240658085041e002c17e8309014e014c04180c48037000c004806300f200fc36b8089075601ec00385cd0afe1abc36386c50d1202143988209001e016c05a804b00a6017427785d9087228b40cc8569190620ea007c07909d215840a1809909a60cc431e8714801708a405f86d2801301c4001c0030cd6018c001800900b600a42c28675015a31fa004c0090cd6000a004c01b001e014c114800b001201dc05f802300c601dc1c7834b000614cc33a8227143a0cdc3778579047e00c2004c00f00a6002402e8b19000d0026005874d001e002402280030cea0072004c53301ee03c40048c6902f618aa011ca9d00b9002e005808500f608a40078053007602fc003806300f20c241cb82f3154a1b2436587c7040e038414282df097a1344547400f800a1c9c03180790046011c0078077007608a41a580bf005601745ef8a1d0c6a18dc31c86cb012d00ae0318c7501b100a604080628047006c031800f00f601dc114834b0126089a007c06301ae01ec02a80bd000e15fc3988343016d002e33b8003800a1c9c03180070452002c02d85850006287403b4003800e008c001803f0d02003a011c00500061a0c0428007001608a401f802300c601e434d805b0b0a191c381807b0b9a1a04045826b00c20d54614805080471a0405f804f041e0e5c01185a300a5008e05780df15ed002e114800b00ee000c34180648017000c3408007007e002c007c05d0bb613bc53c8060801708a4001809d00a6000c3418085061227f401f40038036000c114800b00ca01da001c0630006016c0058077045200141a5805f0069000e003802b000e002c0028003007a014c34d803f0a660344010800f00c201e401f803b00ee08a41c7863301762f8c27b84f50165003e03c8063017e01dc114838f0696028412e808d05e6084430b80228007002c03b8005007e000c0078085015608a2007c07b001e018c0298077146e08a2007c06300f208a403b807b01d20e3c1a5803b00920184364800f00ba031c21a8b250052037438986cb00fe0ce2005c01b000e021c003800b0057017427780ba801701cc06b8053045200fc05f8397001601ac0154073807601cc393800700fa021e02d84e9017501f61148007007e01f404280bf01762a4c277805300ba032406c80c30946024203ec06300f208a401d800700f615fc1d5803f044602fc05d839709ee13d436487c70d96021c14287bd088208445df82fb0172041403e407380e6018a058c53301a2071a03ac0eb0161000603a800081b7323c0004015802a000206ccd5500010126024800081af043c00040d58cae0002069c77d000100de01b800081a31e9c0004099813213ea067ce13000103361dd800081970dd400040c98fe60002062c4270001030e1bb80008183282c00040bd81aa000205cc099062502de175800081630264062408383ee0002037c1f1000101b60fa800080d70c540004055862e0002023c00101e2399201cc0010a7e07d40d880b10ca6127c25184130c5201b40088255007100f60358000801f003c000402b800200ac15b874d0a661e9c02a803d008e36c40fc81a900de020a015c001054604ac015818b07520dd426d825a80570004015812a80ff0e1470d4069800210741ba841501ae143c03f806903e22afc17483c9078e2aaa019c001191e194c3be8b270a32144c03f862f05ca0b9c24080328137000418b854b0aed00ce0928a54801b00042998d5518d2003428940238b161624142809b012d0076000801d004616b41ba402380021bbc3a68533003a2c9c15a81a3157e18343808022803b000433b86ef0a6600cc6348513193e1aac0e686691a921d7403f849f003a1c2205aca49000102ce1638bbf05ea039414040b180020dd41b640af800206c418b853f024d02a6000837500d207dc053c2e90001012e025800081471d7c000409d80020c5c29c857681370b3c2204055800207cc0f48b2700a900f600082b7021e0c542998b91038a295c26d85ad028206a426a8ddb007a011a04cc2d10001025e2c4858b050a134c3bf8e48812b018c35f803a80b303cc02c4093941200d2039c6b500e5011602280f88123011407d4003808a000a006c0450019023602280b2811701140574089808a024a031c04500c5021e36581a6810300d41134075862e06ac068812880db032c17640658156021202cc4d7083203b4252405788be191202ac14d00d101360808076808f08f4347804c80030004022c71f0009010e097812d02620a1c16f859316de110c31e842f0cb100060318055000208a400dc7270009001e01a8005800a042c00b8007010a01cc09082268027009c0294007802e1a0c1134005800a006c003801280570dd426d828e8017168c042400584520e5c05e80bf000a016c03980790056) (q (ReplayFast.packedGroup 4 0x1fd403b400180c608a405f800d002a00d4001805b09d2004c0308715000e06c402a800100ba201401680df014900061148035002a000c02d801300c213a405f87150002001e031800b00f20e5c2c284e9001e191c00680850d36014c184802d0a02307c04f83f5040e015a000c007002a00d40018013001a013c007853f03620154057800101ea11440548017003201bc06d80a714e2107c24f83c50d5609540084017800e019c07a8451001a00dc10a84810439000e0038003001e19bc04d80531632017405880670106034c0678d1b00d10056031800900f600d42bf85cd004a004e003866f001d00360048063000e1afc017400b8caa001e00d800900f2018c007806d0ca60fcc36286c70d5e00fc0098061001a016c00580770dae2dbc69a828505be1f442488785000e161401380750a0d004e0018063002e005400580128037002401f8085041e002c02680770dae2bfc56b40158d12003a006c0630006005c005800d00271c9c047400d801e01b406a86890ca6004c031800300f20024007841d00c2014c36286c7001601dc01f839300ba00340788511002a03341a1822900862d4a009c00f00da194c1f9868900c2002c06a802100a601ec0048063001601dc0ce84cf0d8a1b1c2318a8102d61da414e8595003d003e04a80088017) (ReplayFast.packedGroup 0 0x14393800900c608a400680850002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h63 h64 h91 h116 h122 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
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
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3906,(R u1 Z15 1),(R u1 Z15 1)⟩,Z897,Z1705,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z309 71),Z3976,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1122 7),Z1884,(R u116 Z2685 116)⟩,⟨⟨Z530,Z4051,Z530,Z530⟩,(R u27 Z1377 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z723 71),Z4135,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,Z2333,Z3390⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3924,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z950 u91 91),Z1742,Z2477⟩,⟨⟨(R u1 Z373 1),Z3996,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1176,(R u70 Z1946 70),(R u54 Z2706 54)⟩,⟨⟨Z575,Z4082,Z575,Z575⟩,Z1418,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z761,Z4154,Z761,Z761⟩,Z1562,Z2357,Z3489⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,Z1006,Z1773,(R u57 Z2505 57)⟩,⟨⟨Z437,Z4012,Z437,Z437⟩,(R u57 Z1223 57),(R u71 Z2004 71),(R u54 Z2765 54)⟩,⟨⟨(R u6 Z638 6),(R Z4099 u60 60),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1475 u89 89),Z2257,Z3304⟩,⟨(R u1 Z804 1),Z1623,Z2379,Z3603⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3960,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1063 6),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u27 Z477 27),Z4032,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1295 u58 58) u154 154),Z2060,(R u63 Z2817 63)⟩,⟨⟨(R u70 Z677 70),Z4117,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,Z2280,Z3323⟩,⟨Z866,(R u1 Z1650 1),(R u63 Z2399 63),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3912,(R u65 Z21 65),(R u65 Z21 65)⟩,Z902,Z1718,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z313 71),Z3982,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u6 Z1909 6),(R u116 Z2689 116)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4055,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u27 Z1383 27),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u116 Z2902 116)⟩,⟨⟨(R u71 Z730 71),Z4140,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1535 27),Z2337,Z3418⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3928,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z954,Z1746,Z2483⟩,⟨⟨(R u1 Z383 1),Z4000,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1186,(R u7 Z1965 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z579,Z4086,Z579,Z579⟩,(R Z1422 u91 91),(R (R Z2196 u59 59) u171 171),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z775,(R Z4159 u60 60),Z775,Z775⟩,(R (R Z1586 u91 91) u127 127),Z2361,Z3500⟩⟩,⟨⟨⟨Z187,Z3946,Z187,Z187⟩,(R Z1027 u5 5),Z1786,(R u54 Z2547 54)⟩,⟨⟨Z446,Z4019,Z446,Z446⟩,(R u57 (R u27 Z1231 27) 57),Z2019,(R u54 Z2770 54)⟩,⟨⟨(R u6 Z647 6),Z4104,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1484,Z2261,Z3308⟩,⟨(R Z814 u145 145),Z1631,Z2383,Z3641⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3964,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u54 (R u6 Z1076 6) 54),(R u116 Z1837 116),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u27 Z484 27),Z4037,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2070 57),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z691 7),Z4121,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,(R (R Z2297 u61 61) u173 173),Z3352⟩,⟨Z873,(R Z1661 u161 161),Z2412,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z913 27),Z1724,Z2465⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3988,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u6 Z1920 6),(R u116 Z2693 116)⟩,⟨⟨Z555,Z4059,Z555,Z555⟩,Z1392,Z2161,(R u57 Z2927 57)⟩,⟨⟨Z745,(R Z4144 u60 60),Z745,Z745⟩,(R u27 Z1539 27),Z2342,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3932,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z975 u52 52) u148 148),Z1751,Z2487⟩,⟨⟨(R u65 Z399 65),Z4004,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,(R u7 Z1976 7),(R u54 Z2756 54)⟩,⟨⟨Z599,Z4091,Z599,Z599⟩,Z1434,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z784,(R Z4165 u60 60),Z784,Z784⟩,(R (R Z1611 u64 64) u160 160),Z2368,Z3522⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3952,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1035,Z1798,(R u116 Z2583 116)⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,Z1269,Z2033,Z2806⟩,⟨⟨(R u70 Z661 70),Z4108,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1488,Z2265,(R Z3313 u127 127)⟩,⟨Z845,Z1636,(R u63 Z2388 63),Z3661⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3968,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1847,(R u116 Z2677 116)⟩,⟨⟨Z501,Z4041,Z501,Z501⟩,(R Z1321 u122 122),(R u57 Z2078 57),Z2836⟩,⟨⟨(R u7 Z700 7),Z4126,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1513,(R (R Z2302 u61 61) u173 173),Z3376⟩,⟨Z880,(R (R Z1687 u105 105) u113 113),Z2421,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3920,(R u65 Z33 65),(R u65 Z33 65)⟩,Z937,Z1731,Z2470⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3992,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1168,(R u70 Z1935 70),(R u116 Z2698 116)⟩,⟨⟨Z565,Z4078,Z565,Z565⟩,Z1414,(R (R Z2168 u105 105) u122 122),(R u116 Z3096 116)⟩,⟨⟨Z752,Z4149,Z752,Z752⟩,(R u63 Z1549 63),Z2348,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3936,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u116 Z990 116),Z1760,(R u57 Z2497 57)⟩,⟨⟨Z425,Z4008,Z425,Z425⟩,Z1212,(R u71 Z1993 71),(R u54 Z2760 54)⟩,⟨⟨(R Z627 u69 69),Z4095,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1451 u61 61) u157 157),Z2253,(R (R Z3210 u118 118) u122 122)⟩,⟨(R u1 Z795 1),Z1617,Z2374,Z3548⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3956,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1053 u69 69),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z468,Z4027,Z468,Z468⟩,(R (R Z1291 u58 58) u154 154),Z2049,Z2812⟩,⟨⟨(R u70 Z670 70),Z4113,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,Z2269,Z3318⟩,⟨Z856,Z1640,Z2393,Z3690⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3972,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1105 u118 118),Z1866,(R u116 Z2681 116)⟩,⟨⟨(R Z521 u91 91),(R Z4045 u60 60),(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2117,(R Z2853 u127 127)⟩,⟨⟨(R u71 Z714 71),Z4130,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1520,Z2329,Z3384⟩,⟨Z892,Z1698,(R Z2433 u127 127),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3907,(R u1 Z16 1),(R u1 Z16 1)⟩,Z898,Z1707,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z310 71),Z3979,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1124 7),Z1886,(R u116 Z2686 116)⟩,⟨⟨Z532,Z4052,Z532,Z532⟩,(R u27 Z1378 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2859⟩,⟨⟨(R u71 Z726 71),Z4136,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1531,Z2334,Z3412⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3925,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z951,Z1743,Z2478⟩,⟨⟨(R u1 Z376 1),Z3997,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1178,(R u70 Z1949 70),(R u54 Z2707 54)⟩,⟨⟨Z576,Z4083,Z576,Z576⟩,Z1419,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z763,(R Z4155 u60 60),Z763,Z763⟩,(R (R Z1582 u91 91) u127 127),Z2358,Z3491⟩⟩,⟨⟨⟨Z161,Z3943,Z161,Z161⟩,Z1013,Z1774,(R u57 Z2506 57)⟩,⟨⟨Z440,Z4015,Z440,Z440⟩,(R u57 Z1225 57),Z2011,(R u54 Z2766 54)⟩,⟨⟨(R u6 Z641 6),Z4100,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1481,Z2258,Z3305⟩,⟨(R u1 Z806 1),Z1625,Z2380,Z3613⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3961,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u54 (R u6 Z1067 6) 54),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u116 Z2626 116)⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,Z1307,Z2061,Z2818⟩,⟨⟨(R u70 Z679 70),Z4118,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,Z2283,Z3325⟩,⟨Z868,(R u1 Z1653 1),(R u63 Z2401 63),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z903 27),Z1720,Z2462⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3983,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),(R u6 Z1912 6),(R u116 Z2690 116)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4056,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1386,Z2154,(R u116 Z2904 116)⟩,⟨⟨(R u71 Z732 71),Z4141,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1536,Z2339,Z3422⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3929,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z957,Z1747,Z2484⟩,⟨⟨(R u1 Z385 1),Z4001,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1187,(R u7 Z1967 7),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨Z584,(R Z4087 u60 60),Z584,Z584⟩,(R Z1423 u91 91),(R (R Z2217 u105 105) u123 123),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,Z1587,Z2362,Z3505⟩⟩,⟨⟨⟨Z188,Z3947,Z188,Z188⟩,Z1031,Z1789,(R u54 Z2548 54)⟩,⟨⟨Z450,Z4020,Z450,Z450⟩,(R u57 (R u27 Z1232 27) 57),Z2022,(R u54 Z2771 54)⟩,⟨⟨(R u6 Z648 6),Z4105,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1485,Z2262,Z3309⟩,⟨(R u65 Z824 65),Z1633,Z2384,Z3642⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3965,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u54 (R u6 Z1077 6) 54),(R u116 Z1839 116),(R u116 Z2674 116)⟩,⟨⟨(R u27 Z490 27),Z4038,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2072 57),(R u63 Z2823 63)⟩,⟨⟨(R u7 Z694 7),Z4123,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,(R (R Z2299 u61 61) u173 173),Z3372⟩,⟨Z875,(R u65 Z1670 65),Z2413,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3917,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z916 27),Z1725,Z2466⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3989,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u54 (R u6 Z1921 6) 54),(R u116 Z2694 116)⟩,⟨⟨Z556,(R Z4060 u60 60),Z556,Z556⟩,(R Z1401 u60 60),(R (R Z2164 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z746,Z4145,Z746,Z746⟩,(R u27 Z1540 27),Z2343,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3933 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z976 u52 52) u148 148),Z1752,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z405 65),Z4005,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,(R Z1979 u167 167),(R u54 Z2757 54)⟩,⟨⟨(R Z601 u5 5),Z4092,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1436,Z2250,(R u125 Z3187 125)⟩,⟨Z786,(R (R Z1612 u64 64) u160 160),Z2369,Z3524⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3953,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1037,Z1799,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,Z1272,Z2034,Z2807⟩,⟨⟨(R u70 Z664 70),Z4109,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,Z2266,(R Z3314 u127 127)⟩,⟨Z847,Z1637,Z2389,Z3665⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3969,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1095 70),Z1852,(R u116 Z2678 116)⟩,⟨⟨Z504,Z4042,Z504,Z504⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u57 Z2080 57),Z2839⟩,⟨⟨(R u7 Z701 7),Z4127,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1514,(R u125 Z2305 125),Z3378⟩,⟨Z882,Z1693,(R Z2429 u127 127),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3921,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z945 u91 91),Z1733,Z2471⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3993,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1170,(R u70 Z1938 70),Z2700⟩,⟨⟨Z566,Z4079,Z566,Z566⟩,Z1415,(R Z2169 u122 122),(R u116 Z3098 116)⟩,⟨⟨Z755,(R Z4150 u60 60),Z755,Z755⟩,(R u63 Z1550 63),Z2351,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3939,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u116 Z993 116),Z1763,(R u57 Z2499 57)⟩,⟨⟨Z431,(R Z4009 u60 60),Z431,Z431⟩,Z1213,(R u71 Z1997 71),(R u54 Z2761 54)⟩,⟨⟨(R Z628 u69 69),Z4096,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1452 u61 61) u157 157),Z2254,Z3301⟩,⟨(R u1 Z798 1),Z1618,Z2376,Z3550⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3957,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1056 u69 69),(R (R Z1821 u44 44) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z469,Z4028,Z469,Z469⟩,(R (R Z1292 u58 58) u154 154),Z2051,Z2813⟩,⟨⟨(R u70 Z673 70),Z4114,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1494,Z2271,Z3319⟩,⟨Z858,(R u1 Z1644 1),(R u63 Z2394 63),Z3696⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3973 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1110,Z1869,(R u116 Z2682 116)⟩,⟨⟨(R Z526 u91 91),Z4046,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2122,(R Z2854 u127 127)⟩,⟨⟨(R u71 Z717 71),Z4132,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1522,Z2330,Z3385⟩,⟨Z894,Z1699,(R Z2434 u127 127),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3908,(R u1 Z17 1),(R u1 Z17 1)⟩,Z899,Z1710,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z311 71),Z3980,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),(R Z1900 u69 69),(R u116 Z2687 116)⟩,⟨⟨Z533,Z4053,Z533,Z533⟩,(R u27 Z1380 27),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u54 Z2875 54)⟩,⟨⟨(R u71 Z727 71),(R Z4137 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1532,Z2335,Z3415⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3926,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z952,Z1744,Z2479⟩,⟨⟨(R u1 Z377 1),Z3998,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1181,(R Z1952 u118 118),(R u54 Z2710 54)⟩,⟨⟨Z577,Z4084,Z577,Z577⟩,Z1420,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z771,Z4156,Z771,Z771⟩,(R (R Z1583 u91 91) u127 127),Z2359,Z3495⟩⟩,⟨⟨⟨Z162,Z3944,Z162,Z162⟩,Z1019,Z1775,Z2511⟩,⟨⟨Z442,Z4016,Z442,Z442⟩,(R u57 Z1226 57),Z2016,(R u54 Z2767 54)⟩,⟨⟨(R u6 Z642 6),Z4102,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1482,Z2259,Z3306⟩,⟨(R u1 Z808 1),Z1629,Z2381,Z3632⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3962,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),(R u116 Z1828 116),(R u116 Z2627 116)⟩,⟨⟨(R u27 Z480 27),Z4035,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1309,Z2062,Z2819⟩,⟨⟨Z686,Z4119,Z686,Z686⟩,Z1502,Z2285,Z3327⟩,⟨Z870,(R u1 Z1656 1),Z2409,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,Z905,Z1721,Z2463⟩,⟨⟨Z315,Z3984,Z315,Z315⟩,(R u71 Z1150 71),(R u54 (R u6 Z1915 6) 54),(R u116 Z2691 116)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4057,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1387,Z2156,(R Z2909 u118 118)⟩,⟨⟨Z739,Z4142,Z739,Z739⟩,Z1537,Z2340,Z3424⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3930,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z973 u52 52) u148 148),Z1748,Z2485⟩,⟨⟨(R u1 Z386 1),Z4002,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1191,(R u7 Z1971 7),(R u54 Z2754 54)⟩,⟨⟨Z590,Z4088,Z590,Z590⟩,(R Z1426 u91 91),(R (R Z2219 u105 105) u123 123),Z3158⟩,⟨⟨Z778,(R Z4162 u60 60),Z778,Z778⟩,(R (R Z1609 u64 64) u160 160),Z2366,Z3517⟩⟩,⟨⟨⟨Z189,Z3948,Z189,Z189⟩,Z1032,Z1794,(R u54 Z2560 54)⟩,⟨⟨Z451,Z4021,Z451,Z451⟩,(R u57 Z1234 57),Z2025,(R u54 Z2776 54)⟩,⟨⟨(R u6 Z650 6),Z4106,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1486,Z2263,Z3310⟩,⟨(R u65 Z830 65),Z1634,(R u63 Z2385 63),Z3644⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3966,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1086 70),(R u116 Z1841 116),(R u116 Z2675 116)⟩,⟨⟨(R u27 Z493 27),Z4039,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2074 57),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z695 7),Z4124,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1511,(R (R Z2300 u61 61) u173 173),Z3373⟩,⟨Z876,(R u65 Z1673 65),Z2415,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3918,(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,Z1727,Z2467⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3990,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u54 (R u6 Z1924 6) 54),(R u116 Z2696 116)⟩,⟨⟨Z557,Z4061,Z557,Z557⟩,Z1412,(R (R Z2166 u105 105) u122 122),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z749,Z4147,Z749,Z749⟩,(R u63 (R u27 Z1541 27) 63),Z2345,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3934 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z977 u52 52) u148 148),Z1754,(R u57 Z2493 57)⟩,⟨⟨Z421,Z4006,Z421,Z421⟩,Z1204,(R u71 Z1988 71),(R u54 Z2758 54)⟩,⟨⟨(R Z602 u5 5),Z4093,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1445,Z2251,(R u125 Z3194 125)⟩,⟨Z787,(R (R Z1613 u64 64) u160 160),Z2371,Z3546⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3954,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1043,Z1800,Z2594⟩,⟨⟨Z463,Z4025,Z463,Z463⟩,Z1275,Z2045,(R u63 Z2808 63)⟩,⟨⟨(R u70 Z667 70),(R Z4110 u60 60),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1491,Z2267,(R Z3315 u127 127)⟩,⟨Z849,Z1638,(R u63 Z2390 63),Z3670⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3970,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1097 70),Z1854,(R u116 Z2679 116)⟩,⟨⟨Z507,Z4043,Z507,Z507⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u57 Z2081 57),Z2844⟩,⟨⟨(R u7 Z704 7),Z4128,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1518,(R u125 Z2316 125),Z3380⟩,⟨Z886,Z1695,(R Z2431 u127 127),Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3922,Z35,Z35⟩,Z947,Z1736,Z2473⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3994,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1172,(R u70 Z1940 70),(R u54 Z2703 54)⟩,⟨⟨Z569,Z4080,Z569,Z569⟩,Z1416,Z2170,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z758,Z4151,Z758,Z758⟩,(R u63 (R u27 Z1552 27) 63),Z2354,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3940,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z998,Z1768,(R u57 Z2502 57)⟩,⟨⟨Z433,(R Z4010 u60 60),Z433,Z433⟩,Z1215,(R u71 Z1999 71),(R u54 Z2762 54)⟩,⟨⟨Z633,Z4097,Z633,Z633⟩,(R (R Z1453 u61 61) u157 157),Z2255,Z3302⟩,⟨(R u1 Z800 1),Z1619,Z2377,Z3582⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3958,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1057,(R (R Z1822 u52 52) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z472,(R Z4029 u60 60),Z472,Z472⟩,(R (R Z1293 u58 58) u154 154),Z2054,(R u63 Z2814 63)⟩,⟨⟨(R u70 Z674 70),Z4115,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1496,Z2274,Z3320⟩,⟨Z860,(R u1 Z1647 1),(R u63 Z2396 63),Z3746⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3974 u60 60),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1113 7),(R Z1875 u5 5),(R u116 Z2683 116)⟩,⟨⟨Z527,Z4049,Z527,Z527⟩,Z1375,Z2124,(R Z2856 u127 127)⟩,⟨⟨(R u71 Z720 71),Z4133,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1523,Z2331,Z3386⟩,⟨Z895,Z1701,Z2435,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z900 27),Z1716,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z312 71),Z3981,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1139 71),(R Z1901 u69 69),(R u116 Z2688 116)⟩,⟨⟨Z538,Z4054,Z538,Z538⟩,(R u27 Z1381 27),(R (R Z2142 u58 58) u170 170),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z729 71),Z4138,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2336,Z3417⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3927,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z953,Z1745,Z2482⟩,⟨⟨(R u1 Z379 1),Z3999,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1184,(R u7 Z1962 7),Z2719⟩,⟨⟨Z578,Z4085,Z578,Z578⟩,Z1421,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z772,Z4158,Z772,Z772⟩,(R (R Z1585 u91 91) u127 127),Z2360,Z3498⟩⟩,⟨⟨⟨Z163,Z3945,Z163,Z163⟩,Z1022,Z1780,Z2541⟩,⟨⟨Z443,Z4018,Z443,Z443⟩,(R u57 (R u27 Z1229 27) 57),Z2017,(R u54 Z2768 54)⟩,⟨⟨(R u6 Z644 6),Z4103,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1483,Z2260,Z3307⟩,⟨(R u1 Z811 1),Z1630,Z2382,Z3635⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3963,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u54 (R u6 Z1073 6) 54),(R u116 Z1831 116),(R u116 Z2630 116)⟩,⟨⟨Z481,Z4036,Z481,Z481⟩,Z1312,(R u57 Z2067 57),(R u63 Z2820 63)⟩,⟨⟨(R u7 Z688 7),(R Z4120 u60 60),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1508,Z2294,Z3328⟩,⟨Z872,(R u1 Z1659 1),Z2410,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z907 27),Z1722,Z2464⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3987,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u6 Z1918 6),(R u116 Z2692 116)⟩,⟨⟨Z554,Z4058,Z554,Z554⟩,Z1389,Z2158,(R u57 Z2926 57)⟩,⟨⟨Z742,Z4143,Z742,Z742⟩,(R u63 Z1538 63),Z2341,Z3427⟩⟩,⟨⟨⟨Z88,Z3931,Z88,Z88⟩,(R (R Z974 u52 52) u148 148),Z1749,Z2486⟩,⟨⟨(R u65 Z396 65),Z4003,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1194,(R u7 Z1973 7),(R u54 Z2755 54)⟩,⟨⟨Z596,Z4090,Z596,Z596⟩,Z1428,(R (R Z2220 u105 105) u123 123),(R u54 Z3178 54)⟩,⟨⟨Z781,Z4163,Z781,Z781⟩,(R (R Z1610 u64 64) u160 160),Z2367,Z3521⟩⟩,⟨⟨⟨Z190,Z3951,Z190,Z190⟩,Z1034,Z1795,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z457,Z4022,Z457,Z457⟩,(R u57 Z1235 57),Z2028,(R u54 Z2779 54)⟩,⟨⟨(R u6 Z651 6),Z4107,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1487,Z2264,(R Z3312 u127 127)⟩,⟨(R (R Z840 u89 89) u113 113),Z1635,Z2387,Z3651⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3967,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1089 70),(R u116 Z1844 116),(R u116 Z2676 116)⟩,⟨⟨Z496,Z4040,Z496,Z496⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2076 57),Z2833⟩,⟨⟨(R u7 Z697 7),Z4125,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1512,(R (R Z2301 u61 61) u173 173),Z3375⟩,⟨Z878,(R u65 Z1679 65),Z2419,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3919,(R u65 Z32 65),(R u65 Z32 65)⟩,Z925,Z1730,Z2468⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3991,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R u54 (R u6 Z1925 6) 54),(R u116 Z2697 116)⟩,⟨⟨Z562,Z4077,Z562,Z562⟩,Z1413,(R (R Z2167 u105 105) u122 122),(R u116 Z3095 116)⟩,⟨⟨Z751,Z4148,Z751,Z751⟩,(R u63 (R u27 Z1547 27) 63),Z2346,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u116 Z986 116),Z1757,(R u57 Z2496 57)⟩,⟨⟨Z424,Z4007,Z424,Z424⟩,Z1207,(R u71 Z1991 71),(R u54 Z2759 54)⟩,⟨⟨Z610,Z4094,Z610,Z610⟩,(R (R Z1450 u61 61) u157 157),Z2252,Z3200⟩,⟨Z789,Z1614,Z2372,Z3547⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3955,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1051 u69 69),Z1803,Z2610⟩,⟨⟨Z466,Z4026,Z466,Z466⟩,Z1277,Z2048,(R u63 Z2811 63)⟩,⟨⟨(R u70 Z668 70),Z4111,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1492,Z2268,Z3317⟩,⟨Z854,Z1639,(R u63 Z2392 63),Z3689⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3971,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1100 70),Z1860,(R u116 Z2680 116)⟩,⟨⟨Z513,Z4044,Z513,Z513⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u57 Z2083 57),Z2845⟩,⟨⟨(R u7 Z706 7),(R Z4129 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1519,(R Z2324 u105 105),Z3382⟩,⟨Z889,Z1696,(R Z2432 u127 127),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3923,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z949 u91 91),Z1741,Z2474⟩,⟨⟨(R u1 Z370 1),Z3995,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1174,(R u70 Z1944 70),(R u54 Z2704 54)⟩,⟨⟨Z574,Z4081,Z574,Z574⟩,Z1417,Z2183,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z760,Z4153,Z760,Z760⟩,(R u63 (R u27 Z1553 27) 63),Z2356,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3941,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1004,Z1769,(R u57 Z2503 57)⟩,⟨⟨Z434,Z4011,Z434,Z434⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2002 71),(R u54 Z2764 54)⟩,⟨⟨(R u6 Z635 6),Z4098,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1454 u61 61) u157 157),Z2256,Z3303⟩,⟨(R u1 Z802 1),Z1620,Z2378,Z3602⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3959,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1060 6),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z474,Z4030,Z474,Z474⟩,(R (R Z1294 u58 58) u154 154),Z2059,(R u63 Z2815 63)⟩,⟨⟨(R u70 Z676 70),Z4116,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1497,Z2276,Z3321⟩,⟨Z863,(R u1 Z1649 1),(R u63 Z2398 63),Z3749⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3975,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1116 7),Z1883,(R u116 Z2684 116)⟩,⟨⟨Z528,Z4050,Z528,Z528⟩,(R u27 Z1376 27),Z2126,(R Z2857 u127 127)⟩,⟨⟨(R u71 Z721 71),Z4134,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,Z2332,Z3388⟩,⟨Z896,Z1704,Z2444,Z3905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
