import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195163) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 126454038577176) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 1135028616360984732)) (node (node (lf 1695919) (lf 3260743) (lf 1695919) (lf 1695919)) (lf 58827831877675) (lf 46734412128323) (lf 1062975421309026468)) (node (node (lf 84023517546408279781031942) (lf 3506539) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1450033) (lf 8707854109071898132676) (lf 7315693645)) (node (node (lf 1946378261) (lf 15704563818) (lf 1946378261) (lf 1946378261)) (lf 105015642841255) (lf 122060287959190) (lf 1711436585126035516))) (node (node (node (lf 565253) (lf 3227943) (lf 565253) (lf 565253)) (node (lf 10773348923200854310916) (lf 117659958689846) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 139100905971885) (lf 1004422578034032798)) (node (node (lf 3422740499) (lf 3539279) (lf 3422740499) (lf 3422740499)) (lf 837765199746654370) (lf 6912794691) (lf 131407277777063)) (node (node (lf 18143619768341) (lf 3473779) (lf 18143619768341) (lf 18143619768341)) (lf 12550840499) (lf 16040845519) (lf 1067481769849749676)) (node (node (lf 14832378013) (lf 12483354682) (lf 14832378013) (lf 14832378013)) (lf 3825639449) (lf 51133398278219) (lf 3219847))) (node (node (node (lf 684626317392527492) (lf 3506485) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144907794593103878) (lf 119860995244116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 105015911309487) (lf 7181459491)) (node (node (lf 46731190509587) (lf 3391835) (lf 46731190509587) (lf 46731190509587)) (lf 12684992683) (lf 180324605132808) (lf 1925227)) (node (node (lf 119309428007061) (lf 3441021) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608782372) (lf 51132995625029) (lf 16040943791)) (node (node (lf 86441664369572614550798358) (lf 16912539772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1531963) (lf 999920078253801626) (lf 3260681))) (node (node (node (lf 918828892453732484) (lf 3277117) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15637880999) (lf 138553095848026) (lf 15637880999) (lf 15637880999)) (lf 1441185969645944864) (lf 1603336999258325028)) (node (node (lf 117110136348821) (lf 3375461) (lf 117110136348821) (lf 117110136348821)) (lf 7449468971) (lf 128657491869899) (lf 129207851638955)) (node (node (lf 10404224882845128286226) (lf 12080685108) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 990910679573102740) (lf 2039929)) (node (node (lf 2214830105) (lf 15302008932) (lf 2214830105) (lf 2214830105)) (lf 103916399583387) (lf 8389369933) (lf 3178773)))) (node (node (node (node (lf 548899) (lf 3440925) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 100067638165556) (lf 11476983971) (lf 11476983971)) (lf 4094074909) (lf 6376087583)) (node (node (lf 270353) (lf 3457353) (lf 270353) (lf 270353)) (lf 10994520702001000833058) (lf 6778626117) (lf 61029808365607)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (lf 97318457409680) (lf 7449731147) (lf 68726792429645)) (node (node (lf 4093911069) (lf 16912523388) (lf 4093911069) (lf 4093911069)) (lf 855785096552530086) (lf 119311441764505) (lf 16980353213))) (node (node (node (lf 1613957) (lf 3195179) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 128655075131446) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429913244) (lf 193520355475488)) (node (node (lf 82814444134824463330082835) (lf 3391829) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 47834057990211) (lf 127008828350631)) (node (node (lf 18143619751945) (lf 3375481) (lf 18143619751945) (lf 18143619751945)) (lf 12282388643) (lf 14027423888) (lf 7449960551)) (node (node (lf 8117414157133615939732) (lf 14362402902) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11511308765289750364184) (lf 52232909840411) (lf 3293443))) (node (node (node (lf 237573) (lf 3424567) (lf 237573) (lf 237573)) (node (lf 12282355879) (lf 136353669906516) (lf 12282355879) (lf 12282355879)) (lf 12819292335) (lf 15369789603)) (node (node (lf 46732801155093) (lf 3277149) (lf 46732801155093) (lf 46732801155093)) (lf 15906250925) (lf 58829979623499) (lf 58830516477995)) (node (node (lf 7969714099905612644488) (lf 3383707) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608667668) (lf 1531274456545771588) (lf 7449976881)) (node (node (lf 14966595743) (lf 12080783412) (lf 14966595743) (lf 14966595743)) (lf 32439015923739) (lf 6241869909) (lf 3244301))) (node (node (node (lf 385055) (lf 3375425) (lf 385055) (lf 385055)) (node (lf 15637717129) (lf 138553766936676) (lf 15637717129) (lf 15637717129)) (lf 5033730115) (lf 128108474425541)) (node (node (lf 7822230220957683957892) (lf 3506533) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91277957943850287122169894) (lf 6241755205) (lf 1062978719843958954)) (node (node (lf 102814874558611) (lf 12483338298) (lf 102814874558611) (lf 102814874558611)) (lf 31339772698647) (lf 52232641372183) (lf 25233924152)) (node (node (lf 88521290481808) (lf 15704662122) (lf 88521290481808) (lf 88521290481808)) (lf 102816351084699) (lf 105181121517887267174711324) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3391779) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 119858847760436) (lf 15235113123) (lf 15235113123)) (lf 68723570810925) (lf 12913148743045081579550)) (node (node (lf 1450129) (lf 3195211) (lf 1450129) (lf 1450129)) (lf 129204361732267) (lf 125908377247941) (lf 1612349146651181094)) (node (node (lf 118209782145171) (lf 3441009) (lf 118209782145171) (lf 118209782145171)) (lf 3557187619) (lf 12322920488879339946054) (lf 130307900350669)) (node (node (lf 6241624093) (lf 1187975) (lf 6241624093) (lf 6241624093)) (lf 855784546461073558) (lf 119311374647448) (lf 1827007))) (node (node (node (lf 319495) (lf 3391789) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 117660227125306) (lf 125906229502117) (lf 125906229502117)) (lf 4228341815) (lf 6913040483)) (node (node (lf 10403111059) (lf 3539285) (lf 10403111059) (lf 10403111059)) (lf 4094042157) (lf 98531217821735768159698950) (lf 1044962122311188646)) (node (node (lf 10330428900450345582600) (lf 3473785) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 6863008549520194945170) (lf 5704933395) (lf 7449927727)) (node (node (lf 4228128799) (lf 15301927012) (lf 4228128799) (lf 4228128799)) (lf 12416639129) (lf 12765561280206010400794) (lf 3449251))) (node (node (node (lf 1417361) (lf 3178809) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 126458199326806) (lf 127005338427555) (lf 127005338427555)) (lf 4228358177) (lf 1053968771944571042)) (node (node (lf 99516071190675) (lf 3375457) (lf 99516071190675) (lf 99516071190675)) (lf 8707709976289488486564) (lf 12175328513094859710530) (lf 13355929156955920744490)) (node (node (lf 7969822190145161560200) (lf 1106053) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996995733) (lf 121510599237829) (lf 24696963120)) (node (node (lf 12819095703) (lf 12483436602) (lf 12819095703) (lf 12819095703)) (lf 11584834534455803985946) (lf 51133398294605) (lf 3162383))) (node (node (node (lf 1302673) (lf 3506497) (lf 1302673) (lf 1302673)) (node (lf 1044936280432230564) (lf 136355146301546) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 5570617411) (lf 125909316706469)) (node (node (lf 30238650343447) (lf 3424615) (lf 30238650343447) (lf 30238650343447)) (lf 16040468655) (lf 14027432139) (lf 8389501035)) (node (node (lf 120407194820755) (lf 14362386518) (lf 120407194820755) (lf 120407194820755)) (lf 34638307581975) (lf 1540278906820018198) (lf 16711884985)) (node (node (lf 2885984291) (lf 16912621692) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 139103053766861) (lf 3277079)))) (node (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 136351522422836) (lf 55528357404707) (lf 55528357404707)) (lf 103916399665309) (lf 14967070927)) (node (node (lf 1812111379) (lf 3391821) (lf 1812111379) (lf 1812111379)) (lf 102816082649251) (lf 1026937276964839556) (lf 131407277777123)) (node (node (lf 7896026202252887867526) (lf 3539313) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405331) (lf 14966972619) (lf 139104127590605)) (node (node (lf 12684861595) (lf 12080701492) (lf 12684861595) (lf 12684861595)) (lf 66524279136309) (lf 1794139) (lf 2064632))) (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 128655343566906) (lf 56628003266595) (lf 56628003266595)) (lf 4228309023) (lf 7181492323)) (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (lf 7315365933) (lf 126458200121478) (lf 15638257893)) (node (node (lf 119307817394327) (lf 3219847) (lf 119307817394327) (lf 119307817394327)) (lf 33538661834789) (lf 6107586627) (lf 16040943847)) (node (node (lf 6375596059) (lf 15704580202) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 121510733373595) (lf 3383707))) (node (node (node (lf 1679493) (lf 3440955) (lf 1679493) (lf 1679493)) (node (lf 12416508069) (lf 125358956118106) (lf 12416508069) (lf 12416508069)) (lf 4094042145) (lf 55531981545509)) (node (node (lf 117110136283283) (lf 3490145) (lf 117110136283283) (lf 117110136283283)) (lf 4228259887) (lf 129207314784459) (lf 130307900334251)) (node (node (lf 32437539397651) (lf 1187973) (lf 32437539397651) (lf 32437539397651)) (lf 103915996881045) (lf 120960776315076) (lf 679987)) (node (node (lf 1318945) (lf 14362484822) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 68725718605853) (lf 3293455))) (node (node (node (lf 1433735) (lf 3424579) (lf 1433735) (lf 1433735)) (lf 1044936280432214152) (lf 1613893) (lf 130307497435301)) (node (node (lf 47832446984211) (lf 3359083) (lf 47832446984211) (lf 47832446984211)) (lf 12819226791) (lf 14832771277) (lf 59930565189709)) (node (node (lf 981871590655615122) (lf 15301910628) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437233557518980268054) (lf 122610110881943) (lf 208915598770268)) (node (node (lf 3422871587) (lf 116558433779736) (lf 3422871587) (lf 3422871587)) (lf 4094124077) (lf 1135028616763703500) (lf 3473689))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 128653061865496) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3375433) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827026554915) (lf 55530505150531) (lf 1062977070777794724)) (node (node (lf 100615582834835) (lf 3539307) (lf 100615582834835) (lf 100615582834835)) (lf 401455) (lf 1695823) (lf 7315693613)) (node (node (lf 4093878299) (lf 16643981317) (lf 4093878299) (lf 4093878299)) (lf 105015642841239) (lf 118761685827734) (lf 1711436585126035516))) (node (node (node (lf 1122437) (lf 3260711) (lf 1122437) (lf 1122437)) (node (lf 12148056227) (lf 119858981978166) (lf 12148056227) (lf 12148056227)) (lf 139100905971869) (lf 6376103969)) (node (node (lf 5570224147) (lf 3195219) (lf 5570224147) (lf 5570224147)) (lf 1053937981860438178) (lf 5839118407) (lf 128108608413863)) (node (node (lf 13745439023113) (lf 3506547) (lf 13745439023113) (lf 13745439023113)) (lf 12148170915) (lf 8781650092566125297862) (lf 1135037413930401964)) (node (node (lf 12684861589) (lf 14227767303) (lf 12684861589) (lf 12684861589)) (lf 8120639541) (lf 51133398278171) (lf 3227907))) (node (node (node (lf 237585) (lf 3522869) (lf 237585) (lf 237585)) (node (lf 10847144912193109417990) (lf 125358553464916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12819325111) (lf 106993846205060452603936802)) (node (node (lf 46732801122323) (lf 3440987) (lf 46732801122323) (lf 46732801122323)) (lf 15906218155) (lf 22012280840) (lf 61030211084387)) (node (node (lf 119307817394313) (lf 3473789) (lf 119307817394313) (lf 119307817394313)) (lf 11363464596172608782356) (lf 51132995624981) (lf 16040911055)) (node (node (lf 10805829787) (lf 10200743953) (lf 10805829787) (lf 10805829787)) (lf 34638710399003) (lf 120960977551514) (lf 3326217))) (node (node (node (lf 253969) (lf 3244351) (lf 253969) (lf 253969)) (node (lf 15637733513) (lf 126459138850916) (lf 15637733513) (lf 15637733513)) (lf 1441185969377509408) (lf 13134568224772871192612)) (node (node (lf 6641530511650192507012) (lf 3391845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243495) (lf 1679437) (lf 1071986469458690250)) (node (node (lf 10404368998033204142098) (lf 12214255621) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 1761367) (lf 3080313)) (node (node (lf 270365) (lf 15435874321) (lf 270365) (lf 270365)) (lf 105015911276715) (lf 8389369885) (lf 3195157)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 102266661453876) (lf 12013854883) (lf 12013854883)) (lf 8389107765) (lf 6376054863)) (node (node (lf 401425) (lf 3490121) (lf 401425) (lf 401425)) (lf 10994736874783114616866) (lf 6778691653) (lf 56631493189671)) (node (node (lf 118209782161559) (lf 3342703) (lf 118209782161559) (lf 118209782161559)) (lf 1466419) (lf 6375989319) (lf 68726792429613)) (node (node (lf 6241394717) (lf 139271) (lf 6241394717) (lf 6241394717)) (lf 855785096552530070) (lf 136903762043033) (lf 139104060407996))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 136351656640566) (lf 12148121765) (lf 12148121765)) (lf 1135011022429847708) (lf 23623090208)) (node (node (lf 10134659219) (lf 3424597) (lf 10134659219) (lf 10134659219)) (lf 3288703019) (lf 56630151012419) (lf 131407143297191)) (node (node (lf 10330428900450345598996) (lf 3408249) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12282388627) (lf 5839167571) (lf 7449960527)) (node (node (lf 1302559) (lf 14630469639) (lf 1302559) (lf 1302559)) (lf 12416639157) (lf 12765570287955625001034) (lf 3326211))) (node (node (node (lf 630829) (lf 3473719) (lf 630829) (lf 630829)) (node (lf 15503581351) (lf 138552693194836) (lf 15503581351) (lf 15503581351)) (lf 12819292319) (lf 15772475619)) (node (node (lf 46732801187861) (lf 3342685) (lf 46732801187861) (lf 46732801187861)) (lf 12684992677) (lf 58829979639883) (lf 13355938164705535475786)) (node (node (lf 7969822190145161576596) (lf 57349) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447603) (lf 1531274456545771540) (lf 24696963180)) (node (node (lf 10671579287) (lf 12214255633) (lf 10671579287) (lf 10671579287)) (lf 94902964506261946789871642) (lf 6241869901) (lf 3260685))) (node (node (node (lf 647199) (lf 3408193) (lf 647199) (lf 647199)) (node (lf 15637881009) (lf 128658296356966) (lf 15637881009) (lf 15637881009)) (lf 5570601027) (lf 128108474425509)) (node (node (lf 7822230220957885309060) (lf 3539301) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879702699) (lf 7315497029) (lf 1071985919098699946)) (node (node (lf 120407060603027) (lf 14227767301) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680295) (lf 1540282755446358086) (lf 25233924152)) (node (node (lf 88521156264080) (lf 16643981329) (lf 88521156264080) (lf 88521156264080)) (lf 855787295844221098) (lf 121510733455565) (lf 3162391)))) (node (node (node (node (lf 1335431) (lf 3522851) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 125356405981236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810909) (lf 122610245099727)) (node (node (lf 1712273) (lf 3244363) (lf 1712273) (lf 1712273)) (lf 102815948431523) (lf 116561924366468) (lf 1612345298024710182)) (node (node (lf 118209782210711) (lf 3457393) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 14027448523) (lf 130307900350637)) (node (node (lf 85837127663781805736280084) (lf 10200743943) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1515577) (lf 1117012018962530456) (lf 16040845503))) (node (node (node (lf 581639) (lf 3440941) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 119859250413626) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341807) (lf 7181475939)) (node (node (lf 12013723795) (lf 3359063) (lf 12013723795) (lf 12013723795)) (lf 7315267629) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 84122774184073) (lf 3506553) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 6107619411) (lf 61030076833871)) (node (node (lf 6375612447) (lf 15435874311) (lf 6375612447) (lf 6375612447)) (lf 16711622839) (lf 12765570287405265141786) (lf 3482023))) (node (node (node (lf 1679505) (lf 3211577) (lf 1679505) (lf 1679505)) (node (lf 127005875298467) (lf 128657222615126) (lf 127005875298467) (lf 127005875298467)) (lf 4228325409) (lf 1876069)) (node (node (lf 117108257235091) (lf 3408225) (lf 117108257235091) (lf 117108257235091)) (lf 1433647) (lf 12175328519692063703115) (lf 13355938164155175485482)) (node (node (lf 1269787) (lf 139269) (lf 1269787) (lf 1269787)) (lf 99517816152213) (lf 121510599237781) (lf 24696946736)) (node (node (lf 14966579351) (lf 14227767313) (lf 14966579351) (lf 14966579351)) (lf 11584825526706189451290) (lf 68725718605909) (lf 3211535))) (node (node (node (lf 1433745) (lf 3522881) (lf 1433745) (lf 1433745)) (node (lf 1044931881714614408) (lf 138554169589866) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 6644359235) (lf 130307766132933)) (node (node (lf 47830836387863) (lf 3457383) (lf 47830836387863) (lf 47830836387863)) (lf 11745452199) (lf 13758980293) (lf 7315742797)) (node (node (lf 120409073901723) (lf 14630469637) (lf 120409073901723) (lf 120409073901723)) (lf 93694038668630720082395158) (lf 1540282755446259734) (lf 136904835801273)) (node (node (lf 3422855203) (lf 98966247473176) (lf 3422855203) (lf 3422855203)) (lf 855786745484361882) (lf 139103053766813) (lf 3375385)))) (node (node (node (node (lf 73733) (lf 3309861) (lf 73733) (lf 73733)) (node (lf 55528894275619) (lf 138550545711156) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 14967070879)) (node (node (lf 3422724115) (lf 3440973) (lf 3422724115) (lf 3422724115)) (lf 129204361715875) (lf 1026937276964839556) (lf 128108608643271)) (node (node (lf 7896026205551489900678) (lf 3359091) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959840803) (lf 16040714443) (lf 139104127590573)) (node (node (lf 14832345243) (lf 12214255623) (lf 14832345243) (lf 14832345243)) (lf 3825655833) (lf 52233044189267) (lf 3162371))) (node (node (node (lf 1630343) (lf 3391797) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 136351925076026) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148527) (lf 6913024067)) (node (node (lf 29138736029715) (lf 3490135) (lf 29138736029715) (lf 29138736029715)) (lf 90673421238059478307651620) (lf 4765294601) (lf 16712016103)) (node (node (lf 119307280507017) (lf 3375485) (lf 119307280507017) (lf 119307280507017)) (lf 33538661834773) (lf 6107586579) (lf 131407411994831)) (node (node (lf 4228112407) (lf 16643981319) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 122610245001371) (lf 3178761))) (node (node (node (lf 1417373) (lf 3506491) (lf 1417373) (lf 1417373)) (node (lf 11208532105) (lf 126458467762266) (lf 11208532105) (lf 11208532105)) (lf 3825606689) (lf 59930162274341)) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (lf 7449485359) (lf 129207314800843) (lf 131407411962059)) (node (node (lf 50031738724379) (lf 10200743941) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 120960776315028) (lf 203416228479026)) (node (node (lf 2214846493) (lf 14630469649) (lf 2214846493) (lf 2214846493)) (lf 105016045559963) (lf 6241820749) (lf 3326223))) (node (node (node (lf 1695879) (lf 3490115) (lf 1695879) (lf 1695879)) (lf 1400875) (lf 5167947843) (lf 1062977070778040516)) (node (node (lf 47832447049751) (lf 3391851) (lf 47832447049751) (lf 47832447049751)) (lf 16040452263) (lf 14832738501) (lf 59930565189677)) (node (node (lf 981886983952629915) (lf 15435874309) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437260579666835849238) (lf 119311441649815) (lf 208915598770236)) (node (node (lf 6644097059) (lf 117657945423896) (lf 6644097059) (lf 6644097059)) (lf 4094124061) (lf 995415378645057692) (lf 3490073))))) (node (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 136349643374616) (lf 12013838499) (lf 12013838499)) (lf 68723570860061) (lf 6376087639)) (node (node (lf 1187857) (lf 3408201) (lf 1187857) (lf 1187857)) (lf 58827831894059) (lf 55531042021443) (lf 1892455)) (node (node (lf 118207768879251) (lf 3309933) (lf 118207768879251) (lf 118207768879251)) (lf 401453) (lf 5302214727) (lf 8389501005)) (node (node (lf 6241361947) (lf 16644087928) (lf 6241361947) (lf 6241361947)) (lf 100617327796375) (lf 122060220711062) (lf 16980484317))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 15369281699) (lf 125356540198966) (lf 15369281699) (lf 15369281699)) (lf 851282596235411612) (lf 23623090268)) (node (node (lf 3422773267) (lf 3342675) (lf 3422773267) (lf 3422773267)) (lf 1053944578930204834) (lf 6912860231) (lf 131407143526599)) (node (node (lf 18143619768329) (lf 3539315) (lf 18143619768329) (lf 18143619768329)) (lf 12148170899) (lf 114912791199888) (lf 1135037413527748780)) (node (node (lf 14832345237) (lf 14228185172) (lf 14832345237) (lf 14832345237)) (lf 66524279119897) (lf 52232909905995) (lf 3252619))) (node (node (node (lf 368657) (lf 3359031) (lf 368657) (lf 368657)) (node (lf 12282290339) (lf 126458065109076) (lf 12282290339) (lf 12282290339)) (lf 12819325103) (lf 15504023779)) (node (node (lf 29139004497941) (lf 3490139) (lf 29139004497941) (lf 29139004497941)) (lf 11879686309) (lf 22012264456) (lf 59930565173323)) (node (node (lf 119309428007049) (lf 3506557) (lf 119309428007049) (lf 119309428007049)) (lf 11363446580124630417428) (lf 46734814781461) (lf 16040911023)) (node (node (lf 10805829783) (lf 10201735192) (lf 10805829783) (lf 10805829783)) (lf 33539064422427) (lf 122060489179290) (lf 3178765))) (node (node (node (lf 385041) (lf 3309887) (lf 385041) (lf 385041)) (node (lf 15637815461) (lf 128658162139236) (lf 15637815461) (lf 15637815461)) (lf 1441184869865881632) (lf 1603340847750348836)) (node (node (lf 7822122132367603810436) (lf 3424613) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449468967) (lf 5167996997) (lf 1071986469458690218)) (node (node (lf 10404369013426501156891) (lf 12214902838) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1499191) (lf 52232641470487) (lf 25233924152)) (node (node (lf 270361) (lf 15436226662) (lf 270361) (lf 270361)) (lf 105015911276699) (lf 68725718556749) (lf 3227925)))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 116560312827956) (lf 15235080355) (lf 15235080355)) (lf 8389107757) (lf 6376054815)) (node (node (lf 1187977) (lf 3539273) (lf 1187977) (lf 1187977)) (lf 10994736881380318609451) (lf 55531042086981) (lf 61029808136231)) (node (node (lf 100615985488019) (lf 3375473) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 7449731143) (lf 110016824868412175078228012)) (node (node (lf 4093878293) (lf 1187847) (lf 4093878293) (lf 4093878293)) (lf 828762948696850582) (lf 136903762026649) (lf 1958111))) (node (node (node (lf 73735) (lf 3260715) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 138550679928886) (lf 15369347237) (lf 15369347237)) (lf 1135011022027194524) (lf 23623073824)) (node (node (lf 10403094675) (lf 3473749) (lf 10403094675) (lf 10403094675)) (lf 3020251173) (lf 56630687883331) (lf 1071984270166999238)) (node (node (lf 10330428896601853558792) (lf 3424633) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550824099) (lf 6107603027) (lf 7449960495)) (node (node (lf 2214846491) (lf 14630838362) (lf 2214846491) (lf 2214846491)) (lf 101717107974297) (lf 12765570287955625000986) (lf 3350935))) (node (node (node (lf 9887797121271134814212) (lf 3506487) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15503646887) (lf 119861129461846) (lf 15503646887) (lf 15503646887)) (lf 860289795624386718) (lf 15504007331)) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15906218149) (lf 58829979607107) (lf 13355938164705535475754)) (node (node (lf 7969822186296669536392) (lf 1105925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973740181) (lf 1531270608053633044) (lf 202317522370608)) (node (node (lf 12819095707) (lf 12215001142) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051498) (lf 8389369947) (lf 3293453))) (node (node (node (lf 647215) (lf 3440961) (lf 647215) (lf 647215)) (node (lf 15637815433) (lf 136354877866086) (lf 15637815433) (lf 15637815433)) (lf 6644342851) (lf 130307497681093)) (node (node (lf 1237015) (lf 3359079) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 7315628109) (lf 1941613)) (node (node (lf 120409073885339) (lf 14228168788) (lf 120409073885339) (lf 120409073885339)) (lf 34638307680279) (lf 12617996332616565440534) (lf 16712016089)) (node (node (lf 1335331) (lf 16644186232) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 139103053766869) (lf 3211543)))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (lf 95509714816837451367415836) (lf 14967070935)) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (lf 129204227498147) (lf 125358017388676) (lf 1612349146650951718)) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 14966989007) (lf 139104127639757)) (node (node (lf 10805813403) (lf 10201653272) (lf 10805813403) (lf 10805813403)) (lf 3825655861) (lf 136354006220952) (lf 15973728446))) (node (node (node (lf 1122439) (lf 3522861) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (lf 4228341791) (lf 6778806339)) (node (node (lf 12013756563) (lf 3408215) (lf 12013756563) (lf 12013756563)) (lf 4094009381) (lf 117661570228358) (lf 1071983720075411622)) (node (node (lf 101715094462613) (lf 3539321) (lf 101715094462613) (lf 101715094462613)) (lf 33538930286643) (lf 5839151171) (lf 61030076833839)) (node (node (lf 2080595991) (lf 15436144742) (lf 2080595991) (lf 2080595991)) (lf 136901614297241) (lf 122610379350219) (lf 3514795))) (node (node (node (lf 1286277) (lf 3359035) (lf 1286277) (lf 1286277)) (node (lf 127005875364007) (lf 136353804124246) (lf 127005875364007) (lf 127005875364007)) (lf 4228259873) (lf 59930162520133)) (node (node (lf 99516339626131) (lf 3440993) (lf 99516339626131) (lf 99516339626131)) (lf 3288719403) (lf 120410416455883) (lf 131407546245323)) (node (node (lf 17044376608787) (lf 1187845) (lf 17044376608787) (lf 17044376608787)) (lf 103916265447573) (lf 119311307415701) (lf 811091)) (node (node (lf 14966841503) (lf 14228267092) (lf 14966841503) (lf 14966841503)) (lf 11584834533905444192282) (lf 51133398294557) (lf 3244303))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 1044936279761125512) (lf 138555109113976) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 6644392003) (lf 130307766132901)) (node (node (lf 47832447000599) (lf 3506535) (lf 47832447000599) (lf 47832447000599)) (lf 12819226795) (lf 14832738507) (lf 7315742765)) (node (node (lf 120409073868947) (lf 14630821978) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835947558) (lf 12617996332616565440534) (lf 136904768684216)) (node (node (lf 6644080675) (lf 100065759117336) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 139103053717709) (lf 3408153)))) (node (node (node (node (lf 172037) (lf 3162407) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 14967038159)) (node (node (lf 5570207763) (lf 3457357) (lf 5570207763) (lf 5570207763)) (lf 129205167055019) (lf 1630279) (lf 128108608643239)) (node (node (lf 7896026205551422750854) (lf 3391859) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840787) (lf 14966972615) (lf 1135037413930598604)) (node (node (lf 10805813397) (lf 12214919222) (lf 10805813397) (lf 10805813397)) (lf 8120639543) (lf 52233044189259) (lf 3187075))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 138550948364346) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148511) (lf 6913024035)) (node (node (lf 46730922074131) (lf 3539287) (lf 46730922074131) (lf 46730922074131)) (lf 11879686315) (lf 22012280900) (lf 16712016101)) (node (node (lf 119309428007063) (lf 3391869) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 102157552558725185994768402) (lf 131407411994799)) (node (node (lf 6375596055) (lf 16644104312) (lf 6375596055) (lf 6375596055)) (lf 16711622809) (lf 122060556427466) (lf 3211529))) (node (node (node (lf 1679517) (lf 3522875) (lf 1679517) (lf 1679517)) (node (lf 15637733541) (lf 128657491050586) (lf 15637733541) (lf 15637733541)) (lf 1441185969646010416) (lf 1603340847750594628)) (node (node (lf 117108525703317) (lf 3539297) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 119860593524939) (lf 131407411962027)) (node (node (lf 50031738740763) (lf 10201636888) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 118761551593620) (lf 1859763)) (node (node (lf 2214846489) (lf 14630920282) (lf 2214846489) (lf 2214846489)) (lf 103916399648939) (lf 8389369941) (lf 3490067))) (node (node (node (lf 1433759) (lf 3342661) (lf 1433759) (lf 1433759)) (lf 58827026571307) (lf 5704818755) (lf 1062977070778040484)) (node (node (lf 84022336846697872777953286) (lf 3441003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040583343) (lf 15906480325) (lf 68726792478765)) (node (node (lf 981886983952621714) (lf 15436128358) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437260579116744491030) (lf 122609976533143) (lf 208915598639164)) (node (node (lf 6644129827) (lf 119856968712216) (lf 6644129827) (lf 6644129827)) (lf 8389107771) (lf 1135028616763703452) (lf 3522841))))) (node (node (node (node (node (lf 548883) (lf 3391773) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 138548666662936) (lf 15235063971) (lf 15235063971)) (lf 4094074925) (lf 6376087631)) (node (node (lf 139273) (lf 3424585) (lf 139273) (lf 139273)) (lf 58827831861283) (lf 5704884293) (lf 61029808365639)) (node (node (lf 100615985504407) (lf 3211631) (lf 100615985504407) (lf 100615985504407)) (lf 11879702701) (lf 6375989323) (lf 8389500973)) (node (node (lf 2214830101) (lf 16912449541) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 136903762043093) (lf 16980484285))) (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 126456051843126) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429913260) (lf 193520355475488)) (node (node (lf 5570256915) (lf 3375445) (lf 5570256915) (lf 5570256915)) (lf 1053944579064422562) (lf 6912925767) (lf 131407143526567)) (node (node (lf 31338296188951) (lf 3252619) (lf 31338296188951) (lf 31338296188951)) (lf 12550856883) (lf 14027440272) (lf 1957999)) (node (node (lf 14832607389) (lf 14362001415) (lf 14832607389) (lf 14832607389)) (lf 8120639513) (lf 52232909905947) (lf 3260675))) (node (node (node (lf 630801) (lf 3408183) (lf 630801) (lf 630801)) (node (lf 15503515811) (lf 128657088397396) (lf 15503515811) (lf 15503515811)) (lf 12819325087) (lf 15772459235)) (node (node (lf 46731190542357) (lf 3244381) (lf 46731190542357) (lf 46731190542357)) (lf 12685025453) (lf 1663051) (lf 61030076604459)) (node (node (lf 6789122479188201341064) (lf 3539325) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464594523139899412) (lf 51132995510293) (lf 1076488969238724782)) (node (node (lf 12819112095) (lf 12080021521) (lf 12819112095) (lf 12819112095)) (lf 34638576115739) (lf 1810525) (lf 3195149))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 15637880997) (lf 136354743648356) (lf 15637880997) (lf 15637880997)) (lf 4765294659) (lf 130307766132963)) (node (node (lf 7822230218758660702340) (lf 3457381) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449600047) (lf 7315497035) (lf 1071986469458493610)) (node (node (lf 120407194837147) (lf 12482723845) (lf 120407194837147) (lf 120407194837147)) (lf 34638441930775) (lf 47834326425623) (lf 25233924152)) (node (node (lf 88521290514576) (lf 15704342545) (lf 88521290514576) (lf 88521290514576)) (lf 105015911211163) (lf 68725718556701) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3359011) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 117659824472116) (lf 12013887651) (lf 12013887651)) (lf 8389107741) (lf 52232909938767)) (node (node (lf 1319057) (lf 3162443) (lf 1319057) (lf 1319057)) (lf 102816082665643) (lf 97926681115943859833552900) (lf 1612349146651181126)) (node (node (lf 118208171532435) (lf 3408241) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 7449862223) (lf 139104127639781)) (node (node (lf 6241361941) (lf 1105937) (lf 6241361941) (lf 6241361941)) (lf 855785096552431766) (lf 136354006221012) (lf 1958079))) (node (node (node (lf 188423) (lf 3309867) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 116560715481146) (lf 15369412773) (lf 15369412773)) (lf 1564735) (lf 1859683)) (node (node (lf 12013707411) (lf 3490133) (lf 12013707411) (lf 12013707411)) (lf 3288703013) (lf 56630687948871) (lf 1071984270166999206)) (node (node (lf 10330428900450345598984) (lf 3449251) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550824083) (lf 5704933443) (lf 7449927759)) (node (node (lf 2214846487) (lf 15301640199) (lf 2214846487) (lf 2214846487)) (lf 136901614297269) (lf 12765570287955624935450) (lf 3416479))) (node (node (node (lf 1286289) (lf 3522871) (lf 1286289) (lf 1286289)) (node (lf 100617059360931) (lf 125358687682646) (lf 100617059360931) (lf 100617059360931)) (lf 4228358193) (lf 15772442787)) (node (node (lf 83418980732527781374738436) (lf 3342687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 15906349229) (lf 12175256455500821782594) (lf 13355938164705535279146)) (node (node (lf 7969822190145161576584) (lf 1089543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996995749) (lf 1531274456545656852) (lf 202317522370608)) (node (node (lf 14966579355) (lf 12482723857) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051482) (lf 6241869853) (lf 3326221))) (node (node (node (lf 9961593105864873607174) (lf 3473729) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 828759099600830600) (lf 138553901154406) (lf 828759099600830600) (lf 828759099600830600)) (lf 5033746499) (lf 130307497681061)) (node (node (lf 30238247673875) (lf 3408231) (lf 30238247673875) (lf 30238247673875)) (lf 12819243183) (lf 12249124504285601153092) (lf 7315742821)) (node (node (lf 102815008776339) (lf 14362001413) (lf 102815008776339) (lf 102815008776339)) (lf 30239992635415) (lf 1540282755446358038) (lf 16712016057)) (node (node (lf 2617548835) (lf 16912449553) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 121510733455517) (lf 3227927)))) (node (node (node (node (lf 89070240841860) (lf 3195173) (lf 89070240841860) (lf 89070240841860)) (node (lf 29140078338083) (lf 128654940913716) (lf 29140078338083) (lf 29140078338083)) (lf 103916399665325) (lf 122610245099679)) (node (node (lf 1543675923) (lf 3375437) (lf 1543675923) (lf 1543675923)) (lf 129205167038635) (lf 125358554259588) (lf 13208364209366475784230)) (node (node (lf 7895918115861830975622) (lf 3506545) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405347) (lf 13893198023) (lf 139104127639725)) (node (node (lf 10537361557) (lf 12080021511) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 136354006204568) (lf 2072825))) (node (node (node (lf 1237127) (lf 3440943) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 126456320278586) (lf 30239724199971) (lf 30239724199971)) (lf 4228309039) (lf 6778806307)) (node (node (lf 801725406134829203) (lf 3424599) (lf 801725406134829203) (lf 801725406134829203)) (lf 7315234853) (lf 126457663250566) (lf 136904835916005)) (node (node (lf 119307280507029) (lf 3187075) (lf 119307280507029) (lf 119307280507029)) (lf 31339638579221) (lf 5839151123) (lf 13503516619794991923246)) (node (node (lf 4228112411) (lf 15704342535) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 122610379350171) (lf 3547567))) (node (node (node (lf 1417349) (lf 3391803) (lf 1417349) (lf 1417349)) (node (lf 8486322024707295297670) (lf 138552827412566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4094107697) (lf 59930162520101)) (node (node (lf 117108525670547) (lf 3473761) (lf 117108525670547) (lf 117108525670547)) (lf 3288719399) (lf 129206509478091) (lf 130307900334283)) (node (node (lf 32437673631771) (lf 1089553) (lf 32437673631771) (lf 32437673631771)) (lf 101716973625493) (lf 121510330671253) (lf 811059)) (node (node (lf 8191210140627843104918) (lf 14362001425) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559987) (lf 68725718605901) (lf 3260687))) (node (node (node (lf 1302663) (lf 3391811) (lf 1302663) (lf 1302663)) (lf 1044936280432230536) (lf 97322144410151951708749891) (lf 128108474179749)) (node (node (lf 47830836371475) (lf 3539303) (lf 47830836371475) (lf 47830836371475)) (lf 16040452267) (lf 15906480331) (lf 68726792478821)) (node (node (lf 837756402579759250) (lf 15301640197) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835947542) (lf 122610110881991) (lf 2072701)) (node (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 4094124085) (lf 139103053717661) (lf 3424537)))) (node (node (node (node (lf 303109) (lf 3211559) (lf 303109) (lf 303109)) (node (lf 10773132750418740527108) (lf 116560447045686) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139100906021021) (lf 14967038111)) (node (node (lf 1812127763) (lf 3490125) (lf 1812127763) (lf 1812127763)) (lf 129205167022243) (lf 5839052867) (lf 131407277777095)) (node (node (lf 1253401) (lf 3424627) (lf 1253401) (lf 1253401)) (lf 12282405043) (lf 16040714439) (lf 1135037413930598572)) (node (node (lf 12684894365) (lf 12482723847) (lf 12684894365) (lf 12684894365)) (lf 66524279136281) (lf 52233044189211) (lf 3195139))) (node (node (node (lf 9739988966106397196292) (lf 3473717) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 117661971955796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 11732412989545260630046) (lf 7181459523)) (node (node (lf 29139004465171) (lf 3359067) (lf 29139004465171) (lf 29139004465171)) (lf 11611234469) (lf 180324605132808) (lf 136355080093924)) (node (node (lf 119307280490633) (lf 3416479) (lf 119307280490633) (lf 119307280490633)) (lf 31339638464533) (lf 1744981) (lf 16040943823)) (node (node (lf 6375858207) (lf 16912449543) (lf 6375858207) (lf 6375858207)) (lf 1116994424628740248) (lf 122060556427418) (lf 3227913))) (node (node (node (lf 1679533) (lf 3195197) (lf 1679533) (lf 1679533)) (node (lf 15637815463) (lf 136354072559706) (lf 15637815463) (lf 15637815463)) (lf 1441185969646010400) (lf 1603340847750594596)) (node (node (lf 117110136316053) (lf 3309923) (lf 117110136316053) (lf 117110136316053)) (lf 4228243499) (lf 128656686547147) (lf 131407411765419)) (node (node (lf 50031738707987) (lf 12080021509) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 120960574849172) (lf 1851570)) (node (node (lf 270367) (lf 15301640209) (lf 270367) (lf 270367)) (lf 103916399648923) (lf 6241820701) (lf 3522835))) (node (node (node (lf 1695903) (lf 3227975) (lf 1695903) (lf 1695903)) (lf 58826892337187) (lf 6778560579) (lf 1044961022799544484)) (node (node (lf 84023517438318590189256710) (lf 3457387) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8781505959783715651750) (lf 15906611405) (lf 8389501029)) (node (node (lf 1286173) (lf 15704342533) (lf 1286173) (lf 1286173)) (lf 105015777091763) (lf 122060287959238) (lf 1711436585126035516)) (node (node (lf 87650737709102135901454371) (lf 125354526933016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504349) (lf 1135028616763637916) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f143dc885511da0f3c5e3c7570d252f16010801b110613025e1c3a112bd254e587802100361aec4a9897a978323b44a488828ff3049c07a80ed12c61fe43b881e50036007409887f70f6221b45e08b6f0716257c1938ba507ee259a5e0c42f08be1e5c221898707fa259a3fcc1e50ff12eee3ae86e48ff3006c00e81310fee1ec443689630ff2257c5d2840b17251fe65b78b0f063e0ebc217877508be0fd412e835a824f25bc07687f9024e2eec2c3896b004200743cb89870bba2efe5cf854e977b22a449f88d2977725544a6839b0742258c4af8b6f161e09242c185810a3a07540414bb98eb215325dbc88517192ed61d9838a97631aa43af4b99861a0d123fcc96f01da008400e801b03ca04c43fb87f90f621ecc46a88890c5612fc301849d0b092e5e301862a971305d41f94b8386922cbe58f877c87872d24584400183ca00045c4898283d7008400f8b2e800307940f580f512c603b4000842f16de0f0c4af4b1f951620f21e1c42f02a60e845d283f50786259c19383ec800307ac07a896303ca06d4076800092a72ec42538b1f11e900065c18955129a1e5c4c383a112be0c7c5878b6f046a0934124844b088625ec04189670a060ff400087b911da129c4a5c693100318bc3af47d38bba2e645b84049951622aa000c04912a600044a5886911a21184181806f0fa61e8440081630c0a2e5a5d9c6310d1d2ec611a824d0d7a25ec4bb8baf894e2eb631886929707007400d81310fee1ec44368b82975709343574ba9864e110c1f64b8382a6117c3cb898717060ff4221896683d707ac5d3c1e517130e9c00e801b17112e561268b4e83d701240da8001129607ac1b281010fda1e84400816103ca03b44c18b95085e0f0c5b7895f07422e9600f801d003604c41a48ba390761fd25cac983009206d4000894b03d60d9408087ed0f4220040b1816112de07940768b9497430be40414b9f91562e763168b9b8f6223525cacb95004200741d0895f16de1e5c3c88987160a0ff42e6896b0a9e2e66457877d0f6a25125cac01d003604c43fb87b110da2e525cbc5cd0c4d2e5622f83fd17271e5c4c34b91907621aa5c7c7b512661d9a41dc93f10752e36010801b09892e2e49f88e297131d9c0988933170f236c3fd41eb83d625ba5c2c845129221a25bdc7b112591ffe49b87fe95c324b4497886c83d7258c1cd81e5036a047c00e801b02621fdc3fd87b10f6a21b449981eb16f6261c21780490002117c23183fd12ce058440087a10fa625544a6895312962b84281830300dd2ae630a85be83d71fec3da89330fee1ec446a886d0fea1ebc41d8b7b130e06d40a980ed12aa01244a9801f003a00044a58b8308be0d2421b843112be259c0b0832110020fb43d084190fa601bc0f58ab90c56181c4b94b8387ea102c1fe895f12ce2e0619083ec96ff01bc0b187d316fb24e44004b7b8f2e1d9c4c14b798dfe2c1a5bbc41b07d92dc6010801d16e12dd6126897a96e712440304b718a5615325b7c31f075e0e2a5b6c3fd0ef92dae3098b6989b617125b3c71b00c12d962ee854e957325544a686150b7e17142c281d70f2a13d428b8ab909bd2d8e3be8b6192562d7e49f893c96bb17343d7893d0ef92d6e2c387749627008400e8b1296b32aa441c4b4b8c622d2a5abc6170b09210e3db884296ab0d145a9c83b0f5e2d464958766969f0c7c1d5838c969b1ed44574b4b8042007c00d866111c61ebc44284c1093a160a5a4c54d168f239c48a88ac968b22bc5a1c8db10812d064428b3f927e22a259ec3b90ee92cee565883e96732c2c4944b37925a24bc4884b358c2a1612599c5cd0ef92cc6252868e965f18c43304b2d911224544984b2b929a0064594c32b0652005a593c92710412c963dc885496470c3c590c01f003a0d1258fc4c1163b1ed44454b1b895e15ac287868e90ff249c43f4b19894e130258bc5330c1e12bc2b54b15893a1a3a589c52d0a992b6e56d883a962314b44b54b0f863e0ebc1c6482d900a24244164b0d861e10041a04b0b929223b2584c48b0cc12c1e318865e960b161c2c04b038cfe19f427e849295df147c5774b018e8a147c0414aff853e1baa57ec6330dde1b3257dc24715f31aec3584af7842a0d8257ac6330dee1b2a579c93b15e3252447c4aef85fa020a576c64d002d2bae27b82c300c12ba614c83f295cf0f7c2df4ae58c92005a571c28f07dd2b86223844501052b7e324875e95bb238c56dc93f12552b6607d80f915252b5e4258ad5922a23ca569c0b90a952b461a082150d012b3e223861f0f292b360ba85be95971ecc4734ac981ea0dda563c48b0a912b0e56188b2958b192c3af4ac38f72229a560c6bd0cf52ab6005821d15592afe2f88060957b0cb4197801695771b9437582cf09ee018255cc7410e7e020a55bc7d30f8f01343d087c6956b1ca43484ab38f36002a558c64f002d2abe0058aad809a1e6c555c9370f892aa64a48844954f22cc3dc8aa592521d8a551c49d0ad52a86476868e953f1c5c38a8060953b136c54dc6190b792a663ae8a84952f1bfc54ac40b0ef52a4e11d823d1523002c037879f12721f4a547c7d300dd2a363bc8a8b8f622502544c49d0d252a1e0858582950b09343584a8384460d7a540c0df0ab929fe1ce876694fb08bc33f4a7b94ee08bc53cc39306b629de1ce83a31411) (q (ReplayFast.packedGroup 6 0x27a447187a58c661a86377865c82ab30ac4f288e3042a27a43198091011a11e432d8155139a0934137839307560ec43b589c917fe11fc4968933043627543d887b511aa24443fd89c5131a2554042804f12b207943a9874b0c5a18ac181872b0b8e157c05c80e3025602540de8a9082ab196c4f288e30c6626344aa8763125a1ec446a891102aa1a843d2839317fe11fc4ea87530e961624406872d138a07bc12080ef1043002c40f879f92721e7a406c2af0ec624b43d8891111aa24a43dc88450cb618cc4c68955010a2ffc244847f13aa1d2c2c4872b0e5a271460c80f1085e01bc3e8879d0f8a01340f08c488f4b03b432d8215131a2554048808d010a09bc13c86a30b0a180c244862b0c4a1d4c3a581af03160abc16d872b156d1a863b189330f6a1fec49687b1122224a43dc88450cb623ec4718633131a25543508bff13aa1d4c2c482af138a0e7c1bc830d18711e860f284648d43196c10a898d12aa02440468085046a07bc137839317fe12244ea87530e96162415782db138a090440e879d0f8a2054026821f038303140f0812a82ab1d8c49687b1122224a43dc880d0cb627944c68955010a276435081ef091211fc3a9874b055e0b6c3958241103a207c410879d0f421e943e2879f0faa0134005806f03c603e40aa860d08720702350c9d90ec624a43dc88b3108a1d8410a808f011a1a8407680f5138a310c1c98399028e272406f858e9887085432d876312521ee442288b30d4224b43d8891111aa21b447d863318860dd4217875308aa1d2c624c727188f2e5c3ca4c4583c62ade55b806e988726344aa830d06da30e4620c2b5187f0abc22e46a193b230fc4e28c410ade180c3508393076e0de418689c88d430244046826f04f21a8434e87950ebe10bc185837c98831d641ce8378987f1d8408f8594987b12742b84aab809a2aac40e4c3b81ea15c261cc1f3062a0c6410f88150f3a1e6c413800b08d21b2c5fccbf90da130de15a82af08c930d607a8378985727a431986ef0e5230aa619cbc1097930ae471865d185627b4618c763185f24b43d88c2d92221d2a615c48b13aa161c4ec8c29894e2a863a5890d12922a82613c30d06ed309636986cd09ce133a611c1df0872118a610c3b904f1307e29589d8983b07943154c1b87ee117a60cc98d12aa02141ba837b03e60c640788a90982f03b42c24c1587460c3c1fb8340982709341c84c118f8a0132607c40b074630363be8c0b96c21d9a604ca8d1259301e4958c058f5e24f45f84c038a563006064854a97ff122c32e4bfd972619725fdc3a50ecd2fe6170828896932d2432e4ab38f3a2aca5fbc4a70ad52fce5f9893297eb25145f9cb4d0a952fc6205877c97df03241a14bed891619745a38548911f0a0414385ad0b56056c0af84cd09922aba24cc937111d10a62798498884f10a402d842697d702cc08a4be9849a09da5f3c4fb09252f9627d849897c7191433f4abf8b8a16f42c280b10be605da47cc5f3157d16963c0893b0f7223e448d86cb0b4a1d6a5f0c5890b052f661d1876697272b743b14b1986d22e4c58c8bd8970709141c64b1986d22e0c4b78b1912d62dc45efc8a917b71ebc495876297070da45c9839301da2e0c1ce8963063e0e2c3c88584970712745ed4b1997260da458c8bd896eb2dec3b14b19970625bc1b480ed17be258c5a78b1916e92f7e1b4839d17252f6e010801b17b52f7648a888897b30e8c4af4b1997b22c625c1cbdd1706257a5eecb9307460da25edc4c117b322243d98bd792621d8a5c1c0ed0002256c2c4858117260e4c4aa80df02962e0c2ad4bd58dda19ea5a5cb4b16e12f4e3028626979b127435a4b8383422e0a5e5c24d07192c66010801b16312ec65d8858497270da43b389310f6622245c64b8f967e24aa5a5cb8f115d2cae30186268fa708d41c643699656260c1b487d30d7a1aec4bb897b03d623943d88941152e2e4a3e9c3930002256c5a5896f0eea16344b58b9308161f4a5a5c00112b6254e2c5877486d3257c595898316960e4c5e580ed06d2254c4b1436986d21af435d897712f618c425381eb17921a4a5a5c96f13062cac1c9895f17961db407686bd0d7625dc5a5897a979700044ad87750b162f344b74bb78dda1d3a5c1c1c903cd2cae4c18bb712be00044ad8b2b0b1a2e0a595cbb712be2cac5c1c96b17a62e4a595cbcb12c62f545db895f0eea1e5c00f801d130e102c1a48b83107a171c3d88941152e15644bb866916561d7a5e5cbd5176e257c00f801d061a0d1441e87b112821e5c4c38775152e2f2a5eac001077a256a5e9c40b0bba2e0e00f801d17052f4649788b695872b0c2b54bcf929222ca5e2cb9b0c492ede5e28bcd0d7a1aec4bb897b03d62e2c5db4bcd8002256c1dd802100361e5c4c387750b1a25ac5b885dd11521ebc44288d3097e15a43124bc592de00044ad83bb0b161dd407689550f2e2f144c3896b0bba1eb445587b112821de437f8bcb8d7a25da5e4cb0b11c12e9e5d3897a978b0eec2c580df160a052c2ad861f0342079a5d3c1eb12ed217e49c885e96ab18e442ac4a70d1d1fe6323875e8fb7007c00e830d16a900060008ba713051eb6010801d16c9049e03787ad0fb5000609380f512c6000407688550ff12f0e20083ce90ab2f0c5b78b0f046a09344bd8b93085e110c4b383fd094e) (ReplayFast.packedGroup 6 0x7941de89c49a671e5c64d4d318d761dd2688c2470d5d2f160278053178a17fa64ac6b70d5d22de49788b70ad52f163cb89ed0f12325463a89dd1996013c02985c70bf62f1466287950b0234444e2810b0f5d34be48a89129a5b096433e4d2b88f234a625384bc992b325463c4d27957a0a8264acd250f0a3252692c07300ea191c32287469a471d8c5c78548992b31d4029804f199617ec69189e513ba25644c885c70ebe2f142bf85810d3e02cc33e8205002d2f164ec8605178a1dac5ec8c951391348e03a868518ea277466589910b8e12dc2bf89d91a4314cc3028d1f894e1894671856a9a3b0c943af4b438c8a08bc35c867e915f22bc5a1834297b727a43778bdb1a3718cc32f4d198d7219ea68bc37715b20dd23eac7d500dd302660487629a2b129c2b84d139a1a32ce5b0876298eb2774047808d009e014c2e385fb0bfe31d46598d13028e16242c6839313b227b43028b9a978b2f144964b9b97361892689cc79138a171c68a8d171a26276268bc92d125e23543028cb09a2b1d842ca8cc50ed532ce2e38cb30b12161c4e289ed1a273314688c76b173b24b40f28b9c97372e6c3b54cb393b214cc30289d901da15bc459ccb31165236631687b991b623623d7c9cd073a10bc6658767125224ac3dc87af108a238c68889d90b0203b41bb830b0eae0c343af89c91a2615741b08479042a19c433089e09a2701c44c880df01b20452688c5c71a1f181465a4cf980a6013c67c85fe9a1b1bc43bc4cf99322256467c8ccd08862734217875d009e014c30089f11996171c4c8805112b21e646848ab10c8e05d44f085c50dfe1b841f883f5085a1e0c66b893d138a1ebc1cd81e510d6117a684cccb0b8e01d40298d091a1705d46394d0995da34244f24ae595ca2782684c9e90e521bc4683c7791a0b24f43d7890f0e95340e3b6867e99f32af43af47b18f6202e441e834299cf08bc1b04ccd99f2332c039807100a2013c3ca8cff07d60fb46738179002a33343af4ce782ea339c3af4d0196c21e0a67fc99112b22af267ecc650c5933ee35f827299f30144027878919f20c842164cf98f12332c03a8053009e17fc3ca875f19ce05d42e283f30dbf1b7c26f4ce780ea01cc4c8895915da2ac43a34ccd8dba0a8a665cccb199a180c2e3807500e21e4431085b713e233e431288d30f5e24f46734cd7811e02341dd858d19ad33e64f889c919ef102c3be8cf5927a1ebc679c8d30c492cbe597834099e307946478cef99c6189a676c5c70ef933ae200877c9937014c02785fe992b0e741d38c9b139a271408180df192933a6190875e99cf2db44e88b8119cb0fd43be4ce3979e2342670cb0b1275337e3ab8690826b01c44c881350156045266ec94710860d0266dc94912193366047808d07260e641cf89c9138a162466bc0df02a1335656289e499a7189c3be8cd196be234a667c08f011a042c1da814e999b013c02986150bfe332e30185c70f2e32da664c7290c721a3a57fc64f15fd331e1868340998302e466047b58f6a2362662c08f011a0e4c1ce83a7139a27140858589029d330e0858be0998311e42ae4cbf993e1d7a65ec6dd07e532ee1d9877499731bb432e4cb793da32d63128b9b0ec532ce3dc88d10c4932c60f28626995f03241a24849925e2122656c92f11e132a6047808d07260e946544cab8c961b8a654c9c50216053a653c053009e1802652c39d1399328e1fb83ce8f6b1d4c3da8916994322ec46d884c993f00543284c9d916a24fc48e4aed932225645764c9b811e02341c983a7029e271264cc3a7192f07943b3862717372e6c4964ac395861e7264ac08f011a01c44c88117023a0eb40a84c93979e24a2648c0b901920d744e44c8f81ea15ba641cc830685316623c8c590ef132362958548991702440468c8787662fa2641cbcf10711ece3cb89f088af27a40aa87b313aa27a4377858d138a1e5c22b48e787660e323d9c6330f651f160aa89e90c6602e43e289c519062754643858b13b21ece295848b0a9a22b43d988e70dde198a644cb931611321e4f689e902aa32163198c80990718cc2c689ed19031d8c49587af11c631b6377865e98d30fd43c547c5817231a463684568f3b14ac2a5445793d218cc0aa89f10cbe238c47287af0f621fd4469890f1282310c3bc81910bc226344aa80850ea61d2c16d82b10e5601343e2879d0fa2079422b806f025631fe0de862a98fb2e4c32f4c6d98d205544f486330f2e31b44f64c7b8ed62b7432f4c798f2e27b263bc2530d6931d6029804f0aa617ea639c4df0b8931c60f2845e98df2d4c1a44c6d8cbe238c3d7892b18d70e9c3b44c698dde27a2439c6510ebd1ede3db887298cf0fd405c839306aa0d244e44c639282317e3d888e50cbd05564f48633042a05543d788ef17b627b46318c5e98cb07944e24c6397b61dc44f64c61862a0dda62fc091011a09bc13c82350d762ad44f24c5d8eda09e2545ca8b11c9316e1d7831f06b52f6e5ed815498b3171c2af4c5789121972260c47f093e130262ac5351565314e0f2812a98a303d4627c43106ed31362e3878a989711e42af4c498dda1e2a621c6f70ef530e62a685df185714bc2988aae98330c8c19280168df318cc37c848d0cb9203642289490fe51fee1fa835a82ab0854048808d185627940aa89ed0d761dc413c415582aa))) (q (q (ReplayFast.packedGroup 6 0x1c402889591322014c092888b0e4e1ca44f48cf90f2a2744217844d07fa2a344a0893d125e24fc44388f110d634d43ba86bd13c21c943188ccd1a561d74558855d01560e3425382350d252a3655e89f09117211422b89f113ca171c2538d6113c2222c47788ed127e252449e890d110634343a58d2b13d21bb4479c6471581222e22b89e5108a129c6b089e10b8e27c4092868f151a24fc49e888b0d7a23ca546c8b51a11239632e8a8d11c935864f886ff08ae279431885c71aa7354c3474d0991a62634047808d010a255434a868f0eaa18ec3128d610ae2182c4e280ed15b234240a7488b8efa34ac445888711b624bc48b88d51a4b1d4422c862c824b27c4653884508ae27942e38551094e04943aa8091011a1dc43b68d25128224bc4788693046a09da692c7791a1a1bb437f8d2513d1049622b89e5194e2114253858d138a154c2a889f1199601cc0388051009e171c6b0893f127a04943b8876d11e61a3c3938cf90f2a11342158bf113920c7c1ae48f38c5e18c43bc8bd513c1049647688f3129224544688883117204926b0c885116a234c092c4c30ae204943164c91925e11e4472865c983325644c88c1888af324422b88450c96158c4c88075096a1ce43564d5d8dfe35726afc0490a9122ae49788aa87d30fa43af4d5d8916356e2a48a8d1155324635b89e10f2e27c437f805100a61c9422b864b00e625644c885c7199a1c9c68344578d76115a5d8c3270ebd115e4f484570f2e27c437885c70eea33e44e883fd0efe24f449f886b1a6a10c464589cc88af211409a8ccb1ab61d745d8864513c21f146ae8457026a17b44ea808f011a1e243b88147192227126aecd5b0b8e19144f089f113d21bbc0aa862f18c7318c3bc4d5b8eda013c02987970c0215444f889e900a2171c39186f10cf633e44f089d102aa18cc6318b6c9aab24bc4724d09876a27325d8c07500a62bb43258b14908b21144f6879717611fde49787f697632ec442289ed13b2013c02985870c012ec65d889cd13e2276466585c70b0203b46ad89c91a1233fc4e884311a7d342609a89f11762332c4ec8581194e01c40278959132201d40298d5d020a1d7c6aa8ab11a1205da6aacd550ebd35762c0807112b2264403a8053022a02ac2ae85810ebe2c5432384949ab704d4653884513da332c4ec8581176201cc038899100ea014c66b811517d602c43af8b150b8a1b6c3ca8cf90899356637085c49a7f0c345f883951a7d355e20580c907422fc44a0892f115620f41a18ccf8eb2152a5d8c9d9108a27b4665804f12b2014c3008587160a333c0888d5701c615745d884949aaf04d46658071009e25644c8807500a60c7c67c875f02ee35565588c729aa733843bc4d51925e221a69fc94110920dda693c0d906b9213e43a884e9a4b2784687c6470cf533363af86e5041e349a422c84513b12ec64ac8991002e2ca456f4b15816231ca572c763125624fc49e8abd8b8e238e5b68d3e91531d843cc4845908a22a42c489c50b8e2e743b14845976204d44548ccb00e601c403a8053108a1d8c495893f11c62af458a8ae51a161132572c95913222b9258acabd194e2ec442289910c96332c03a8b15096e161258ac95913222ac43ae8135199601cc03880b10b8a1134370878907e12af64548135194e21143b18931122a23cc495893f11c618bc66580710f2a33343938d2513c22f6c32586db13ca2c5455f48898dc20fca422c8890ebe332c5d887631252252442289cd0b0a03b4059830b12b2264455e801713a20c8c4e48399189d222609a8ca713aa332c4ac899100ea014c24e8d0f09261d8c498875f122a2af444484bd091627846a885c509be1c3c68c4d5180e2013c6a4c0b502ed2ec64548ccb17621d8c495893f11c635246a7cb290ebd35264ac89911a1e16140888ab115cb2f6c5724bb1826a332c03a80531a922ca45d8875f0b8a192c26f4d4b965a12f2594c95913222ca25d8c10b1a962ec46a6c3b10719352e038804f064e0cac0bb4d4991521d842cb4d3d8c8a32a618f875e925b18c437f8bfe9153332c4ac89910b8e22a44f8892d0b02044465489c9063e1d8c495893f127a343469e89e89a8f2784699c6ff0ef132a64f88ca9180e1d9264dc7270e9524b645489f10b8e326c69989e50ec627344958929127e252449e88451a1a27a4325892d073235166a089c89a87122c2a7492d9a1a27a432580ed139a25644c8877d07ea35044e48ceb061a27441bb8abd085e0fac496829f020a005a6a0c959132230643af4d33999634cc2bf4d3f99f22742699c6851a1f264403a84b69937332c2c0492d80e2264408a8beb01620fb2454c5c7199604d42f689d50ec624b449788d512522524422892b127e22a42c080ed19fa042c08289cd073a326c1bb842f086233344e84c9b92b226441858759061a0c542a589c913a202e420d875f06c2081c00b4c75885e118a5e2c72913d11ebe0f2862c826b013c02985fb13ba171c69989ed026a343c4ec4135999631d45e28091011a25644c880530b021ebc4f284950aba02ac57680170ebe082c1948205026a09ba3d7cccb18ea27745e289e1193634cc4f6857f093a16046628959132218c43b28931122a23cc34787270e521e544f487890f5e0e0c0888d3d95621d7a69dc4a71a7315ac3478d3795aa22e269ac39308be) (ReplayFast.packedGroup 6 0x22ee4bc88ba914b25a445248a392ea228a041c959010522864ac88a0913f255c44f4035804600d2015c94f0055219e00c88669237009c64542bd85d60af2020c023008100fe043802d007d020e4a880828027004c04140118022020a00bc9a9002d24564d280169213267400b48df9382005a46dc9bd002d23364dc8016918b266400b48c1932a005a45fc9b5002d22ee4d88016914b268400b48a3935a005a450c991002d227e4c7801680f301e400b407780ee005a01dc03b002d00e601c8016806b00d400b402b8056005a433c94d002d01ee03d8016806f00dc00b404d90ce0132005c86700151f0e43387c28fd3219c3f4406f919a01ba3d4c8cd0f511f2e48487ca8f5724243d547a792121e9a440c9091101208e48488228f8324243e047a3924e1e8a40cc92710311fbe49387ee8fcb249c3f247bf924e1efa29ec9390a79224649c8890905324e441448179272205a3f1c9390fc5209e49b8826903b24dc40e47eb926e1faa43cc92f10f1203e497880e913b24fc48e4831927e20c223bc93f08ed202649f880883ff24fc0ff4193927e064a44dc93f1181215e49f885690ef252443b47dd92921f7243ac949117d0aee43a82ba8fbf21d43ef47d990ea1f62054c8750151217643a885c8ffb21d43fe481391b6204a405c8db10151f3e46d87ce9133236c462489791b622ea419c91510651d6e492875a90f7248c3ad4879923e1d6a43bc91b0eb520de490875a8c87237c321453d914614f241ac8a50a791446450851089df225c2774833913a13ba418c89909dd204e44f84ee9023226c277447790ee11da407c87908ed202e43d847685d320dc17442bb906a0aea404c8310575201e41982ba83ff20440ff47df902607fa3eec80f03fd064e40381928fb3202c0c947d79012064a054c7df01511f3e3ee80a880df1f6403747cb8fae01ba026c7cf00991f263e4804c8f571f2c026400b8f56002a3d4c7a900151e9e3d3800a8f471e8c0054c638dfe318a5e4c63117912b660178ad8952700c45494cbf816a32fa3cdc01f0f3535f63188d7c9bd7191c6f541c1874207026e0c72916a9364e1948d9296ef0c845bb47db87321f6a580c03b160103fe01780fe819f0074067421f803e087a110c01f04410406017810081fb00bc07e42418062090211fc031047d090e0188242896300cc2584afb8c9a2bea01fc01b007d033600e80cc99170afc6e042bd81220af25f3c02917cd2fae35d8c8a97cb00a45f24527806e2faa049c0930a4d12d601d84b4897300ec25c44b7807612da24bc029092d14a604985288a4b024c29240e3804a038a073c02501cd039601280e481d3009407441e9811e07a2020c03500812bbe01d8aee822b00dc08a4117806e045a08dc0370235046601b8118823b00dc08e44938052124a075c02501d50c26048830883cf023c0f342578072095a24ac0290929126e014849a8467009c1194dc3804a370a704c4f309bd10a601484289c0f1af43ba4c3d86f60ddc11a8759187a1aca702c22304560a8a3cdc6310c7618f400582210f3624dc40a4e038eae0c5c10f865e857b0af41844e01864e36526ffc1e50742117a6fec1a70c0237ee02f842c9bf3136c2de4df789661ad26fac4db0dc537ce26d864b0e761b8a6f8c4db0a4523fe48a88fe907b24bc41e4def8de224f26f6c32f07d923ee49f88fa9bd71c4437184f30cf524f63b3893d125537a605d812a9bcf0a5c1f547d18fa201ba6f2c2c30545123e26184c508ce123a209c5e308261df26f1c2e705ca0dd2062c0c508260d0a6f0cc4d0c591f3602688cd0f99377e299856a9bbb1d5432e4ddb8de21dea6ecc5cd1481375e23c84bc9227244c48a88d69b3b36743a54dd5846a03b41bc4dd38c62290a6e8c7bd0f3f1e7c0054dcf8b8e16f26e6c5cd1a192eee5dd83ea9b970b6416b83749b930a741f54dc787ea0faa6e2c6ef148d370e056819701d1370610182329b4b1bfc6d24dbf841608241f54dbd85460faa6ddc49d0d5936e62e68778927b24fc49e877a9b6f0afc1f54db58e4e1e526d9c23b0c7a1a426d8c29f07d536be23c86609b5b180c2bf4dab8c2a1e526d4c3011b4f08d41374da19b421a3a6d2c3f50ef5336e3a588ed99b623b26d1c533148136863aa85709b3f1d346cec77b1b372d7c4874d9987e60fac0cc8aba9b2f01bc3e887ba8e3f1bb43a9471d8e3a017c38f4d95849a0e226c9c2530721364602e805b0e41363e0e881d5160936362538763192615ca6c5c2f70545362656d83409b0f17dc2fa80609b0b182c3154d8380ba017c2124d818e5235fe378874a9afb1d9459c86929af70d7c1ad81a301c935e61fe8a3896072c0c6bbc0290cfd2fb63188bec9aeb0c546b9c43106e935c6185875e923b24743ad4d6f844a19f25d0c039174135b601280290ab935ae2968ac69ad30c3c1868a1c9acf161c2ad4d65937a020a6b1c1d10b093586318863314d51f4649b87d09a6b2cec1a04bc98d1e2f2432e4c9d8eb632742b54d2b804a00a42af4d09873a0dda572ccf913e2049457289ec99f3278442281350bda2754295812513da171c5584ccd80de03f43eb89090fe1329e2178794957b0c3c1a04ab18916348a546c443072104963cb812491e3122c25e8b410a91222e1868ac8910f27a422bc6f70ef1049665389f1108a115c4f28ccb00e6)) (q (ReplayFast.packedGroup 6 0xebc1c44fc180663f027e4c5870afd3f063e38fc0968b0d0c5a2854a9f8f18743a187949f8b072c08a4fc38c9a23327e0c50b037e2a3a7dfc37705c60de27dec535093e15c27ddc24d076609d27dcc0bb06260d0a5b9c55b0aba069c5b94ab58c722ad2706c75d1c193ede00980369f6b14d43cf4561804a00a42b04fb38b063ec628e84b69f5f11e42ac4fad8a5a16b27d5c0ab01c52b6e0648bfb15b60d0a7d4c1f1055a0a2a7d3c1f504413e9664987669f47030c3d14ecd803a006c1b48b211d9a256a7d0c7fd11793e7e37f874a9f3b24ec43a85aa9f3721744a34f9982be056c0674f97969a21ea7cac30308b92fbe1d08bee9f272b2c41b4f919a5e1d2a7c7c08b0ea12d9e38c8b669f1b121c25e4f8b8c8e1c3c01380290d013e26019802f0ae13e1e31c889c9f0b1a3c3aa856a9f073e047c18c110bc21c143bc4f838bc610143be4f1186523c427c0c4031eff1c1c3bd4f7d99a21de27bdc1e508c53de627984949eef3c3c2af4f758e021c0c7b9c7bf0f913dc623c8be29edf07940674f6d8f6e23727b5cf4109793da63128f67836618b27b2c4eb0e953d8e29685489ec318fc3d14f5f893e3d2a7aec1e3031e189a7adc0b90abd3d6604b80fe9eaf16242ad4f558bda156a7a9c4ed0e953d4603084f30b853d3e58f8cea9e9b2c7c1a14f4b8a6a15aa7a4ce6313ad3d1e2e68f4599ea33aa7a1c5cd19d53d065e788829e7f1adc3ba4eab87423aaa79ec52b0ad53cee086838a9e731b8c79bc7850b792a8e43c862f15461ac279ac5c70c493cce4e085c29e2b3c542de4f318fca033a797c5df01961e72796c62f0d213cae195875e9e53209c1454f178b9e3c5a793ca710c66299a792c3f71bfd3c8e312818b0c553c86379874a9e3f0ca478ec64f0ebd3c6e1948ade9e330fd46244f1782b616b278ac1cf0b853c4e12a86b49e23093c1c44f0f832e02b40714f079e0e1d9a786c50d09793c2e42b886a9e1300cc01684c296ff0c3c1a183cf079a030c0dc8b7e9e0f24cc3dc8e309e0b1c3c3c54f039cde2a3a780c7b708c53bfe38786809dfb165c2c04eab861e3aaa77dc03f09853be613d86e49def128c2614ef581da1602779c3fd18e13bc64e4801100262312777cc2b0a9137662ee8dd89317134444a804d1316002a776c1b5013e058a775c1bf0c162a3a774cb7d02c53b9e3d588c896a72d4c1a14ee58132033a771c01311b53b8642b83ce9dbf1f6c4b14edd8ece26ea76dce33019d3b66545877a9daf025c29b856e9dab02e46b34ed38b0e16344fd4001803a006c000812c9da31d743574ecf82160532766c841170e04b2765c5310186152a764cad5106d3b1e286856a9d831f447608a8e9d8b127425e4ec389163ae46914ec198223a6c3cf4ebf91222a3a75ec6370c6a1e7a75dc1bd06ed3ae629785310f3d3ade23c867e9d6b191c33e4eb38c8a2c0a758c7d1151e1f543d18c111cde3a6a757c20905413ab63d181b51006058a755c3f71d213aa6457879c9d4f054c2df4e9f8ece24ac59f8e9e9d4b11b444e4ea387ea054c1e74ea18fa22a3c6088e6f091a153a74fc7d10faa2a3c6088e6f1d361e8c74ec531018639ca74dc52f0902152274cc64b0dc93a5e2458664905b058c416828a9d2b18cc5294e938a5e18fc43c4e91819237fc747cb9106853a3632782950dc93a2e295856e9d130fdc743c1df08bd3a1629588789d070c3c1ff8e8181960d0a73fc011007139f636684e70da539ee32387130d0139e6380874a96ff0b845bf4e77819e1f943ea4e758a323822739cbf30ecd39c631e8a909c4f17447134e6f8bbe176c3e34e6d868a1d542a286609cd714bc2988ab29cd3176c3124e678a761e8a732c9e313662ada731c5891cc3042c2c04e5f8c7e397629c889c9cb70fdc1a14e598b12156272bc215182939562e586249ca7042c1c54e5189323042727cbbd0a9139363d387f09c9717242a54e498c7234ea723c7e1019d391628f84b49c87191435b86ac9c831bd43e34e3f8c8a19ea71ec75d071538ee06787a70fcd38e6076838a9c6f057c5574e358f3e1fb407e4e338fca1f22718c0890c5538be527860514b127764ee80110026228a716c6310c66291439c8a469c5718c43198a5b0e722972714c5db1c4f12342a44e25942218145074e239482181451f4e219156230a70fcb7d151d3876299856e9c370c541ba4e1985221b9a70bc5cd14bd366614f8d989c2b28e421883ce9c2703d42b94e1185ee0bec1094e0f84a21ad2706c6eb12420a82705c07700f61882701c03b006e160a6bbcd811401145628a80929997173452e4c8b8e521b2a4e0c1cf02ed26f63e289e09373358437b865c936b233445d89b18c6619724d6c0271aed26a6013802506bd269632789a186461d7a4cec1d3022d266619189958ebe081c1ad49918de21bfc532498f93fa03d45114989841e1374375497592b217fc2ac49598aba06942ac4925999617ac492495182220e2a4a6c5cd1145252667587790dfe284a49fcb1f0ef524e6198803700720e3a49bc027004a0d8a497c03b00721ad2493c6e312421c92492c5b50bde2484030492389b216d424a855892431b8c16186ea923f2e1422e491d861a380a00bc971002d24564b689149213259448448df9312237a46dc98511b523364c088cc918b258446248c192ba230245fc97d117d) (ReplayFast.packedGroup 6 0x1a043e3870112f140361a5903320b624d43db8305201a1172286c93700520094007800d1ada157c2f685c7114618b431281e50c0a41da1a5c50d12da0d2c21787950e4e40cc82d89330f7224c4697875120ba11542e3907b0c55417649987b9126234bc3a884550c59143649b834b085e1e54007800d2066416c49987b912520c2c01480251ada157c82e85c712f2143443b9069002e16243d788c08a1b003c00686330c62233439c897c869740cc007800d0eba00a4013850d0dda1a044bc86ef06962332827c3dd05410d2e84083f506ca40cc007800d0eba0154012802300b21e340e486e50dc60f7428c84dd12d20cc430d861508620d2c08e904f028e2572840c9370eba01643c5878d0dc614642da84dc8a1b416c4988d2f0a1a0c143a9500d801e00341fc840720191436007800d20b624cc3dc86030c4a171c8358d2b114625b430a850d0a5625c283fc0170c2a228a839c3031bc61d32835c00f001a171c2e4906a8a1b003c00689ad11b6416c49987b912522f3c3018957129e006430d86190c2a020c4b882d30ade15ac07d8feb0c4a14342e38a8f1a5639bc4b64937801a003c46f8937114a0c9c4b28321118a26b446d839920b624ac5af9073152924de49b907f12822dec82d507fa0e641f61fe877a926f41cc1c9906f12562d7c3bd83f5080224da3e7c00f001a26b446d87cf12120c7c19388c512d240cc3b5892b16be41f446f906d19d541f6007800d135a236c819876b12661ee4495883b0f9e242418f88c5064e25a41858029004a0fdc7dc834312ba030c48a8d6d0abe17b42c485c7114625c483cc6050c49406e3a280828f9f003c00689ad11b60e74007800d0f9e03e4077801712ba406c48a90318b1235b280dc00f001a26b446d87cf01f2005c04b80a301da1d740148059004e416c4958b3f1ce615342e385c90bba228c46f86150b0a16f428b84df09163bfc4bc4de981860d0a3e7cde912da14c4185800f001a416c4948aa906ee2f3c499907920fa15bc00b901b0b92228c30a85bf02a610c43e788a5018640c283ec30b20b624a455483771bd241e44b6901b20f710bc30187950e4e003c00689ad11b617242ee88a311be3fac376878b08622b9c452501b9bd225b4185800f001a26b446d905b12522aa480d8376a0f325b4007800d135a236c2e3901b9d3a2584190843112d137a6185800f001a26b446d905b12522aa41bb8933170e2f3c01480251ada157c2e3901b11be17b445184310a76229419088c520f2181400b8589118207946f45079801e003464b856f20ef25742c48016a037416c80d892aa0bb00a4012855f0b8e416c4958b5f001e00343ae80270d021bb43c2905ca0eb1f1c0de8a8ea0e71d7480cc029004e406249bc93712c141c610e8407068141be82d9033801e00344d688db07460e74819506d801e00342e385dd20d734ac48a506980520094007800d0a6614ac451891520cf17b42af506587622572831cb5f0caa1de2830c5470689195659f889d0caa152282fc1e10c5941763bc88dea0b7003c00689ad20b31d9c46d50579d1625c2827c00f001a26b446d81e508be21b45bd8c6a935b26b44b0904f126e0c8402a80570f2e10aa82ace6b20a7205410f504f935a0ee44b0501b96be406a826c055004a008c0a8814d0212079a81dc6350c6e2aca4d6c00d001e26b4811501f80ae008c0138d0384ea09e41768308935b41344d68d03201625b402a80250046407c4bc876f0bba413c064903aa0a3149c03f84b6a09f003c006848b0a9e22b456586bb125a22fa767c02500463b3a826c76d135b340c007800d135a0e4c3ba858b20930e844605043877a25725b2c5dd19d526b63ae89ad12f2340c805896d0916410c4208b4d20922d92825c7550a994126681900b209225b2821cd03201625b4821904981922574823c58b208b0ef43ba5043861641062058342a07f34bc3a9503d927e0d0a641c52b0192320c647503b92ba40e60a8814d038a079a68fc52b1a3d3eee35d8fbaa06f07946019035977a189a819c909063e2582818c32112c1340e006800f1a06408e3cb88de9a07408c2e38055001e016400687770c0235b42c688c11a0625e437f8779205f25143dc87aea05b0794815c40b0c5a33443c150299efa1892681c75d0052009c6815027891a40962428aaea0470034007879711be25c4695896d0bba14ac80d89411156152480f9021891625e280fc75d0052009c80ec6bd0cfd406e007800d16da22941908bf11189406637686ff0d0225e280bc877127540560a387710291404e0f381c3039216fa808c5190b85403e0e6844ca01b258419088a4a017161c6b650099eda117a0e4c1c903cd401e0f381469a37087468d50058e261c44030500381be0d72800c5711fff34dc3494ffd9782130a7fdc4ad095e2a427fcc421084601827fbc43106ee3fd6427875a9fe7107c0304ff18172156a7f7c60b1c253fb61f682c107e53fae3a58b37966e1d927f4c2dd03ee0a227f3cb8107e20bd46f24fe5845e19f27f1c62f1f5f3ebc32e4fe18ebe02bc196803a9fbf2e2c4874fdd86ee3efc21c87d09fb7355441e8fd98cbe3f5e3ab83409fab110c1f54f939f2619727e9c22f0e261c441ad835f034601827e8c637062221e2556c21b15593f3e22581168e171044385877a9f9b18dc188889c9f97)))) (q (q (q (ReplayFast.packedGroup 6 0x220631788788fe3301c82683f5211a410c20484070dbe2574818896d12ca0c341ca8023004e1fc43b3830108b224a4554837706ea08d4440827298ff3dcc01f488181da0c343b389291552372c49987b90696255c4a7800f003200343af85850d3612dc45f8503047631fc74f47f18ac61b7c4b2830d072a255c00c8767125624c44948933126a2cfc41d8bdd15521ee43db837706ea118c0ef87f1000a14c40618e9d0a9a0d142ed848b0f92206411047f192ae253c00c80ff0fda1fc473787c70f82220473484871d3600fc3cf84bf0476142c258504d92ca301c02a81e70dbe25741868395001e0034761842f086e10e43cb908d0f2a236c3c48727203622fc3b2892b126220ec6978ad506820d0c6d9904d0ac225b474080c30ea2426e3b289330f7224c456a8957129e006422a83051d3e1e6c315850b0d1d41363b2893117ba34bc495883b12ae253c00c858912da3a0482e87510a8e0c1425e84a51d3d3b0e2b186df12ba2594186839512ae0094011800f00320034826837701da05242c5858911b625b43b3892b126a20ec3db83410686117c22e8ec3055e025c0ef8e6f0fda03fa826c00f001a213c49a90590b160ef482650438f2e2612761c965072a117c0ef845d0ac61b7c4ae830d129e0094011800f0032003407681490b16162446d896d0ece3a74495892901fe20ec55487ed06820dd440b82af03de3b0c1104c0780aa079c36f895d12ca0ccc02b800f001a237c216908d2086162c2c488db12da29fc2ee8c06a0871b7c4ae8965061a0e540128023001e0034826814901da410c46d8377109e24d453f50438dbe410a80dc743203542364b2834b00ae003c006842f086222941f5908d0f294266602886aa12f2c9c1205095853a11141f95093861a0e5421c80fb06ed3a062048e80a017253c00c837103de402a848c76715c2117a847c1d90291306e1ca84311835423617b80830e7e0a8a845c9650ac60c341ca834b001e0034076811d03960ddc0e88431038b0fb4452414d804a008c006814d02a2071408e500b9f7a1e7a36fc00f001a402c46d89650666047c1df830d072a008c01381e517f624a449a8aa90f6e1b7c1ba8da908c54216180826e8dbf0034007900b11b62fec49987b903ca18b4006800f12ca10c44528439086e10bc80588db061a0e541a58957129e006402c85c71a5625b48428adb0b92176c2ef801707ea101c45187c70c2a0fac54785bd0f2a140c36f50898c0a323a805c965061a0e54007800d0f2e237c843900b1229421e20580c90bba4202805c965210e10e421b800d001e1e5c46f840b03ca0e54805897121122354836862ca11303d41868957129e006441e884917a23ee41a083791f7a07bc3cf8eeb151e128c7095087801a003c3cb88df081607944b2830d072a3a4422f891510da402c4248ac912e142164b280f503ca0c341ca895700320324295812b0fea1fcc59f883b15522f3c601834306ee3efc74585710bb6177c841c4071f8122be06488af180542061a1883d20ff25045f850778dfe1e0a7bfc09902c110462088f7ea0df122425e4c93992615c2834c029004a419a430c7ab10c1415e35c8be296b30ddc5ac83429ddf11a426749ad81f615ba49bc4b70b09143643b892886ff003c006852d0a5641fa1a5c75d0052009c83789311a5e0dfc1a5897920ee1a021a5d06f06fe24c4697874b001e00341a58909063e23144d688db20de24ac41d832712d2305410e821b06fe24c46978e79126e171c49987b9167e255c4a780190cb61434316896d03c63bba1bfc00f001a26b446d906f069624241938969063e23141fb8727126e171c49a87b712661ee482b895d06fe1e5482dc6030c490dfe006800f069624241bf905aa0af37fc64c9033885e396e3018794926f396c4ae8d2b12da41bc4948bcf001a003c1a589092066415c834872720de0034007834b12120c9c18f89311a5e24dc02b8055084a41ee3c590778dda1d2a835c4351d1141a672d895d001a003c1a5890907620154012802320b6051c0e48794a0af03b40859056a0b70034007834b12120154012802320b540ce006800f06962424193831f1cb6257449b805700aa00940118603084a1e2c37690330e4e1e541bf905b88960e0c8035033985e41ba72dcd2b12da41bc495883b001e00344d688db0696242418f88c5064e25a418583a50192396a0c4c46303121172806c3031bc61d420c5c7cf08be062c0c3879c8f9f06440c6879c86970d2c819905b126a1edc4988d2f126e41a42e387cf0ea63c6678c845c8f9f015483485c7001a003c83588a3202626b4819905b12661ee4286896d12ae00648068e6f0fda24a4554830b06960ddc07687cf004a008c6e590770c56077c0f2895d01fe05242b1858ea0ef41a42e3800f001a26b446d903320b624cc3dc850d12da255c00c900d1cde0c2c4948aa906960ddc49a87b7126e253c0de8623151e117c28783f518923faa834c00f001a26b446d903320b624cc3dc850d12da4034185892915520d2c1bb80ed06ea24ac41d8b3f0f9e1d744ab894f005200940118019004e18b431281d9036607940f1895d028e41dc6e58459076e23141a081ef1d82143c3058feb01fe1bb483487eca0ef40cc82d8929155224c4697830b0eba255c4a780290032009c3a887531bc6143c3768a8f20d3) (ReplayFast.packedGroup 6 0x1bc0ac831d086a0f3a805c00d001e3bdc45f893d11be3e2c4c08eff8e523faa77bc029004e415a672c6471dfd259618c8531113915a604b8aae8ac3122c8258bfe80b3003c006856111b633944b2856900b225840128023004e29fc494893515521edc77b83f508ba117c18081d903ca25741db814704de03b411a837a99cb003400789650862229402c89611c66158446d88df14fe24ac5af834b004a009c1b0906d19c91fc6007800d0fe11b7e007800d0f0641dc68686de9ee703d47454c3d90922f4461e4ef780b225841a58025004e0d82719c34b004a009c6b6c41b06c1301e24285488fe31bc437f86dfa032233432389788ad301644b0834b072626a22b0c05912c20d2c012802707720d7a1bfc5d30ef9071671980cc829b14b42e9854a80b3016436f895d06660094011800f001a053445281c506fe158422385688ac30ccc006800f029a22940e2837f0dbe25740128023202a1fc42b0884f126a0034007814d114a25941ca83330396301a3f8c333001a003c0a688a5038a0dfc02c86df12ba00940118569823a40522b0c333001a003c0a688a5038a0dfc36f895d004a008c80a81c500b225c4199805700aa3dcc845437f8696015c02a81e7038e070c82141c5801a003c0a688a512ca01644b886df12ba0e54199834b00ae0154012802311b61d9c4948933126a2aa43dc87b706fe07142178569122a15842e387f1029207640f381c30c4e35b41f647f186fe00340078569122a158446d896500b225c41ca876712522aa4199805700aa422c3c4842c8ad3003400788db12ca01644b883950ece24a455489350f6e0dfc0e2908f179e24ac41d8b3f061a255c4a780190a563a042b483791d1615c477587f12062030c646900b090e420c1a0456980b225c4006800f029a229446d8965072a1d9c4948aa9126a1edc1bf81c5085e423c84989330f7224ac41d86df12ba0c341a58957129e01540128023003203b407c8371029215a40ec81e70386361431383ed151e0fd477b8e6e838b259436f895d061a0e5402a802500460ddc07681c50291423e4b286df12ba0c341ca8025004610dc6e58fbf08c603b4847437f80b20dfc2c75097888a0faa80dc4a9104320841204c3f880e30fc1a0469784961aca2b4c42f0ece24d43db893115aa24ac41d8b3f0696255c4a78057001e003430186050ad23bac4519031191a1a5c4be879520361d1439c817305460fca34bc94f00321a5c31e846d0f3d1a5e6da8696a063255c00c86231cde101c77bcc3706811fc64ab801906861fc43ce4969818602a21bfc96500b225c4007800d11b60e543b389291552424c5e786df061a255c4a7837f086e25a4002853701f20de42b785710c16129c84b87d492d31d9c49987b912622f74495883b12ae253c77b87bd12d22a3a77bc53f0fc63bdc0f18451019e0d0a77bc7e30a7e003c0068ec3019e0d0c20588df20d2228c302862a9d8710241a1818f0c5935b6216860520d2228a1bfc965001e003446d839516ca0dfa0e2c1d903ce071c0e181c496cb10240f1909086ff01644b88965061a0e543b3892915520ddc07c83750a7e424c49987b9179e255c4a7800f003200341bf840b080e237c83488a30a66181472a856b0f8e1f24251849f151e08dc3d1437f80b225c44b2830d072a1d9c4948aa906ee03e484989350f6e24c45ee892b10761b7c4ab894f06862d9422e414d92ca01644b886df12ba0c341ca8957129e003c006843107ee053448a837f0b1a236c3b39091125624c4494893503c6077c41d8bdd15521edc1a1837708ba025c5b2cdcb019e1f843f387d10f8225a601f8ef686ff0034007814d1ada24520a6c0590dbe25741bf814d12d20ef44c249698666015c02a83c1084a0fdc4b2843100b225c436f895d072a00940118767212224a40ec8aa9211605221bfc00f001a0dfc5ec898516ca211c5af896896cb01644b8837f17b226144b28431061a0e54007800d1c360ddc07c90230a560fdc4ab894f0032177467589411276251c455883d10f22c943db818b191a2af40fd83cd090e11f41568aae86ff003c006892b16be0dfc4b4c79716ca237a1bfc0590a7e163a02cc6df12ba25941ca800f001a42742c588db0ece24d43db805912d210c41fb8c1b03b23b0a02cc965001e003436f895d213a162c46d837f206225b41ca876712562cfc03e807f0666015c02a802900b2009c84d81cd039e05cc45185fb0b9214b42a4848b12f21e5484f842d0f0e1a0434186470d321d1a84fc34b00ae003c1f582a31e0a1e6284dc37f088e0dfc03e834b00ae003c1f983ed05460fd436f895d06fe0424818896d12ca0e54186800f001a42742c588db0ece24ac41d834301860d0474089350f6e24a4554893115aa34bc0d5861f0f2a075c393873903b222fc0e284651b66403484d509d8dbe25741bf810900aa0094011814903921602603c34b00ae0154007800d07da301c21641c592ca0e541a5800f001a117c60d83f5038942362c4855ca09b03b469f48818bba2fc23f8c4071cdd0dfe36f895d0fe200340078965061a0e541a5875f0c5e22042c5858911b625b43b3837f0a1922061a5875f005200942ae888112d9410e1f68f738f2e10b2440c00d001e1fc430a88a30b920dfc317800d001e25941868395110225045f8889d11be24ac603c79720b1)) (q (ReplayFast.packedGroup 6 0x157c3b1892b171611e403c901f0eba01ec79990210dd223343d288bb092222847f99006a04313cc26e5007801a236c3c590070ec63d4449987b91c9600dc01a88a11d9e10941988595033e0ec40a3501f8582413a80cc2c70611401e2ad8f5186a240644628b5190760e8c5a84f33801a01dc3c59007006e00ec4508797166a1e4446d8763125620ec80c855f0ab63d4480f8ff9084613cc7994f51801a10741ef841f1ea1407e006833112720ec42ca501987ea0c2c05c8351118a0e8c1a1500b8b0e380a803c5bf15ce3d3e0cc81769d9f00343c58ff906a212442af4e4b801a00dc01d858517c2180c60e88c09b130afc1504b8f87320c346c487649353192c39c86b4930b1e5c46d86ed171e24244d48984971f003401c8037169d26a600689a90f2e236c38788bb11422a7c376800d073a1d9449a87b712662e1c4958b3f17161c9c211817f007200ec015889f10ce25c445f8b070e5e08541b080b901b60384460891503ca30dc398812b01e23a824d4c79711b61c3c45d87150dda003418f890906422294185875d00ee01e403d802b113e219c2268431073a1d94495892917162aa45e78375130a1c9c706892f0f2a137445f86030c2a18c4397868d002e19742b5846b1a2d26161ce8fea92fb0ee41ae4979a07e21ba4b8c64b0d6925b6205878292c312342428aac8a4315c4285856e80b3003401c803706160c341878909151a2292014c21b06220d12011c0f5025500665c7854c801f3d3c586400d80b2008c832802300b200341d58960801b0034007852112fa261401480188107072c08b401991aa00340078019122a0794041495792822a52014cb7b211e416200cc0c9005225e44c2801912ae20ec495896c803326144b68019125525b6007800d00b2008c1d988db130a1d9a00cc0c9005225e459f883b12e20d1410d848b167e2e2c01489790a9a00646ee45218046261402c800f001a0ecc1d883ab11b62304462876312562cfc41d852112da03244b88345001a003c02c8023075623141d988db07622304290896d005225e44c28763125620ec0648957171618c410d89a9003219724d4c029204125c6064802912f21d644aec48b0a99255e203821d0691253e25387d38a6618142b54521801a003c0118059076223040f283b30a42236a36fc23501da0e421a5c0c90a5a392a02bc1130721009e23f86350cc1008e011901e804b03b43e9401990762cfc4ab894f003215342a787591cd613b47408c108047009401486bf00b20d2c02b8023004e420a012c00f001a26a4462802912f200944b686df12ba3b3c4b8848b0f2e237c20585dd191a22ac4a090768dbf003c00686de9a571774695500183be2ada695d0870eb23002605c0ed085e0e2a012c00d001e009480088c10dbf26a44629023081641b481786de804b003400788db001a003c01288c103ca14863b189330f72020e69585c70c5901564a68bf0804b00a44bc800f001a26a4462898500b20d2c0128023181625f4803858912e22f64495892916be2f3c02a814701da041c09c88a320d2237c2058c43119a192c805838904aa1484041500b97b224d43db898500b2008c013842f070e421422e41398a6618142b7405580b20d2c02a813903ce071c1c5500780aa00940119038981701540128023207200a44bc876312522f3c4988ad5125620ec318800f001a26a4462898512ae253c0128023003216244b884a71afa1a3c11a82e51816051c0768fbd1b1a15c4302860d0c1614dc45187d520d21e8c46f840b2061302e02c80550272079c0e3838e930b003c0068393130a245480388db1352302a803c393001e00344d488c52092400602a80250046163481c4ecf80b2162c7674985801e00341c9900b130a26a446283a112ba423c45f900100b201540128023089640641c39006a033015c01180272031400601489790c6201641a5838b071203b4085823512e214ac2539000a137177464649a9869626a2847c0590046009c7dd508b8a5615c2841c24d1b2a4066719826ea0170e4c1a58025004e0e8c1af89608a43136c3b3892b16be1df449e85c70dda16f429086e29f171cfc30c87949def1aac2c24e3385de0c22605c3a3118926066058a94805300a44c2805907661af480f47f196be21aa014c00f001a1fc446283a300511fc602c834b004a009c1d5835e805300340078ef7117e0d2c01280270ece24ac49888fb15aa00a41fa8361118a102c203840907ee237c7c589810c721ca4348800d001e22fc4c08639114a01644ab894f00aa00643478e330fe200240fb8e7d0da6304428284990fa2133c0d5859902f22ea23f8c05906ca1fc440f823e9c6701641a58057001e0b4c1518fd48fe3255c00c88290f8e3fa473e40298ece24d43db893115aa24ac41d800d001e3bdc45f865300b20d944a780290032009c80586ed0d0218bc32389810fe21bcc37a872911be1a3c34884a1094a40644528e33118a40c4825823f103e205c3cf822106260d02825c2e3210540c60fc81ef0681406649a87b71256215c02c836512ae0064818904b21164064555caab047d422e219908385ae1172825c23510ae20ec02c834b063607bc1e68c15085e2584821c3ab0711406602c836512ae253c00c823f103e4064412503180b20d944ab894f00320a1c16e823f103e20943e390198f3e) (ReplayFast.packedGroup 6 0x317665b8c5d0ab227542ee8cb298bb32cc6ad80eb1a8e24442c785950abe034c57689e51b0231744f44d5b80e601c403a86150b9a27726a3c0eb16ea27b2659c0eb13da32cc69dcd0d13d2191c6a34cb78c0601cc03880751a7618544ee85cd01d632da472c6ff11c934ee69d8bfd93c203ac4f684790c5e1bfc5fe4d3b80ea191c3248e091142025432389e90c8a27944ec860300e201d431090e101d627b4317898d010a255439486f10ec624ac4948b5f11f63e147c186cd095a0a1c55947b38de2356a075c05300ea03ac4f0864709be27a432289e5024a01cc03887b30c061e5c2de89f113ba31b66c085cd21b11ece07589e10c8a279432389e91a761ecc6c08911122e32b43dc8dc10c4a27642ee858713a926f63b8827681d7194c69d812500a603ac4e4849521ca27542af89bd01b2317632788a081d7194c69d862f01220234028833301d61dcc3278233183f1dc462e477393d2055463640eb80a6049469d865301d6307c4ea88e9169a122c3b989c50b16276464685dd0f651dce02981251a76194c0758c1f13aa122c475884311d22c745a6833300e601c403a80c90a9a1d64295852d13b2277425e849d0ee6192c8698155068d1dce3b989e90dde439a3b9c6531a7601cc028864f114208cc3b9825702222cd260fc4950abd03ae4748b4d11c22c2c19986531a7618bc02889bd0c96193c4f2823301d6161c4ec84a70d2608d43b940eb809e0ccc05c89d501d6122c2c58c1f0a9934ee092805321ba27542ac8d3b092943ae5658943152d34ee09290dd13aa156c317807300e201d402986450c8e19244f284b713d2137c4508729015a02ac2e1858313ba276429986051a7543a63f8845ea1bb43744f090e5a1ca439e31790d70f65439686e89e121c71bfc3d950e193a2437e0ba85c2a1bb191c4f4879713e219144f290db9b02177486cc90f16be34327efc48b0e963f7c32e50d78bba122c47250d5913a211c56450d380a219143258ae507ea014c20589f10e421e2a868c0b30ebd04762b190d10726023c046807300e201d429585dd1ce602e40a480ed023a15bc09c80b10c0616fc4ee4dd58eca24a4554892b10760c34048808f011a2e3c1a18215017209cc6ea8148a1a3023c04680712195433e25a86aca19b11e433d50cb82a2053c055811ca19311e45ea8778a18f17242de89dca18b037c2ad50c3848e09ca860c41b06420faa85fc6ef0d9542f63be894111562dec43c854b066e1d9a85dc29f0dd142c61af835b034642c285cc32106b642de20b841900c142d6191864921670d7c1ad867d0cfe068c27e90b1859e0182857c127121542b6196832f121142ae22290a98e821e52853c6bb16793e165858bcf1f0942963778bfea147192434050a18c2e05c42df509f8b0e1562733c5391ccd42761909002a11f092c35750858e12315a841c9cd0026004448446658042007c332506d92ca0c5c3d150698cae3f5a832c76515ba1e92808d0110b7d4166065900b177a1e72827c9c5002600444605049861a0e541ba500b83c6177c31350078e52285a3b9c091011a09cc3b9826ea00b194c67c83a703ca1d9449a87b718d331a422f4ff988be119416c8fe1860a2ada7a5c4671e9512ee23c855f017212ec0984fd38dda1d247dbc78b07ea1192006c00d1ff13d460068fb696cf00345b34e7f801a4012725c00d1fa52dce0068b729c0700347f04d99801a39fa6c3c00d1b3101e60068078924b00344924077801a01da01bc00d006d24e6006893880f7003403d4039801a00e26bdc00d1c0500ee006803a925f00344974af9801a361a575c00d1af523e600688f8957700345754061801a018254fc00d1575228e0068a9e8ad3069c0cd83ee893f127c3cb88da893f003424f88a3007200ec3ae85690d6222fc45d86ed00f200d43b1892b17162c1c10a8af900b60c241394af9801a00e401d875d0ad21ac445f8763126234bc24f86ed11422a7c7f988cc8ad315a43b68af89c1713f424a4af9801a236c451849f0dda1d7401c803b0ec624c469786bf19361ad22b4c49f0ad2156427e8495114700342b4849f0eba00e401d807b0e1e1c6446684df1c96236c57c80171ea2156470586730b7a1ac445188bf0a661814724c7291c913d460068e4b11b6127c38d803900f200d43b8876d061209da725cf511c96382e006807b093e1c3c38c84df11422d9c2b48e030ab6065c2e18e0a9c9700342b4849f0e1e2334376875d007200ec3b189311a5e392c2af86730d6222fc7f9c7290e95392e006849f0ec624cc3dc876111422d9c06e8e4b0b293d460068569093e1c3c46688a116ce1d7401c80370076161400b876312622b546e088bf0d6219cc2af8559001a00dc01d85850ec203742ca4f338c663b3e28687628ad31e1424fc00d006e00ec24f85c70ad2236c3b189330f723b3c00b905b0b093b3e2b488db093e1d8c49987b90bda228c2e390788ad32be42b4801695f300348054569801a127c2f688a30c0a14cc2e3875d007200ec31288d517a22fdc57c88be893f1e5c006830b11b61e2c3b1892b10760fd44508b8b1ea2157c23c8079203e1d7403d8f3320421ba446687a511763b3c46283a3068224cc3dc8e4b002e228c299892910ee07d41a18bcf0056227c43381390c0a15ac7f98f231caa127c15485689fe700343c588db1ea2))) (q (q (ReplayFast.packedGroup 6 0x3ac4f6870b13aa01cc038807500a6228432784df218e326264bc5c913b90e7e08e89f1066a33e407589ed0e1627546388c5d00e601c403a8111016227342df839f13ba172464b4c718c06317419a89e101d627b4342870b13aa18bc03a876312562e2c58484b70afe3174342870b066a2784075807502aa165c3278bfd1141319e3a4846098cb0e9c6384c5d866a278407589ed0e162754317898d010a25544ec852b0ec624ac498892917162cfc5ee8ad5179e2c6c5848bff0916129c5fb82b7191a153434786930ae241bc0c782e520e92f7e05885be91c70acc22e48878dda1d243c583f508b91c2e19a8053092a1c2a3e7c39104c20e2a3e2c76315ba1982385c11d13e20cd467c855f13c215643e2864f1142034c4e280eb13da01d43b189330f7202ac2ca90f10e13180c60e46678bda04d219ac64713d219144f280eb13da0cd437e89d8866b19144f2864713d204744f883350e5201c4039807500a6137c38585c70e1216f44ee8d47122203ac4f685c913aa3314443907a866b1c2438585c71a8e21b407589ed0c8a279432488a10c8e27a408e89f10c5e024404686670cd61e2c3b183f512621ca456a868f0d22127411a826f1b821284252839313b20cd42c247098c8a1f3c38489d88f9f1c2c2e380eb13da19144f2864713d204744f8862f01220234039807100ea1f3c394861513ba17244ea8cc50eca24c456a8691046a221c3c5866f04e5221e317864513ca03ac4f6864713d21ca43b2893115aa1a4411a892b10761c2c2e38091011a09dc13982150ce2319c2af47cf8c061c2c2e38d4711aa21b407589ed0c8a279432488a10c8e27a408e89f10c5e0244046807300e201d4333866b0f161d8c1fa89310e522b5434786910c2a127411a89dd04de172425084a507262754315833517c23192385cd4711aa416c6a386450e16276446a8649114201d45fe8cfc8e171914384c64701d627b44f289e90dfb1d8c498859395aa370219ac095010a25540828111138a2734549843903ba117a08ec0eb13da1d8c4958b5f023907160ba83f0823b04742e3877711c5047607589ed1726071408e89d50ab2317419a90ed13c10cd607589ed00ea191425b857f0ec6356c4ec411d823a02e462e80eb13da01cc038807500a60cd432384df0b7a27745ef814c866b177408e80b901d627b419a8bdf0a950cd607589ed023a31742ee853f13c22dd44a0807300e201d4296877913ba1bdc2df89e921ca370a08ec1c501d627b43ae862f0ab627542ee811d138a0cd41c983a513920d741af83f5042a08bc4f0877d21ca25044f48d550dee197a19ac1c50ab627542ee80eb13da1d9c4958b5f1a75047604781c50ab627542ee80eb13da02340a88149072604743b3892b16be2284324864f110e278208ec1c501d627b4082810313b23e9408e41c598ba03ac4f6807300e201d402987090c8e192426f88a10b7a277438589d90b2627140e289d501a6329481241c5938a14cc32488a1012a191c4f480eb13da19144f2808512aa174c19a8ca50ece39cc4958b3f16be3e1c646837f0ef213ac3e7833b0dfa0712652c08f011a0e4c0a3810319490cd62e980eb13da18bc039807100ea02e4068814d1ce63bc445390bd066a21da2c9c70b0e12192445080eb13da1d7408f90d307260e944e4822f06be03642c950d38e121c2c4ec80eb13da40963b38d5b92622b5432289e50c8e37044f4470b80e201cc03a8c5d00a61c2432384df0b7a277407589ed0c8a1924450805105461d745fe89c51ab61d9c385892b13aa2d7c25b85cd0b0a1df405580b107ea157c1f8867113a20d846758ef09ab71924450864501d627b403a839f139a044449b470b8a5a174c07589ed0eba1d9c739892b017203245af89c906fe0fd4673470998ba03ac4f6807300e201d44f08d5b0c96193c4f288a10ec602544958b3f1076434c1c990d91de21c244ea870b13b22ff44e280c9029a277456689d1061e10041a14bfd820a24da385c0eb13da1d8c4958b3f10762d7c3858bfd019626340428955204a25848705025971618bc8734bfd8a562634042895500521e742a685e70bca4092384c07500e601c486c8ef11ab6193c5fe80eb13da278432589e50ec624ac5af90d307261c2c4988ad51076228404a8c5d0c5e157c05c80ad015600a42df89dd21e22764299889d061e274487787090bae1de2878c64b126d43be5af875d0c5e14cc44e830d139a43bc3498235151943be4c6808512aa12b45598413182143b631790eca1b3278407589ed1ab61d8c4958b3f1716193c450862f21b243942af90ed88f2439e37f865ca1cb193c45089e10c9627944ea80eb13da1d8c4958b3f21b22d7c62e87770eba01cc0388051009e01d4870821506c20fd42158acd06fe2772870c0eb13da1d8c4958b8b16f1434e4f080eb13da192c4f2876312562cfc5c5864f11421d7486990d906be437610a8b78a1b33174039807100ea02e405680d90b7e27540a689dca1a72784327807300e2014403a8ef104661bfc07589ed0c9627943b1893115aa24ac5af8b8b0c9e228404a8c5d0c5e2634048808d010a01cc038895500ea1de463e865d043a086c23c84e904de08d43498467156630442f385d913aa27742af8f83815a16fa6adc9e101d627b431789e902aa1bdc63e4cb78ec627b2659c0d30b29) (ReplayFast.packedGroup 6 0x4943b9855909751dce048808d183d12ee86b89d4820331e41d381e113ca1d8c49a87b712662e1c4988ad50ca633e431887730202079443190e10d1e08d425d86ed0f160fd420d845f13a210bc21889cd063e410a25dc1e113ca18c425d865c90c71dcc0f089e50ec624d43db8933170e24c456a87610ca633e43188091011a07947e98b070cba085425d88630d2504063b189350f6e194c67c807300e201d4778810115ca07947e94ae58ee607844f2876312662e1c4988ad50ca633e43188b070cba085457286930977079425d4ae583c21d843298091011a218e11a8cfa82031d8c4988d2f0e9607844f28763126234bc73c8ad50c621a3c87089350f6e24cc3dc8b87125620ec3298cf9131a02144aa86ed0e061e2c1fa8fb920620794315904b1bfe142c0df8fc10faa3fec0e087ef06e204023b9c1e113ca1d8c4988d2f0ee61c9c73c8ad50c621a3c87089d5126a1edc49987b90ca633e4042895510c61bb4381878b07ea0794315904b200a3f0455cc5df0c59218e0f089e50c622ffc4ea477393aa1dcc43189c8920f03ac03980510f161b9420d89a50541218e0f089e50ec2194c67c863101d60244046807300a21afc8528bff161227a437682150dca1e2c20d8eaf04e51dce4ea81e113ca1d8c495883b167e18c44c6808512aa03240148bff0916350c380870318710b8e6ee854884870c341bc41e18ca62b94075805100a607844f681e50d762fac4e6839b21c6090c4f8872505c627a4319885f13aa3b1c4ec80f510c61ab4393874b122235543fb87731fe204aa431c0750969217e24585dd11c90b8e075807300a201d402987390dca1b8c35786ad048e3abc25a88a109ba05d455c424398f20786454865315ca07941d3876b126624d43dc87b70c56180c0f086ed0dde27a439c8795085e31a20f0c1e5074e1dac49987b90c56180c31689350f6e24a455489311a5e22a43bb81e1131a02143a58753073e1c9c18183050f2a10bc22f81910486273470d837b20921054078885e848707941d3876b12661ee43158603115224c4697874b0e4e1e542178753060624d43db8bdd0ca603ac0288053049a1ad424e900520de241c39041e1846a03ac17186b5093a090c4e6839b0d0a02144aa886311aa244487289ed0eca24ac4988b8b10762f7425e848920ea27a43778c851fd61d4c87e82af05ca090440f88170f8e247410f81e11d8541d611a80eb05c61ad43298ae500ea014c87386ed0dc61b9425a84dd0c2a41d42df50fd8c6e07bc32f50fb931a021485750e78486273443188d5122243944f6823501d60b8c35a849d07361d944988bdd1fd60b9443684bd0912241a857d0af0e6d241e3a986c10d0a02144aa81e5060a18ac3168603073e1e5439b842f120e439c22f50e585c608d407590d98d761aba431c23501d60b8c3578243139a0e6c5bd87650d7627b2171c243139a0e6c11a865301d601d4393873913d218cc377874b122235545bd90a50eca27544f686bb1d8e12d43584243a1ca2ca403a807300e243ec77883a706ca08d4342898d010a25540f2876b125624c44998935107634bc5ee8b870f721edc87e839101da070486c82e30486207c4128b2710c618ac0df843f00de3054287850b186e12f47b287c6a1b33c9486c50fd885e110c79289d0a1f70e9c11a8b4f075603b41c4842f0eca07944998935170e1edc095845f21f302e41fa835ca1ef1bbc3a650f58c661bbc879c21518f943c641c8340a1df13b431650ed87620e2a873c1910f8d43965f589eca1b343644e850e18c621a42695c3a11a5543660758bb0a1a70c7c7e550c78dee18cc621865f07ea08541ad50bd8e06304242fc85f151d33762058cdd152941ee0758d40a0eb01c40279075002a0a7c0bb507580e601444508175054140961818a8f1cde18b27f0c7b90c553e9635d86ac9d8f04940298495213d370e057875e9a9f03ac6a74d5b81720d0c06f89c89a8f102c18683429a7703ac3af4d09894e368267ec52b1a45179e20785e70ef917962f284870a91325e047808d009e05440a780ab01d132061818fe098e31c1c182874c98bb03b40a4493d881a1c1c49e4c498a1e3b1a576c22906c12a1623c8bd48e172fc4024814c873f143c3a543358d722a1208ec41b189103ae07589ed0e16275419a89e1023a0e7c4f2864b13d218bc3778bff11d22b2c5c587b91262243c315876b02ab116c3a9411d82aa014c03a839f13ca192c26f89e915da1c2c4ea811d13e20cd467c89e101d627b403980710c0616f44ee860513b2160408289c5074e2ff6245906482ab0e7c4f2864b066a27840aa89e901d627b43178c80873f03ac4f68c710ec624cc3dc839f183a27121cfc39f01d627b419a89e10e1627543b1892b17162f6c32788a118e23174342807300e201d45fe8615192e32d21cfc39f18ba0cd44f080eb13da1a1438589d5023a27c467c862f00e601c403a8763125624a45c58aa9096e2ffc2c186ed01da1e2c1fa8cfd021627346848ef107321afc6ea4d09823a27c407589ed0836274418a84311a1133f607589ed0e1627546388c5d00e601c403a89c51932172430a89dc978b0d7c0558aea97730e9456d80c917710e7e62e8581073e18bc07589ed18ba15fc24e876312622b543478581020a22843278bc4873f27141cf89c5023a27c419a8cf918e2)) (q (ReplayFast.packedGroup 6 0x1d8c4988bdd098624ac41d86fd13d2099c12e8675042a04a44e68135182a274209ac32708860e22094c07500e601c4778876312661ee4495883b0ec22e3c18683f5068a04a420589f0825304044f08f050b8e04d42f6862d03c204a44e24b1f863e042c1d6838c869f04044f0834f120f1af44f648a98e623c0a1a7cb75069d218604889f0869f21843768563108a04044f080eb11521e2c340821507ea03ac039807100a2013c03a875f069e3bc42128b8f17622732430c91101221d2c4f8810113c21c9c2b1884501d6014402786b913ca1ca44f4870f0dca3c1448384250f030f743af41e182022784075867b0d02099c2c78c96812334ec04881e113d90e1603a807300e20e8c77841e183c227542ee8c0881d3100481e4091861607844ea85dd00e601c403a8091015e0cbc05983250656274477889cd08021e044a0883d01d227140648397068503a6047808d202902460f0804f18b203a403a807300e23164778810113c21af418581e113aa102c54a8941107a02441c983bd210e2712048c30b0122023c046827904ee08541a3834101920e544e289cd070a051a0f0c10113c207844f68861196e271403a807300e2316477886bd01d60244046875f1a9e27341cb8cd91142095c197827313a208545868b1f1529336608089e101220234112820b04e5301660288b4996f04044f08ca58d7a1c7a62cc10113c21af4048808d1841078662c807500e601c483d81e098b304044f08c59044a22840698ca5196d316603a807300e241ec7788091011a316405c80d3114233641378245139a0c341cc8767125620ec8204cd987260ec44e6876508160c34495883b1ab5316662c8393196d316643089e5011e02340a8858913b21d8c253892b12622d7c5ee8c590979335e06f8cd5876e0d7a630c0df0b29218608089e10d721ddc075807300e2014403a805310c209344e68c61096a1ab439c87231fca19f47788215061a0e5466e4c6198c222840758563108a335c66a89ec99af370c6b34cd590c209344e68cd9196f1d9c4958b5f01d62a546a2486198c2228408089e10d721ddc0758091011a014403a805304ee1abc35883930e72127425a87230ac619ec422847910c227b46a5876a90c31e344304c618202278435c8091011a08948614c21845e30825edc4010ef521866b380ab16091c7e2c6904483c307844e244bb84161d7a080c71f1282355425d8c610f2e27c45ed8861024a04044e283bd0eea1aec4f286311f5d1c7e03a807300e204044e284bb18c2335c38f8ef098c312ec3cb89f117b6218408089c513aa31841dd87750d76279463cc63121ad318625d879713e22f6c08089c5077a325a5edc4bb020227142c6858b13aa27642ee89c98a563572430d0e309751c7e3cb8a9713e112ee25d8d4f139912ee3cc89ed073a12ec3b18929155224ac5c58bdb13a2218411a871f06ea41241858c611392085420d835a8e3f2f6c4e884bb0f3210bc38f89c908360c8463c835a8e3f1e64430823513da0e7425d876312522aa44988d2f125620ec3298cf902022714047808d061a0de4076814701720d0c1fa844f0e3e1e2a430cbdb13a212ec4f6876312562e2c3298091011a01cc038805100ea09bc10a8c6110c210bc63c8ef10466246c5c7832d1b8d31e610a89ed0f321d8c4958b8b0ca633e4039805108360c8411190c10f160a8c3768b0719a931863cc865319f21d5c186865f023a272260fc41b0f1521860468091097609bc10a8bdb13a21e644f6839d0ec624a4554892b10762cfc5c5865319f204044e2808f06ee03b40a380b9068a272420d80df10c12f6e3cc89ed073a12ec3b18929155224ac41d8b3f1716194c67c8101138a0244047808d08620c541ba8377046a03b41378147042a02e460a89c901be0d64430c78b13aa1bb42b044bb93da1d8c49a87b712522aa4495883b02022714048808d00e601c403a839310c227445ed89cd062a10c41ba8377046a0edc7788c1507ee306c10a821b0686412c0f18273012e12ec0808653019e1f8435f881d0d0a09025edc10107622712430c101138a21841d889cc90c304044e28bdb076e272220ac86108292f6e1c989ed0ec624ac41d830d17b6275474084ba895712ac34744bb92622f744958b3f1716040404289550916131425d8f75007d2f6e3cc830d072627b43b18929155224c45ee8d2f125620ec5c5865319f204044e2898d010a307c1fa8b8f1ab6156c5ed858913b2424c8068c610cb612f426284a318d3365c01f4c1f8f320c341c989ed0ec624a455489311a5e24ac5c5865319f204044e2805100a61e2c376872120e6318460f823504c241246ea844f0ea53186360879912522aa44988bdd1a5e24ac5c5865319f204044e2858902822764849874b0abe11e432e8f0d0c6243ea61cc32d093d307e329879919f21e2c028879900a6194c39086ed19f203ac2ac855b08f2197431889e50e72380c35a4beb81be157a572c0df06c126060768b3485c72cfc5c582e290c709141c447738862318225dc101131a25545ff85610c6e18d401f80c31ba104060808acb126212ec3cb8cb689770404565894300e601c403a89f10dfe12ec54b8ef0897703ac3af81e506420c7c4e889cd07fa0e6c21890e90ef5078677883a5130104060f089e50c6204044f886ff0cba11e45bc82150f32) (ReplayFast.packedGroup 6 0x18254fc04f153d228e02788a2a25f14ac286512d8a5e14c4549512b843a2c1c15c8340a253013c0488011002600ec35942e186060b843a75127809e17bc2f58060a24b037c891c1a10ab5448618783a30a1b14343b241578f92055c3ea511f859608ca88ec3b11ca5446e1d08fb8a233192446d5117859a0d82771c04f1dc5359602786190c36359288ac04f222a187c30e8010a22b013c30f861d1dc5444e27e84ff0abd42ce027822f216544463ab8378830b0e740c28764a16f013c85b510f834e10aa167c2cf059a0d8a886c04f11461b92885c04f083e10741ed806111f213642e04cc5809e0e343588cc50d5d44263bb8798a20f146c882c5c5166a16f4881c19b1ba944063b18a2aa1ff160487dc0ab0229439e22283eb05ee1e527b5cf6b0ae143962f585c2a1c7013c008898485431ba437182f70541435e027801300222292852c6e3214a1b9a861c431217f0e7468b50bb8fc61fb2852c64f210f0bd4150507b834a0d7269bc4a71b8234dc2b941598a2e1372054c7c70f3e03040ac80a8a0eb04441c84e11844a3842836c32f065a2312822c7450f2937560e58dd4a0871bc450b501f83aa407a81ac3fd1415407e0e685bea02b28641ce8a08a01b18cc286481d903a2052803c23b043d40162068ffb860a1172794cc110f921f4440c891d20e5061649a87b712522aa4495885716be0ff418a8b6d20fa3e0470d83cf079a13b40c286f11822412c0fb8f289eff16c42d581b91efd3fc613d82d0821f043c03b4fd589163f4e47287551ab93f1630d8ef09f8709ec3664f75848e09d2786c5dd08ae250c69786f70e952f2624584a717913c0e2958bec9d93282c18a8a089d8f13d426f4eb3872a313a757c52b1d13405c3bc4e6583a21132707c5c50b7a066c0bb4e0380b618026eec6ff1469375605881769ba328244f98a0b1b8f0e6c2188ef29b872fc45094dbb891612f26ccc04f00223d426c4c6310cb9356e8038a148a4b0a641f544f989e217142de819b09f21802278c51309e214926a7cec9199135160f290351801350612483889a7703241d08c529a37068c2164cff8a5632743ad84af095a213c68b4cfb8a56129c2458f6b17ed33e61ca830d01ea03240f28ac9101a04aa66ec04f0026004446f4cd99d56281a663c2ef04ed33160e88aee996f0bec0484c8393c227d2622c9e113f5024602780909833013c30f80130022420c01c803707212b6e6ec877893db0e9456d49b9861a27b24a8c6b71d65222e36089b8872f0e5c44546fb8df6346a2fec32b12a117e62fc805d0bf92e863ab906c96531bfc6cf4961803e25824f8c0331ff527b61cb8c8293131d744c449e992f639924f2c633217d27861d0908693b318cc85249d58c9a383a4e8c64f217527361938fd4931b0bcc75749558a2e12da483c66d1c152286107901e90c3080c6c4466781623f121c2c64b1f8504a60278013002222fa041c0b1010504960278011002624ba080c24d14d903ae0278ba08123004c6cc408d95ce1fe203ac60d03763a2a039c4790d0501c62058053872a331a028c32d0ebd013e046805309260234094805113da1e5c4f8804f13d202444f28075096e11e4075807300e21d7c6a0830b16523bc44e6840b0202049469489d8824b03ac3af812500ea014c2c38d670afe02bc30a88a10f1a2622080c39502022784075888510760d0410a80858d7a19f2028c129009e27a404889e5011a11e408080eb131a0214039807100ea01440f68d3b06163064594820f065a3bc44e686e513a20e8c53f872708620fdc4988929126a3fac5c78d2f17ba2aa43db82b70442403425e8e89102e1294547405181d61d7c45080950252013c4f4809113ca01d404684b708f203ac4c6808500e601c4028895500a60c2c60c8b29065e02cc77889cd13a20a841d18a7f08621ba43728931125224d426e87271a5e2f7456a8aa90f6e2cd480684bd1b663a247fd89d8812303ac03980510e721b943338ac4809f04a404889f10f2e27b402783850f1521160ef8c44809f03ac028804f0ebe306442241e18d7219f2094c08d08f204044f080eb0dda078433989e910c227b448389d50ec63314498812917ba1c9c39484bd1b7627924eac07513b212d44ea4caf9b82129c61949d581d61bf43b189e512621ab44e2cd2f1935241e04680530925211667f842481231bc40484667841e228419782a0870b211433389d50a56171c04684791a4504a63768fea811f02ec1a2408d8202278465b89e516860e1465b89e501d604044f081290cf6241c4f686ed0cfe0854422808f011a01cc03880751de21d8c4958931107634bc3a587270d5e0804450875f1756096418580b3015e27340a3855f0732271465789d4996f03ac08089e1025219ec48389ed03c227a43768c978e5230c2430c05100a62182483c05100a603ac08089e10252241a62cc58b07761dd21c2c12901d604044f0838500a2014c483c67b10c307843cb8722870b03ac08089e1025219ec1c289e513da1bb42b180eb00ea1d8c4988d2f0e961c9c8674385825204044f080eb0cf61bb40f089e9069f1ca466d8dc0825304044f089070202278435c834f13b204044f080eb13ca04a45528b0b1b8227a434081e182022784376870f10c104a608089e1045e0e141a789d913ca129c03a807300e204044f0822f1de2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49de1d5923aa4eb366c6c0527394e6295c6e08a6ea4e32f9c17e526f875a48ea936c1d1039a01dc19580b69f3710046758f9b079949ae2f68798a4d302dc03b526796da28d2932ccdd1aca004c00888cd11761bdc931cb931361498631786b51ac1497e17e925d89f6125292dc329065601ea91fca4319fa299a917c8e915962d3449887631492323452a4793862a44ba1f1c19b039a05da17ed23f05fa48bc334925b0f261b941f1875ea4b716fc1f287f8a4b342dc1b04df98dfe3f8a17ed01f247e48bc33482fd0f2248542df8df902ee016c843878f0dc937e66fc8010a4af004428c90dea4ab2b3491e85bca4a7034c2ad52518efa17746ed8a46a49f16142bf858b0ccd49362798492a4671604919857e926f366449b524b9476286418783cea493129c29586390e5234e266cccd91435491e18f8bc507190006000895aa48b1bc451c523f8f2248fa651c30f1945490e50a8a1721b62832591cb2312cd4906040844ca47f48bc33482fd0ebe16fc2de80b5247b01ec704523b863e0d7a91cd20b0ab548de3099235802235ea919c111007548c60588116a45f1e44914522d944a29945318a4f1a6e27fa915c3b706b948a67bc85bca44f0e8c1ca8a2aa44b06643c5520b815a482a910c65d1f262b2c91092028d4329a43508a72a44726443bd51ed80ba017c21542fd85fa47b480f84450025487619691e685fb47b480f801305ea0bf490e86490dca38243c885bca43f29cc5378a57140e28b469bc0f51a6d15de2bb84b4a43b487490f5221928641f290fc07d002a125402e8177202148664c8921914d148763279214a43711142238012a4331bbc5395217a2a21d9290ac2fd05ea1b92909c44b0892004a905c19702ed47b68f6808100fe18642de84d5092a1924905875ea4233704476c8ed1b01483e50a8a0f1b82285a906c4bb0d69482e194844c803300643b152098c721a42903ca37142a3c945005205948e18e45225203946214ac51752018bba290a8ffc6190b8147f61dc8994a3f719745328a4f1b82298a8fcc3b906b547de6bb8a029ac33584532863914c547d64f089fea3e70d6c1b083b701c947c631987c4a3df293c3d28a52a3db18648f687990d7a18642de84d5092947b68f684d5227147b62e091eb87b61e2a8f4c6bf23cf19343af51e59452360451351e39432282450b8a13073a41928f0c41f00c1477e1c98399071a420a8eeca9306e9476e48a89ed209d476687091d796721d9221ec32f07e510ee21d843d151d4756322858323a73ec42c04d4f8c72353a6b6c3211ad940468088e090b8547462af80b916a53dd61118f74a39f0c7443b51cd8e721e528e0d1c10ebd472e3ae835ea31319141239188a393191435c86aca38f191435c91c5844a2c0a8e1c47916854706192832300752a166978bdd0e962a1425e51bf8b1243128dec589236e037c2ad84fb15f200348ddc22b06c546e62bf8581096604246cc4c7f83c6079463f48658f7a00fa21fc865087d46de06f908c966f2cdc3a951b58b8e221a89ac645226938de0ad8e36a36706640bd51b18c3e46c28b5c6b522d62cd28d8c61d012146be06e91ad8f0e06a28d5c32b0652127a7adc5c71eb546a66fb861f0c3a1e443c6918d18321d74092518d8c3e18748d48255231a1d74194803b0d69463612a8391231a15f44ea51a98656004412a90749bef37dc00a9181235211242259178a353460419587950d5641d26fbcdf70f2a46446c9803b0b09469e01c83909bef1124225878f1bee01ec7a89174a34b250c54a51a39f360f3a8d0c32900ed201e41e8806a33f1724600519d84920e428cdc55d12b2038a8ccc249071d465e2af81370ab1464e1d89192a31f460430f918ea32b112c0868390a327112c083838ea323044c8b1518fa3021874008518d872241d401b40578896015a8c5c40b08bd0cd63228334a3131ae435851878962130a8c2c11122d5460e26385aaa30304442c2517f90321f228bec61f02263bda8bdc31f075636528bcc4b3002200ea6fbc2530c9a004c3a18df6a2ef00440098016a2eb44a4092869b0b093a9e2e38ea696bb0ff47798b5d10d545ce56e89d8a2e309dc13a82c5061145be39f8794a2db0c7c1d58d40a2d7193401b516996be36e28b3c22906bd459612a84490711458e3a187451b3145860a3819503cd457e30e8584a2bb110c3ca481d83de0b74156881ca2b7082c1028272992714ac6498762a2b3174c2d851578a5a172473951558b7e16f40b684d900c12076120881d0441454e42488790c76345a5c8c45d17220d026f3c41d1bcd45461d3839d13e9453e1d38a029c9f17242458e4f20f11016224904488070f541e8831b063a10142018aae9c8b1abc72286b0830b10c40c2514d88620f3214dc29b0025452e0ec845ea29318843ca514788420d828a2c92b107630528a1c6390a19450625a86b4a27f18e4890513d87d644ee1f8844702f144e63c59137883e107403051358d721aba899c4c9156d44c637f8db891c70ae4471429385260faa858c3e7210d013e02790b0a173013c85c50b5809e42d2006c04f00193d460278f5096cf013c5b34e7f809e39fa725c04f1c952dce0278b729b0f013c6c34013809e004a008c04f00212be60278af891f3013c47c4b01809e2c0255dc04f15750106027804095df013c5774061809e) (ReplayFast.packedGroup 6 0x2b743b2408d9b6e4cdc999826522aa0a5c2df81730b7a136c566926505fa19a433b86e50e4e02341f582d1065a0c9c8368301060e24dc46d88bf11be242494d80170eca102c2538931125224d456a8bcf0f6e1a54684837108b94cde99b92650d7d4cee5388a751116299a99bc2650cd2014499b53398b7a16fc279816d00c14cde132925524ca404430a8175002e236c99788bea66b05cc1f9533384ca4554998c41d0f15499624d9264a6570cbc3af449b9be60bf424d87391b5612d27daca8f0a6e3ed2932c6b904ca36dc17e9331202205cc0ba84792572185430c84b524ca193400987452529499630c80792656127c93253318d72125a995c8db118a00e401b8079265622ea5e0d309178249ca995c8cd23be4192993cf610fa92d2e5a5896aa54f102c6ed522da5ae28826fcc29f07e536de13282fd06424cac6fc84fb0aae449c85b8db724b137e6993876d264e1aec993826526564cc417e92971ef2180c2ad80d9218a307c190930d0c321d7c953922d1176237c45f88c1002e24242538e13116a2e2c6fc522d983e0c844e8821107d6487c90c83f5245a3f8c565894324454cc61909318a6572f9c995532f8dfa2332996c30904dd4cae9958496988717745234a8b96be488a445c88b1516310a5c9c8db00f201ec03b8b92a6571af49935329948a29ac98987b2a5e3129c7b552a796de0ebc97892a6a64f099460f8798a64b4b745155323a556156a990c25507114c6e95590111c1201fc90553198cd21d7a132c26526364c647bc849509f64aac3b6855a9a6f28dc51889f7143a34dc51c531f8862289a98ec01100260cc298dc49726331af41324b41947a28dc5178b4114614c5e45688ab17ba25049879308a62b4c4c52252d1a5a2295a989c5dd14dd099613287990bda2f9a988cb5f261f1df41fe8bf114154c369458dab2617147c25b530994de34a452b530787fa102c50553058efa1de43788d78830b01dc0c251aba3561d7a981c0911b320e3a980c0b902554bfe0588036a5fb2c7448b52fb947a177451752f183a64bc297cc1cb0b094bc60e585c0a5df06a40304195832a3522970c0dd0ab54b3e18f83ab06b51f060cc8d4884cb099433487990f161f04970901103324b3a3e0c2650f321e2c1fa86770cd20bf423c8a9d25e2186c30a878d096a1d7c95786e30dca126c18584f304f60af416088a1001a01844c6807902fe025419584930a7e4bb408f87c1147629b452a8a2b094e10c425e92e7a5ce0f323e0d29b0ed624c45ee87c1019e2d4c9778a0e8f8324c45ee87e70f824bde01f84c4a5eb0f4c1e681b702c54bc654e86c104ca1e643c583f50cd2194c17e84790b7e47342de8153033213cc6ea8061001a0aa495e82c1252644340d581710e4e01dc3af81ed0616439425b8b3525e228ec5368a551456129c21884bd110a215c92552f1a5361dac4948aa912622f746978f8f25aa4bc4518896f14a2283c2188eb325e72d4c25e8375012e12942508a92a5e324c45ee92f11a5228da978c92b126220ec42b8bdd25aa0e7497783410442205441392e4a5df34a450a52ed80820efc13752eb94a2323c50052e987964b9e592888285671d44159874aa5cb0f4c1e782df05152d06253909b168212f2971ca3125a233aa970c61b00fe38242de52df802205ac95e8060a5bb289c51486fd14414b6e00b88db117e352e3b184a71a950616771801321ae33748418867113e061296ccb2112bd4b5696a8a20a5af2fdc51352d59a52289a969ca4517ee28fa968c5dd147d4b3e6a4875ea59b45fc10f52cb8862287a964c019031e348a963c31514554a5609289d5125d09963cc929504ca3de478a52c581f227c28f4c64f0535099613286be853702ac01b426585361afc3cc929524520bf430c86151c12170c95584970f163d540cc85950f1a3524949849523d21d7c125805f1b060a941db82ff04ca472a961c6e305ee1ba25c9cb93257d4b063a08e18a57f004466e8129002622ec37f8d88a57b1d0414886e4a34305c403b50e58656468214dcdf30c960a6c7bc8495252e1b8c872805d0e7a073c949449b893647325f2ce8d00c1126e3258df30c361e344d486e505e6049214dc64b1be62f9424d842900be1ba478a829b05413d467a8923184920e241c883b124614aee3a2824b0d694ae63ca92b30b794ade115835aa56b489c8f152a3a4524044951855aa567146c70452b190ae0f2a957c64f05361b92956c64f052a1ba2955c5bd2546170a954d20b06c13b2652b8bf714dd35a66b48ec8a54f0e2c1c48037049e3662952d0111eaa4a8e0e7920aa54312b42b5529f822e0e2a94ec25507213d460088f5101220e4294dc39d244e282294cc56511394a5e7bc849509f616f294ac5ed17c9499630c861b24c94a4e0088176a4bf499c3be84571af10bf617e86bd24bd4a4617a82ef05a148fe917923f14861e94523523fa45e47bc91f8cfd0f4a29c2947c2970dd149c63af832f065a35ea74ace95149d49a63ae864f24d10bf617e926b24e14a3630c873f1be14a2e30a857ea4b30c8492c52898de228a2943c30f07a92d8e5b18762a50b1134941c75f134a0c9403b528194a6436c5285245a50249143bc528199d649fe6868a16a4fb0d841ad83ad01c949ee5248a3b14e229545368a190a56323431c830f1f2d49e60d281a706c1)) (q (ReplayFast.packedGroup 6 0x29aa335c75d0cd60d6aa0bd2d1262a370462154158c8e4fd296fd2af25be01e2645c6391915504e26d8920854f39ec34082a705a1249e26d8926a82312b456c50c3862a430aa07ca9f058210aa0a7d40f029e432c2248d98a81f071c0e8814ea81b1bfc83e540b8ef21df41fe8ddca813004400986ff1175501e53193151a6548a691493d8a80b28f45258a57145a14ac18a8876a80713fc2de5401888e4ce403b53ff833210aa9fec52b1f0d4fee27a85c4a7f316fc2af81cd24154f669ec85be854f192415353f78c8e48549fac6e510c21a029f9c32f25b54eae26d93aaa7e318345494ef987fa2d7c42b907d079a1bb477c534d885e4d329f7d38313c54fb600988baa7d71c9c8ae52db8b6e4b6a621cc4314e54f7e5278a2527be27fa9f4ca2d14ae4f7c50353e1a7c2294a9f3ca631486084c5275293948a3b6451f4c73a52631ca7dac83b061e0e8c1fb906b113a40c47da53e58c2a4f8e0e881cd266617129f0ca0314524f7e0f28022a7bb0fdc1d1830f23a14f6e2228d8700f14f5e00893d6a7b3482c2af4d5982ea35640e2534580b64d129ebd37b11bd4f561db815104d20d8a9e9ca5725a22db451853d191be4de49bd53cf888e486c0088914a79b041401b53cb87ea1df466e50b18f2242c42e253c995aa34bc39890e105ae1d329e3c701182200a41a28e6b0cb615327b4c7311ed22a3a9e2c0c312c14f0e1d08b8b167e20ec1718b0718023b2c4b093c18eb23a029dfc631160e258432e53bd85e6082412b53bb82ea01ea9dcc2cb058e09ba9dbc63118f94ed6451878aa7670e8c50a53b18f1648ac9d7c0db11454eb61158060a75724848aa53a9859e449a9d3c33d0cc14e964b28a92a7470e6461353a1833a067c1ae539f813a033a8e7ce6b239e2aca97ac005063607c497a539d85ea0fb29cdc30f10ed4e6626385c09f872bc47e1428f851e0faa9cbc52b143d39b65c5883b1cda22729cac01501c94cae64f932aa72723e42da85b72723107414b928f0eba0fc29c7c1e501994e361fb8ca308c2078c0b1538b87ee0e8c22e538994620c3c5075387811218b29c2c1531945218e1948862a707021c4eb84a7098530ae2a78549019630aa9c0c41704560c841ad537f80f6137a9becb6d146d4dee5b688a4a6f3177448a5377852e23e26c3c64f065a361a99cc32f267145568939154a6df02240458462a3c34dbc6f391e0a6eb00343c5536f87da0fac0b6936e9f6f171c7db537381da04aa9b8c4ed0cb94dbe14b8060a6db00cc0188692a6d723e48aa536989b2140265cc47919720232743c7c7082a3a1c547533f83c618b2863cb8b16be431a57ac8fb16be115c99f8af4a28b45145ec536781b2157a9b2d365046223e4782536585961c3c3238229001a13641505363862a328c75981b5013e2a4a725c22f0c8e392c3405361820600da9afc0db06c54d7631d868ea6b7002c41a4efb8f7e3bea7bbd34b224e3dda9acca0d0732287a9abcd1d117d4d5668e8908a68b03849a2535382d616fa9a8c401061e0f329a7c67301194d360a9924aa697449c2df5257a4ae2b329a4c4a714ad4d1e19683f305fe05cc00941c5865e07129a2d1270abd4aa6190817525522b329a1c22d224d4d0624e8cc8a67f171c99ec4c70b794ce60ba8acd1fda0fb42e29127034e13d43004ee380223b8a99bc52b1a2942b619390aca66725542c24c618ab231842af52bfa3024afa96dcfed224d380e02f8e02a57f49f42c252a98b8a13d485b929b97020fc417a82a2a4fb192401b4dbf9aaa2352046c08d1b7e2f9a932ca5314e233f45235255907a01c2809c22b06bd36fe04684fb092a1af46df42fda4b20c8415f82fc9db318c442a4dbfa4d602326dbca2f1a3e28da6d8c2c105fd0a4e17b829295c710745714c35863e49f25c9c58d218927462ee8a1e936b0eac1ae45259e9e4aa224dca1f186a27e21f4c43114690f7e50b8a471a76280a17ed0b707d50a4e17986b484cb291c5358a53042714ac5fb408d811a084c35e9296842702343cb82650526084c73a85c307be05b46db93191bf61252149c213011a09946db82fd0f160fa492a9339065a0a4a1f4c4791cea437c78a861907d20cb4292801287d3233446288df0de21af44da8acb2349084e13282fd04260fa42de8ae70f2a1b6c3af43e9811a1e5c17e826513a2084c1fa808d08f2126c85588bf11be1af445d86310dfe3b6432e4213811a09946db82fd0cd21e2c1098acd0b7e4554462803700ee00d401d88df02da0a5c1f5830b064e1614809876d0ede432c07188c10ab6278448a421385fa0994334808d1b6e42ac01c8079006a1af47bc85c304261d741f5891b052e1dbc996421387d21ba2046d33724ca099417e808d042636c45c988890b860f843c686e6972711e494d84f3226e27448558b929b63499410982fd04ca4cdc04689d108f236c4444878b21be2e4a6d8d337011a36c43c686e29b634cdc932821305fa099404689d108f216ec3c583ed065e2e4a4e8c9d10b7637e2444c75d0b762222334c32d1b61084e046933724ca099417e84790cd219dc109929b0b7637e46df4213842636fe30a90ab25b5084e196829f1b7e084a94dc5c307c21ba26fcc32d1bf142ae30d832f02ea425492b408da66e49941328db708f216f42df933309b60234566817321563b8c77883a3257e) (ReplayFast.packedGroup 6 0x16645568a131486523c1de91f4955b52447e58aad28ee28ba556c63128ea0ff437f8d6912d6274c4d18a0d143e2a5c1ca91a3128248847ed80e90132060423f8489155952460ca8fcb0b325204a485495a426524e00888baa9230ecca3e948fa91e25dc4d789df148628d45098a4f2402499c29584a7061e347c4a0860d115635445e888790f3a3e342b8863b1805523ea399471291b36a4517548b8b7e16f44aa924ea90b0be412b547989fe1c927e5cfcb0d7a0652942c64913410b3e11891cb059e1a027e5d479032a4a5ca4294791f9606541dc9297250a404c9a285eb224e1db45408041256e522603b807b00f231ca95bc32313321d7c10693b8a50b06544d283b9202601dc46f807b00f200e401a93d92812171c8938d0727721c9c95b87950eba4a12809d367064a03648099126a90f509c3ca4fcb832a1af47e554858eda15627e5c31f032a0ebca3c94810ebe521464f8651041a081c5878fcb2476112c06f8116a90b269494b876d0aba036414d8039161d51e60ca86bd28f1520e0cd8d48a423291c9088a3e9ffb3ff43475479a8f252060ca947f8eda30baa3cd47928fb29a452588a994ae14ac31889ef137e261c24584a719f64c24478860b0c1a22144418b8b16162c2432e8ed9056e22a2a3dd0db14c951e60ca8123145e28d4a3bc48b1681048e1dc94771486480452784a70a56499c4a08945115635445e887b90a96130c2b8862d017200f4076812303b2051c4ff53ed80224fb2a3bc3b91b5251caa3ac6ff20fa25046aa892ca8e728fca38c6ff18f136a637f84a720fa25044a18d551aa232b46978b7909862eb43a98215007a36a2a37c215017248eaa36cc8d00924df2881c587185d0f0e245835d06b602e410a83c29cf7080401c4c2f8b0215fc4aa825e81530c54318852b106e1d6c7c98ad5091a121434786911b6612bc11e8ad901522a3a33acc2f0ab906560ca879884bf16f488185c4832b065473d8a710d7e4d3c12f942728ae292481291070e8e32dc17b82f10cea23e43c48785045a0b42812ca6d0e5218e44f589bb130629545aa84a70a5623d46568d39163a1ee4488860d0c16130c3a88f21056631fc812425f832a39ec35f8a6d14e21ca49a789eb1376260c653825f14aa2d5425388ef11ea32b442b8b1d0f722444261874b0ea23c841598c7f0dda0c0c6c2862d0c56171c30685bf0f162a3c0a983f51cde492c6308a489807025c29583fd0efa2504455893b061e300c06588770c7a1e8c3cf88030f921fb40b18707234603f29ccc6ef0c620c3c9cc939b1a9e10cc21a88e1114e12bc4f88a8f0df639bc76553c3a7861fd469d51a1a34216faa34c4311d554e66187875b106e217447f8ca31916054c9cc546381964f12a2fc74d28bb2bc44864b5981f2030c5ac541f90b20f3a917d22f277d3abe2ee8eaea3470c541fe907d0862468a742ce8514a92ca6181873116514f5638d82270d01451e47c878504621a02617d20b0b891f0660a8a16854f28bc5058d3b13ed06563cc8e7b0d7e4d3c153942728ae1c9c8a385bf0b7a1e3c0a9920b0a361d1c65b82f10cea163c617945d045e507c3ae87c1032a1a049ea86ed22a23faaa0fd46319aa45443b5893115aa517c21892dc985f3d443b187c10f161bb461746758b7a25542df9333251637542cb813d0276066413786750f15451e3cc8e7b0d7e4d3c153942711f217c42f9871b045a1a043ae941f28d617140a9920b28d2451ca2e5469a4ee51a2a35c51b09bd51a60a98dd5252210bc3e7541fa20e507aa2dcb670f161a041658424a7cb352492d93e4854f0a9c3cc85bf1cf61afc12f945b0f2a054ca2e822f085e407c226920b28c6519e191832500f151965298ac91405518e66a836122a20fd43b5892b1262215c56a945f079e0c54992546183ca280aa2fca3714723704518545da84a4c942189290a8b7054ca248795241610bc9489459845e49da948c76316ea24c4a12885915aa328c90742a78f3239ec35f825f11f21c6c9a7822d0d021e543c4842f25220a9c180826b0cd61d8c5ba8931284a21b456a8383a716483a12fcdab04be16fc2de93330706375492093e580ba137a1c1cdab02220e0c919cadf006d097e3c4878511f236ac9a7822d0d024f94948875d0c924afc153923304d6097c2bd838ca8af17b49ec5455884250aaa29d04b1f69514669d89fea89f0e74514542f8e5229429f2c8f91b564f943c2942ea89b36443c5524180fe4902a25c4490f294f969f28daaa893112c3ca50f79426356c87b54479e0a16fc165819900c151167788c1521ad39ee3cc86bf269e1c3c3238e7b0d0223e41178f05288710940cc85bea88313642de482d88ba117c16a81ad105950fe3488a62a87b287c5048c0113e950ee9ba943989b21b8a9b8c4e926e150de5098631142950d6189912ea86710c48415431946a28dc5178a310c6244ba7f8c30f182a0fdc9c58215079a0c047f8542fa5221132a16c8f90f1250ae11592cea8530c0c74f4ea7875a045a5e1c30f16be215c9228ea71785509e03f807d0e8d509651b8a310dfa28e2a11c5c5255a46826fac73f1be9508647d8b5f283a4912883c51f220d50762e39315188616f4378941c962b02c458a85c509ea16faa0fc4b709be441273dc22d1cf550762638c8aa83718ec31e879f13e23bac2b554199a1a))) (q (q (ReplayFast.packedGroup 6 0x48860f283fd28424944469894311fe50743164eb7801e357c10a8eb69abf357c9875201a4821e528fac03900f245c26a4d285014e41ec88793630eba0c946a4805d00b6066c39191f50b79443e2df85c51c0613d4300910f0e4606941ae875d064a47d691e867aa0f701fca138ec78f2a06560e68c5082330ff40ca842f0f2a04647638ef320f63e2c3a09432a0f735a49289421128221ac41e8bef1ba13bce21889f49d8f029ca13816702e2191c73f8d6f00ed2176102867c823310bc3ca85bf0b8a13d4300851b0342314432387410ebe50cc0eb80b30231065642e8d6907fa0f3c0a9819490bb21744a385dd261d06566b483fd0b3216fc2e285c709ea1804987817f128224ec4a388ab164a1edc1e683cf1ba20654765852b10f250f431c863d072a40144164bbfa596287c4fc839b177d3abe323928298a316fc76385c4977f28fc50f89f91de625265c2877b862a0e6c62841238246292c3bd88a90772286a454ca3d28823aac21883b314591dee0918a69149622a409180a70eea292c5348949140e1dec0f28a6f0c624ee42e38e030916443c3168bbf11aa02e46aa8363042a2c22454c8a914dd2526537858b11511dee51e8a1b07ee0c3c52580a71d5603240f283a1085e10c41a18a2d108220ec5c3886b1a7604c423280ed007a0c041c5915b065624e2091c9490772252405387750ef6298c51a8eaf0b16048a757d20124ce25143dc8aeb8f5e27fa3bdc0a70eea1dec2c58aeb0bba3abc4e48a509d5f1774a3988f18a5623c2575c0a70eea162c522948d147d1dee3bd85dd15d6501c8178a009973171470184f5221e41ec3004aeb8c62217c3bdc949145e29144fc83fd0dfe1dec4a089471aaa1edc5bc8215188a0c7c967927715d647b406a860126d131169659221143d252665c91f51d5e51d4622894923e93abe1de8cb8929317741c983b31d5e282c6e887f112913abe6b485dd1d5e4d6e4f089f69d5f35a431883fd19d6250437f8879207a15144724c45877a4bf2457d1f5072617746228a35149e284c1fe830f115e0ef44ff4c45a3ea0ef43188c45141e1bfc75783b31ad131162ee840b0efa25044558d2b13ee0c3c62251f5945e290c5068a9707660ef44a392cb23ea27e265cccb9185e162c9ad92fd946e291450a92fd14014d6e65c8c2f0b164d6ca389475946a284c97e89fea6b732e42b18599145e25ac4d18a43141a0ff437f8631152e0c3ca3a894113f2355441e887907423ee45bc865d08d64d6a65cd47f1972298aa3fc599291d51de19e854aa7c74f8c49b5475814e254aa20c3bd140d4ee605387750b16522c9b4c31f0b7e4d8e3af80e523960d7411593fe81cb02b40cb80e495a70c2c3ac8ad306b94bf618789e0988b4c3c4a088790a563112910c39b1de53d6e318848b1eb506565188a3f1d5627ea053c1950f2e029a8fac7b71e4923c625388f0a28f284c3778a168cd7451c3c4866a9eb73e5c2a44da7a88200323d8d36926e9029e0ca86bd032a369c0538a6f146e298c37f8f5b142a0c3c5ed8943128a34bc3dc874b0e4e1e5491085c70f623f2e0aa862c9eb7029c53781951b4e298c37f8a372902294494b8f5b144e0c5483e84310eda2504540884914020e6c5644f5b9b4e065405383b9252e404c18f875f0eda22fc1068a810ab2266402093b9224d369e0ca86bd014e298ca408cb994a2291453793151391029e0ca86bd014d23b690788ed142d247e48f9048955b353c5394675a5fa130a053c19528fe3f2c0538a3d14d2295c50d8675145a0fdc5568ed911de23d4656883b163a244402993090cb61d2a556cfcb014e286c33a8a2d032a2ab451e830f072a0fdc2188a5714d227bc4df89870e4e1cbc3ca876d244249742ae80b9068620fc41c8bdd155247d49844675814e2ab452b8a3d1f96286c18784a714d218c44f7898707ee19d476c8ffd11de23d46568b8b10762c743dc891119724c24837874b0566196c63f83471eb618b233ac0a7155a1c9c394879514e61124225922119ba17ac26d85290972148a053c195155a3f2c0538977135e277c51a8a13149e129c1878675144a0fa41ca93631b4e21543aa94770eda51d2a3bc9411276454c3058f84a8eb28d49338bdb0b8e1bb40468558a6c70e541f48a35061e277c4d789770e4e1cbc3ca92210b8e499c69f8f45128237c62b291528ceb293c2538a130cea369c42a862f0ebe0ca419588ba9b4f28d44ef89af12ee23bc47a8cad16be2c743dc891124ce104c7c084bd09861d447b285c70f8e31fc18192291b0a06ac54746758e4e1ca43ca8a650892112c91085eb0a5212e46f89494814f0654556853f1f96166431886ff0cea35a46d38a3112de269c5078a2108021dec4a08d5510f2468c5bc865d08d6029c9adc21b26b5369e6b486ff1b4e287450583950f621c9c66d47b188161e543b692210b8e497483b855d0f622502910d01f245147d623f8d169b4f1bfc6d3907c9b5310c49b14da78ede369a33ac6ff0c6206545568675146241f44a089431aaa34bc65c8d810e96294c39387950eda1124225855d22ee482c5b4467587661bfc6d4867519b7336c76c46758e4e1ca43ca8a390eda112422590d7252e136c33a4da7928235545bc8215128634bc6568d510dfe18c43a984a709860c04349803d1b4d2ab60ca947f28fa52447e58d69032a) (ReplayFast.packedGroup 6 0x291c9028cc9156a12bca2953178196177c754531190c609142249170a5fb1834975c1df0c4d08e639882390d21203e1fb852b101e20fc41c884110762b2c56a8bcf169a21ac9df8b1b1c5241ac3818c110fa248be398904b0d21203e1fb830f0a560d0c55e821d04364f1440787010bb648ba407c3f718221f1c24c8ab3095a203c436906b101623d4349868f209649ee3978a8e9017225c405856b0c16134a407c4ad17a232b44078b1b09a5499e08c8a49143229542958a6d14e218e49cd88a724f63cbc933527b823228641878a4914e229b431c8e8511fa21641fb92eb24f608b447c94430f15499e2958a6d0c724e6c45388e113d626ec4c18a6724ce001476585c727314bae3768b67191617cc99e527b8232029c341847924f6171c2df934d2571499e53689eb1376299c37793be8e6b1cd411e9208a4430814198516787ee014a887c6470e1e4d9433e4b418c8e1c3c5a050b594c629146228a6aa0f7358444e4eb7845e3abe2de924d0cfe1a0c3ae8719009d39369758a269a9335243c581990849352627b87209a2f298c4ec8a6a988b1bbc7ef41198f2e046249ccf25170a0e5a091c7ff02c5046609181190ee230ba454ca4b1152286a091c9390232048c05387750b16352432392671d5e1d7c29391c1166924e66228119014e1dd42c580411a2e28f450d8a0707ee0c3c7558bef085e10c441f8795145a34bc393910712721d4483d8301196e09da68bc119014e31143ba858b25fa345c49c9421121e393486d8a389273048c08c86471e561d7c194893924b601e49f14e4da4860c3c4f091f69a2f046409180a7188a1dd42c5948b1ad2171c7268d1726b6490a68bcd6907fa4c3c4a08943128e20f469787b71a2e3742726c0a70c8e1d7c5818205066202d40598b6b1c3f12dc59a4d17a3ca0e541a180c923ed31165258a2f0232048c05387750b1627e4910948b188a171c988886a997308bc9674c558a6e315253ec2292169116e27d867a859f0e541cd89f28233029c0918119059e29bc22d8a7d1459116e52b84a7149614ac22d8a3c984310c40f280f507361dec4268849170e21b40978463007a0c046104a7d875e357c3238649221e237c056822f2395116e18a941d15590b3e08c8a3d14360c3c5258a570a5629bc09180a7059e129c556864716063cac11288de88a70fdc18781e501920e847558bef1d5210d4219884110761ee44358d8508ca2a3c1828e6e859f048c05381191496286c5378a3d061e295c29584a7155a191c16742e188620e541fb830f1d52347c065860b0c1a0b84436845d060a0c0c54787c7090e4c5c64642e191562124646847d1a2d0b3e52b8a3d1436129c516843107ee2c0c10a8053107e20e45428aa9280a1a2482441198246029c2cc8119146e291498a8a510a5651b49be84791282251445587b90f3a02e4312860b0c1a18b40f28a0105c20eec1678453063e357c1ae91670c8e10ac0cc910e88a7289c18a88790c5e29f2170ca5126fa25143dc862d03ca28044a088ab0f3a02e44a387b712762c944a18d2f28da11e42958a3713c626cc50a830f1d9632e41da8e4d0cf63adc376845308b63e6c9c682e11c3d39363ae8649117e040c1c580b7085e4e1265cca37142a0c3c9be894114a214ac5138879072a18bc75b4b418cf619f4926822d044a0a8208cc123014e04645a083af063e1dd42c88d5f0c8e41ec65c920b24de0d7411893fe9abf0c7c8594b41814e048c9b48e4d12ce273c97d8a311416129c86d8b41147211e424386470cf61bb44b68941128625146a88d2f0f72130c3a993510c59300e253852b261e357c4a0848708fa22ac5e8879d042615c40de8c029c9b048c08c93690bba4c3c4a08e4d0c5e191c94088ed0a560c3c43c4e4d8bba4c3c4a287b9128235444558943014e39343af83290656005a726c7ad1a5e1774295909b08f219ec3769406927f03f431e8e4c82330464091893f07764ee43ae864720f632e4905822f19a94ee605393b8a80f129c2f284c30ea618b49f79351860a31fa6f8c22f115619fc23c909a927f046405385911679046609180a71ad2046497d9203141628742058df10c8e2d0423c867f0cf60854376893f00a537c651c8bf10c72405a08cd3690246029c08c811f1be2191c2cc86c107fa177498789411276251c455883d10922c943db94071442283c1ca84311d96014c7418c411c36328c9a8823b1059501e2ee930f128222ac3d6852b213611e433f867b042a1bb4987894117a23e244a287b9128634bc41e8d69280e271c50486250862182c316815522a5501e1fe80531396501a6f8c3fd1ad24a0447692510a5625044a188ab17a232b443c8d2f16e23e24a0b863923ca279c2188df082334da408c8122a6d3048c9b480a72422507632393b9845e2c0a9b4ca3f0246029c9b493b92422191c50684a7145e2c0ca0e8941152a1bb433d924d28834b0c43086e8a83b085418783fd107a35441a384bd017211e433d82251cfe2454081832b02d602daa03c4a7261e3d144a089430c1618346a88a8509861cc463453b9814e164465d5369941a28fc2538a2f014e287c96583952422191c5c8c30f07fa2c0c10a8b0d172220fc41e8a8512821d2454a4df1872a0c3c9878f451a7e25043058df0997332e42df52678c8e32a2910d2210c8e1d7c194832b1229)) (q (ReplayFast.packedGroup 6 0xe2c17c844b01224a342898dcf0c49009650c8a4914aa260c4f589bb14ce2ab4515831f0a5629c439486ef1a7212bc25683ab004a0c7418d8ab30f461f844498cfb0bbe176c60884cf060a517c4f24cfba47e3bbc4f288fd120222ac3dc879d20164e3c31340258a5621ec41b889715aa3a2c0128ab4955b14ac18a887b106e507464e8b4d112e1ee45658ad5095e38a4745900b01f603e456c939921c21c0c3988b07043227c24e8d109117b046445e8a450c061e5c9898a6f19ea4df245ecaad117a0b8408c86030c32186c6cb87970232186c30c860319f618bc4e88cff195218e43aa8db719ba28b45398d5f140e0eec76488b9094e2f7425e847928ce392a6dbc3fd0bba1df44a08bd1042533fe9e98cff149527463188a4314d2277c4bb89d105a64fb26cbc95f138e283c5068ef105a627443cb8a1a93a318f43aa83fd0bba1df44a0894511562f443dc879d1d1615ac97e809713e122f617088bd148a28dc08c860314a22744a3648bd917a2ab608c860314621e5c97d8db6917b0b8455687971179357e6478ca10ef522f608c861b0c32180c45e8d5f14362efc66e4d5f8232180c30c861b117a357c5078bbf22ed357e08c860313a317742958b6d128225144558bd110f21ee45b8909b0f3a3e247a5831d0636402c3138ab303ca1f8406648bd93a2295c4f789bf19ba28b429582d31d9222e445e8bd1094e2f7442788d51a72130c315877b0e5e00fc0ef8d9693a333ec2958d5f062a274468f4d5f894e3272556c2e1141a51c408c861b0c324f4c5568a4319ff4844323874119fe0ebc35e8d5e99ff191c51f92cb143e0c5435e822f1df219fc25388851bad2ab608c861b0c324f4c5568bbf889245b2556ca3f177e0edca46480f93ca1be426742e185c229b4556863914e218c4533862f14760c3c5248a550a5626ec4f58983101e180c1fb86190c3635943a082d3202e1c3c95788db012a3cac5159227086233fc4348839187e1e6c02950179476405c53a4cff95522f3c84990490ad608ec4f84aad85c2203c6b28603149229545368a3b155a14ac187887b112e3a2c07689eb130626ec2298a050f222b061d89198955b0c3c4dd89eb130628ac913843119fd22be5f789fe85c3203c457879705c229143018a6f26263d1451b48a98e1e3ad443086e485c31e5c560861b0c32180c17092e314610b8667d86310eae1d541999017115229a455682e0a02f17747a249b987ee26e2560c6310eaa18bc3018a4328e228fc96984a7116a22e45af8bdd152a12f43768479158122be4578a51146e2914295901728db1e5c53753d3802251b267dd2d119ea4f4a457c80f115e33eca3ac797147933ee4079475115e180c30c861b28fe33ec3cb8a56a7a31ca46224cfb8a560c3c67d9491076a1e5c5564f118e1e4fda556ccdd1d92112425388b51e222ab45af86471e564f42a48c79705c30fdc295830f0666261c4f789bf145a0e5476482e1116a22e441d8bdd0686151c9844cfb8f2e33ec534547f901e22bca3a879728fd523e1d089f4a8ff261c4f78a57137e114c5035475915e51c63cb8a4aa8db004c48a4e3b872a014c1a1821b1c75243639486ef0e963e1448654218e52291a457c8af14621ddc971d2fb0c0636da5c8cecb277d22be3bb8603115e50849688cf525c522be1998599147e48444578647094e1d7c5c88f2b065224525c8d2cb143e0e5435e8b90915f22bca4754538c56334483e544387660e3aa10c52b202d507629a84ad1939506e121868b0ae1505e47f8836868f30443e48ab31032030c1108346980710d4651480f823229b4407863914e218c451d89bb13d6260c52a8a49014e0ccc2cc93ff0bba300aa03c0cb0bbe152aa02ce2911e21f1c73792678196152a478c703043a2c1a407c11914aa29242958a3b202e04645368a5514760ccc2538599149214ac4dd89eb1306029c53a92670d824ffc2458dbb11e222145c58b3f16121534061818f067e203a9ffca751682299a9f2c7552835477e6cc91dea54b17b495252378c2e48da63fc08918fd4636224918ca7231c5c9c853c7a1ca4f928dec3b723794566296915892d30c4c4b451958656465283ac32b20e947761bb80fb01f24772794c6651e513ed60188fb49d871c0c9e34e87a6de3a1a5bfc1e31d85143e2878b7ea6a3006c9a85161a4164582951d2a30ab1393e2958e4e9d230e8474848ed8d0a23b248fc395123d3e6e1878f9aa3bf02448ef491d8cca247282ac01f20a94a6e190929aa46301f491852a5a54a4ee263fc01b18fd46363a2918ca41b193490651759b3245d260cc61d183141662ef90589fcf0c847f342398c7a08e29f2c32727c90bf602f82fca637155c98d53e38762052a871c01321c54f6e2e49078a20b185488240e9861e03a2759c30d1d652d961d18b6492d314c44b453d58e824f6a855d0ab159947f619191fc98ef193463b4e118c9238429e2c64927a94ee62f685588aef14742bb4eef89ca3bba836c32120d94e663e38c11151e08e45595017861e177480b8ceaa543304474f8ab30c1a4a829c6c2af056e1d4a9c2cea10faa08643d1512b886a077c84844aba2564efc10d87011d3e304439784ab15654da6044808b08c94d36341867f16ce19242f9935311993ad63878eb4a67b2f6449a87b712622b5449583a307ee268c4e9896b148a) (ReplayFast.packedGroup 6 0x21245e8909322a621e434393e501f215c2109ca1b14e6191c84d8a2d137e27bc4c388d518ea4bf43ea87bf19f20e54186852b042600fc253860309861e544428883085e2274554863b23b931d64368a1b19f20e544df89ef130e176c2ef8c75042723541094c758c0618343118795190231d2109c4a7042618ac45c81df17ba3bec3ea4cf981ea33e48198fa0a137110c7958d8711bd3e36a0984db1b432bfc44bd0b10dd511f67f682a286d3126c23e891111aa0da44e3899712be1e5c50d85dd0e9618b497e86250e0a078c84d4371886e0c0c2314369867e1af424d847d1282244443683690b221e5c70383930766225c45388b116161ff40008370912f1e5c25386bd0a562dc4a03930906e321541b8875713ea27845164369894e1af43b08025077a1e5c44b88a7115a2c2c5e78f8517ba24fc34a92e31b42182c9c1836915b1225e253852b16e2501c9ae839506e223d447b8b1d112e213c9c18f8d1f12084c849909b8c162ed21b8c4a7127e215434a909b04263684305837126de2b629aec52b280e2dc425392e3261323d458e889727063e347c482130c1618345da52e3894e1a5411a8135110228b284dc62f1e5b2a1445c4bb599021d4249fc4ad26b911f624d833f08fa22ac3cb8a1b213611e42ee86bd11da191c33d86ed1a0d11f63b080250f2e126c23e89ef130e32b45e88d510fee14ac5da83bd1d924c242538d090c1624fc34a8ad9046a04d45164bb5940e03241d08d3b27d203b41938443176911f619f849b1156177484d8d2b0f5a102c23e493f895a11b4347447d88f222ac7658761004a354429586bd1e5a0ef49f792e308fa0c9c221838b1762040c93e447d8a562f447c48cad25ae183442a8d0908fa24fa796c6bd195a22ac4e192e3287a0ecc09a8bb1046a3cb2971ccad17a2212441e909300a6085433f862f0d1e1a4458d84ad15254696186887889370cfc3b08025148a283424d88d5122225048d2872f0f2e4b8c525896d0bc2178c4d189d312d61d4c640937d83be4d96306862aa5c71e5c97151a58f2e4b8c3a5449b867e28344248d5117a246943b080250d7a29143948a471b4e191c24d83bd094e130c25e803d08f245c433f82011762095a24dc72713f20e845d88a1f09360c348198ac8893727e450f830d1c261a3424d51a5867e1d840128a45141a1e5c52592e323494cfe2f185e11901469635e92110c8e129c54291a4a5c7292c37686f1148e191c6d38df51bae2ebc9e94f0199023c02960c1df0c55442699f87c6a193129c6dd4fa19a763e847455095864e239a19fc797067d02f607a852b1aaa1fdc5e88cad0cba008c647852121c2121405e93f0a02f327c7954f0d86061d3219fc761004a0cfc5068a1314363c346d38e350f063bc2786ca171ab63c3219fc33f28fa29ba75fce351b4e33743c1c447175d0cfe3b08025067e1e0c757ce351d091e0e53292a7128634bc3c14e8592ae2ebc9f68da7a7aa0cbc0ba9094975f05cc6fc8e4a92af111490d844729251e0e6d38a62867f2ebc19f8a51262a102c37f8783128222ac245909a867f1bfc19f89569c97186ca00433fa8e617745e888ab1aaa14ac2a594071d963e2419f4baf8ec200945228baf148538d630c8f8b09b61cfc54d85c51c0651e46f8c3e70dcd375e22293ce975f102c3188a3f1346274c4b58a97165225046aa8cad16f2086c6af8a1f076604d411a8bae9b4f3604532433f88161bfc83b8b79277e251c19f87b726d1365e70194789abf32b4424830d212621e429a853713e21e8c347872f0fa933fe6c388c499f7518c1a04ad381f64b12556c6bd1fc922f635e8b3c8a27177459f8b5f2192426a170c22f14fa16d2012c8bd05c228645368a55004a18bc318863914ce29c428989d18e1e4d94887866ba69e1a02289ca6d0c62299c3178a3b149229d42ee8db716da180c4a080a71be1009645e82e1143229244e88a75004a144c335495d91f216fa289c22f075650b428980a71d5d19ae52a852b147628ac4ae80a7269e180c6af8a05076e1454335902514e21c3c3d8495da21e203e8128a708b6b09e413a82ed04ad0b760f2839b0ef6203401140a98b6a23e43c292c0804b22f41708a191492274453a8a6714aa009405483ab117a292452a82e11432299c30180a914760b74a168cfe85bb2954306860b14ce2924538880f0dde29b43948a550c1a182c4dd89eb1306177c3a58911121e35544558cad1d0a23ec32e865f156a0c7457e84850a8e0b749c2480f94e2299c52a8a4914da26ec4f58599247e121440788ad0f3a02e491d82230ca23cac46d480f8dde1ca456588ff27923afc40740a98c1a180c2958a3b14da26ec4f5898314560c5443d875b106e2d3442788ff0ef628141db80a914e22ab405c895c955b2ab4192832311b52ab61ae878919f502a639486ef15fa0a040544025917a0b8450c8a491476299c53689bb13d6260c52a8aad14560094289c79122da3592012c59905c222f45368a3b143229244e88a7514aa260c4f589bb14ce2ab45158025075628ac18f8a490a262b4c2e38cff863e33ec67f920b0b7d33fe8d0844b10c533ee6d3835c95a728ec18d831d1376260c5248cff15a61e2467d4cff8a56229c59f8bcf11a63a2c2b592fd0c4e12b40f28e3499f7369c56945138a5621ec64e88970f72127474580ed071a)))) (q (q (q (ReplayFast.packedGroup 6 0x36842b55499a932291a23ec47d07e5529e17882ed0d5d52965278a25072e27fa685c1751a162b326fecdfd0b7d37ee02e8dfaa947380c30082a3034e0712a50c4db0e762bfa9fdc51b0a2e31da685d3fb1a15527ea4580eb15de1abaa4ec03900761ac2a4dc5bf02e600eca4554999b762992a4bc01327a9525632693d4a66b284c1868a2484a31abc1288209266a44a224dc5f1226e23e42f988a3052e126a573c75f26d62b9c38b878a9c030ecc70054938c6631127efca1f145228943198fdea9171ac465b86ac95f71aec25a8afb2915524619793d4a91f146c28b86aca91b1abc28f86b0a38f19148e38fc5159a16fc2de816d09b648f471a548b896a00e4358547f859e523aa3ec5c502ea0f94927875ea8f7020c1c5547387661102a38c6390d99519e3188b470cb94e5e3248078a51728549538a6aa49f192403d4b89865e2e228d3d01904f10b361668232a1032b3414c8078885b0c9c6a08175085a437a7d0c647052e39fc374442d89be3fb42164e3598f219ec27b80609b434e5c5104d4180a20c9c5d8927d234d31e633f82cd0cf52a861868395210126661de8e06885b0174216421381ca0d8208cc2130c2a04646a08797175e2a84a458e0301020c247d08e352656493c7d082130c2a04643cb8aa11c6a36846a091531ac24864a4585c70eda4a2c7cb946718f225541dd89990b8a0f6c9864c798c2a1604076930d085e51c463c8a151a7e29baa38ca4b1a7e283263ccc7927a229ca927c615208e3e5c0208115166a4ccc28f85c527aa36ac1f287710ebe083413b4aa18426185408c8797175e3504a458fa1126e11146d38dab2432358439382f7216a15a430084f5249e12745504baf959e111c5d794269a83084c30a81190f2e110c99c83b31a82218c220811300f636626d0cda11485519e30a8f9728bf4f342c04fa18426185408c945f00a21e5c35e90471f2e0104a3394710102095c7d054718c2a24dc2228dab196e0bc44de546780a2392aa2fc0510f2e18542218bb1267200ec95f541d92fe26dc4f38ab6a7e325dc4d789df156d4f9627f8722a7ab00ec01b85849d7f042c1da8ebf1ca501463248050a73b4e741f8528182263662927d24f0b893c761968f1ca12b28944ff93d5142535066a090950b0a4ccc12285c502ea00ea6a0c3b3088235041d9844125013e5e2bf858112aa3e5a9eac30d13c14f3e5f88a08a71f205411053858c622c1c33086ed08f21ec29c1c9f90736287a9aec6bd07720b82994c8fb0dde2bf4583828120aa227298acc2714194c4e1fb886d11aa41ac22e8e6920163202984c09122e14b8e15183eea16b358485a52d1a8c218aa8a9d153143d4a3ea30862ca503184c30b85790122425291bcc1d13fd35063098617002648da220c327088235028a9cd6122a628a2908c78b0a0244da8a9ca2527a2289a613c395184d42c651286ef145142b62f988f917ce2d9c1168682a137282469d89f4a0ff34bc4254fc58be623e45b38fa3845a19f27d0c77122e13e5e33385c49f1b15fc4aa85bc9ec30bc413b4b8382162e0a781c789226e136486f4ebf81d60e325e4c03700720e3224dc49b251d0bae7cb8c0084271d840128bc904260bac5298797243250bc9688d0714ad0bae6d387971c6a0bac72591769aff0e6c07f4cdf99be0dd25e4cbc91afd3a4e22188629aff35fc3cb8e92979335fc1098797243236845e4852b1e0629bc245932898872b344664bc9a626310c3948bc89d5f0c643d14da194c651ec5344ac38a562b0a6bfc2130ec200946d387971d7e3abc71a82eb1c9650249e98c7902510bae6d3801324362eba109c761004a084c6d08d7f1ec21af41754f61845e084a175c6490ec200941098f6102ea0c848fc83b9082e4aa430c861b0f2200441f982eb05e609c27b0c649006a00e41dc82749d5301747544efb869e29ca754c05b0e4535fe10987611afe0092749ca452422292a6d0c321067f191c19f4d7f86420cfe35e83b92165084e3b08025067e084c51f879714ae4a0468ac6471b4e33e422391771bea136c39f87131b4133e66d38f8b175e45da24dc5b907dd084e19f8761004a126c295821312f626cc4f18a150f2e29bc98a840b18ea29ac3be8941128a22ac41e87b91d964bf467c87270e5a1cac5478cff144e0c3402988791d2607d43cf4cffa0b6457267cc2130ec2009419f8a150f2e29bc98a840b18ea29ac3be89431a5e35fa63ac6471b4e319c22381290e7e3e320fec60b0c1a1f5409388951dde1b3c36581fd1ec1319e6d38f8b175e04a25dbc5c708ba0fd45db878a8d0f1bd43a743698a560c341ca909310ee0d0c3ea863b0c7a3e8a109c761004a0cfc1b4879709361a1c1094a8d8122366484190ad15191a1e3b080250e4e1ca43438c67142e191c6d38c750c323f1263acda70f2a111c7c68ef098cf1cbc39885dd0e4e102c1ca907f115621245e88c6701124da47b6862c98cf14ac7c49093061a102c2ee83951d52030c00e931718ce180c3ca842f209208ec7608707200a1fc44b64c678bba347a343c7290ec200943938687142e282432384431e5633fa343c5dd0a5641fc4558d511a563b2c9f7907f17a23e2439787311a2a102c66681df25fa06ec46988dd16be1edc633896c842726fc4f7898714361c9c29587290e621cbc5398647213628b418683950426) (ReplayFast.packedGroup 6 0x4cd41988f8a974b03d40f2892708160c348158ba52946171c2f185e1086e10e454e90ab1d0a18c4015889f1852310c3978b8b151e23c43e349279b4e392c4628ef102ea249a709cda713ea282451281e50dfe40ac2e38a9d19b7392c5464cc786424e041dc875f224e45c43b692e30ab123060908797243223044bd89b313c628045358a5114c607946218b5f25160c841dc90c69887234c4878d850c5618b43a9860d267d23063cb92191ac21e8446082cf11da26f62058c21140626f45294c218e5236724dec1e5061a129c1a78c2901ea21743939033294524e610d8c5491831e846b0812107720c843cb921912720d3c4608a029273294c6c0890f218e293a460d381224e129c1a78c290e4e21743018c4326961e541ed91fc90bb4b446718e128f43230451044bb83ca03d41868331885e528a0cac42f1b69048609080a70e3e04848818121014e1e5c0ca8a3d145a281c52b843103ca0e6c3bd80f5127221346108b87025e00f44de8f6085e350cc86b41958082048405384bb298606543ca82f1284e191c3af83310b8a4d2c36a8fa285e304840538041097606543ca94c305e2191c7c58741263a1d7a178c041014e23b4205947f05e2020428d85bd1c1e171c893801517e208b412b8943128e09cc69787b706021e848fb42f1814e357c65b874718a21dc4178920b04e64d0c2ad4195a48221740e6934b045a065432387130cf92176920844d01d62434177877104e608b49a5912724710cc6323816702e239fc42e83308977010409080a7243e331c3ca87271ec2386403e9297097628c451b8cdb146912ee6b483fd20fa25044a3883d0f6e3744a3f903d161a02e410a855d0ee245c42da820d0975386609080411ec21e5479a83930ee238643ca8fdb20fa52dc86b85c70e824ae49ec4fdba08202e494b855c9ec31e5405383b91e6a01f4a139171134a095a79ac795014e357c70ccf8b0a36171465f8e0e9abf4c2465b8f60998f487c053842f137a35a466381cd0b7e171ca5b89411286251c41e88490f6e3744903840b28fe37fc1a08b21294a4da44fa89fb1326086c31893c91abd331e6b49241085e1134075890d05de0e4c13982151aee41f45188a1d13ee282c07a81e5294526f605383b9121a01f40e6917126964adc12b490da48211340758cc682431e5c30a86190c361e443c68121137a16343018a6f14ae33741de89990eea29a4253890d14e6248c99185ef224e072469b8263219534de148830705fd26f6540858d1fb626f4323875f124a156c06980dd066239fc95749bd8b1a180c4918d371bba26f269bc58d124634dc79a86ed28121bfc9578e191176449c9294f359246180c83e91a3128a054c3dc8f350b853f6e54088ed08163f6c69b4a818b1a431406f83bb275216341dd8a81011a1dd27edc58d077a26643ba871d011a4a8c540855d0b8e23b405c8aa09a6f16345138a21118226643018923144a1bfc4ded0290b8e4c8a460d289069e28a2090c7970c061854a5c86150c06514c30a87970c06186430d878d02423f6c323892500821d7c18581e907fa34dc37692af0dca1b8c13d82bd09b216ec9778431079a2c944348dc7209e230417980af0ab61af44de52ef8c361864841935512124af421380af25dd34de1fe80410c8e34dc50089f513f6270c4ad8ef3094e4d741678ef91b3a211c44288b50e5e47747a584bc9fb73f6ca5cca3d145a281c52b81e50ef63f8442647e98fd2232a7edcfdb243f377437f89ff149e25245124fdba43e514c1fe8d3720fa28044fa89fb1386256c4c9904f13fe27cc4a082cf05a618c47ed821b1abd487e4d2921f28a728c451b8a1d297e27da90fcd3713ea413c83e91a3128a054c3dc8f3529723de42e14d3783ca514a090c6150c061e5c90f86150f2e180ca608d691a6e23b4a3f812125121bc42188a0314a6518407a94a2a9835304a61c04126b9530690c921f1a6e41f44a189471a5e1edc8f28dc723ed25264a48dc6a97f07942538e13297b338c3154d779ad225044a3883d0f6e35dc6e84939947a28b45038a1b1272295a820cd691282251c41e87b720823742a5dcf79296a1b9aa5cd36700f152de83e896d141552d67bc89070dd54e061dc9380a9470ddc5c2918aa8cb27fc5128a3505ba293a971c907011935de20583408243180c30a8d37243e35a4476907d0242250c2e38d2f23ca0e548d180e902a602e484741219a6e487c1fe88ed261e25044a18947109234bc3db91e518360e5455084311a7e51940908d76a11f40442af48ed91da28525b4c71d0119249e30c8b688e7b1cf4847473b8e76249a6cac4b52915331612683b3198a36526fec6ed0cf64862622c119188a186c22391cd0f2e48740b984470c3601f423e83210b7e37f470192e2988b046435d8c4493ab004c25a874513a93116a5186190c2a04641288c4500221d142228b8905e652ce25a86b284a31934196801324361d141284c4582323114322949c988b528c30c811900f24f4c89493ed293a1c9c3178c45070952b63c69128a9470464a5894a30d7652b29d0d3a103cd528e08c94b1002a05d456680110b8a136c26a8797294552c62229044a95b52b40098119295f1934123948ca95b0464a4e862f0c8a0e1401d8039122a01e403d93ed0d661c9c62254ab85e62e22a54c07d00ee0cbc23e4da19442)) (q (ReplayFast.packedGroup 6 0x3cfc3af8551202202d4a4e820b1c890d4e0ce80c51ef20d4c2c685511e2a16f430c804115410d4e3ba879716d1067606289bd033a191435b8c790cf6449c3cb855f0e4613dc955419d937a03141f1819d00822e8c5e186bb1a6217bc3cb807d243245c476387270d4e1d7c6108bc90b8e157c2df80b91e1e0d4c13c830128ca1d346cf890f15ea35e2610ca2d14ae28f4503877b20fe1d2a5e4cd0524bd2ebe0f289fe8bdf03141f18bc327b217bc2f58bae97871d0c9004baf98e61d1482282f90eda52ca5d1c0c5033a2e8a4dec19d137a03145d1c0410c32186c550c6bb1a621e34984824b0aee1aca4dec3e3033a01044de80c529621aec3cb9171048e00e419781752802046c5668553016d26f669880c491170c34205888a87c7031429483e30c961ce4795892e87c70ecc1f1485d8ee24c8a216c44925390f8e062852907c6191435b8f2b29390f8e062819d07c610b47bc931b10ba154480885bd1e2a2a6c041876d096a522c3c88e3c90bb1dd47aa8b68885b03140ce8041085a217430c861b0eda1e443c6930304aa3b44990485d818a10143b684b88a530ca48f341218242383a25cc24d22e110b606287750aba10b48cd831f23ce2f22216c32b1e5602ac34e838c87c7110c5d883270c9a0e2c8b2808308f90676062858d1a6104869fd937e818b048430a8587018a440c221930c824303143cb812107c63c7c0ce86471e56237a0cec3e3018a21741d9819d08590f8e3cb812114de295c25380c514e649cc77d8bc10e5218e4656921908f23ff448883e3007a1d4418086bd0766067413c822f1379048606283b309720f8c02080c50242191c7958f1f0d7a47d225cc0c50766048442e80c5033a0484216c0c5252e3c7c216831f20262f22216c0c50f2e10b442e8aa100824c447bb805f0a5212e49468ba31e6a439479d80769747112c224930895430674053485d8f2e0314216858d076a1dd405386190c361e443c6892326064c8c1248d37224d10b61b284431b4e3c747c58cda824303143cb8121085a3c6c42e831f075e32a45e480d924760d741188671268a10aa42ec0c502420f8c42e88ed0ee20672476c3b31c0d230631786391e5622fa42ec0c5024210b41f18041014e23043b889bd018a04841f1842d118211e42a89011257216f49e3842f098e1d7c31788ed10ba1bc45358a3914a62f0c2538885097926f67bb822d04f20b24341485d952a250c4a38b5f11fe1edc42e899d8d96322c3938ca7240d23060538cba885b03143cb8443064e23040ba93391752186496d842d20224d9a1f1c0c50b1a0ed43ba934f0aba034c46083e3014d23062218d40824303143cb92190e3a04842c68a81076a1dd4476808d0ab215742e380d312da250c69783e3014e326c8ae43e38c32186c3c8930310c601e2090c0c507660674090915d08860c9c9959427253d04860628797024223b41d9819d24322a545af83e3098e23044bd89b313c62944500892783ca310a460ca95128623fc5af8c8b10bb25fc4db89e714a6518462143e38b7a17142f78cbf07c6521c0bb419d8c32186c3c8930304920e3c1c4832b13390486062831f0ebe327c090820d007104861d7831f161e3f3c1c440c58f2e0484062885d033a18542c38fc9093a29bc53987291f2e332465689110e96266490c419d8f2e0484062819d10bb369c78e8e4b18ce33720cec797018a29bc52b84a7145a26fc4f7898724e63bec53988f511ee32b490c86f30dea18e43948b870f72213c4888cc71ffa286c63f8395212618b46c28ca527d2063c5da40c58242031430a8b050f2e2ebc42e85871f2e3e3454085c713324a5c84680b9033921766d38f1d18ce36620ced219033a289c50a87a188162a820cec19d0f42102c4b6830d072a3d323d0ca131ab6285c57a890f1b0106765048a2908163082062c121033a01443cb80c51b4e1fe463a8d151c96319c12b830b065e0c8454688c1113e219c4938395094e1af46529171209e1dc40f280f52336528c23c8439097a3dac441853715522f3c67c40c5824206740288cc711da102c0628a6b144e4a2c3788395061a250481e883d01720d0410a86bd194a010450085b503ca1dc4660902a818b067466388ed0f420e541868ca5137a1bc4383870514a6280ca3084a701ea2174a51860b0c1a10dca0e81c1174603124dec3951c26294c31c89bc9c270d3c4bf89e71406129c7094cf981ea33e2709c0f5072a0c340f294a30872102c54a903d128202ec4248bd119f33ef407a8fef1526090a663ca81298533062e3855a897735545bc433197162d7c7f185c708ad067609087970662163425d8da71e3a392c0ce83bd21962304633c61909b62e969dd85c49183004401a419d83ce067489144bb9502163490c88ed081623045358a2714c60e5418684ba91832a0447687a1072a0c34205871d243216341de8775011a15642ae85c70172222e7a6896c8977222c660903c866304843cb80411182369c78e8257198e0cc450a8a0114a2289c633947f09750cc670982cf1b4e0cc44e1899313e627ec4ff84a70c621bfc614872f0e622e9481585c7153a392c8274ba58dfe18c40ef81e30faa1efc01f84c3110a220c6a88b8b1552244447890851e510cc66d381e5066233e45278a0f088e1bfc81591770b8e2a72198c1e501ea2e9437f8e851426) (ReplayFast.packedGroup 6 0x17b45d14211807209446398615069a1d7464f821108f2194414c83eb07ea17bc5e0933b0ec62a2c49545ef80720944639834d0eba327c108865105320fac1fa820d092a138c80884790c2a186c30c86030a7e16643bb90c10f1a31e49a38763060224ac4988929126a3d445c58bdd179e1edc95a91e325ba47bc9f7830d0fb62e3c2328b5301723b5c0c3855b0b2a047c06787e70fca1eac463821d0bd217ba108c251069a00e463986150abe156405c8595028204fc2ac8595232e1d741c5821118f1327e30d86190026194263cca7114ce1bbc34c421198c21d7435f876325ba29dc495893110762b54907830d06860d141fa821507d608442da4c738c36186430a844524363594094917715430044997476fa4321a643b1892b12622e2c56a91fa8d332954538834f14d917ae5318ab514c90d3601c879904a21d7c9958c3884a30d3412885eb0c2a1a6466391cd0c962a742df93f9039a4d3ca4f469984a20d3430a8cc10bd71ce4325861529624eac567917484a30944322834d0c2a17ac34c876f224e17b45508c6718f2097c2a8858095430d3412885eb0e861a6430a876f0d3e44142dc8c50924b51743a5476f8c8a1d7c2de85bf256632ec05a93d900764be234cc6450ebe185402894908bd709441a685eb198e36ac322875f0c2a16f42df8c9f27f2073405a9175269e2a822f5c0390ede1e642f685ea824318542598bc323020482128ccc70d3209441a686150b7a16fc7bc93d92142072ca4a8b570b0200ec2c4946b00be1d7c1918f768d3309441a686151a224a5ca2b885c84a30d3434c861500721dbc3a18d0b292a49ac2df949b02e609423b7c615296200e45678799225217b457a4699807249ac1a686150b7a16fc7bc85eb0d321a7c97c92288d33185463945eb8c2a16fc2de80390d310d366598cc70ede0d342f591cd0e72192c54e93f9096a4d3c35645eb8ede2b1439c864b0c32186c49285eb096a4a549a780af0abd32ce3b7834d1966330694b91cd198e4fe2659c6190ede192c39c8399096a4aea3b7c76f10b9319e322948f1c1219ec7548e348edf319c3228cc10ede0d3401c85ed0b7a32cca478e089a2301fc7634cf98f2a33e4224824d2252145c3594cf9889a2f0c20b4cdb8c9a01da660ccc1198f17b442e4cc198ce4d3c322875f0ede0d342de85bf016a4fe49ec879500ee32ee102946b09ee1a02659c5bf18c24f640b3945a993f16f4040807d1c124f62633c03924d6319a63aca7313ca29a2639d3f90f29319e01c879900721dbc2de8f7918c216fc1a692291a9201fc02f84de8edf18643b78c67082f1d1420b4c678c361864a564c21a6a21d4a3b7c0390c061dbc2e385ed0d722e8a5e4c6f11ef92e8e90c8cb5205229d23b7c0390c32186c4ea834d0ede435c6b28011119a1e341cc875d0c8a4b8c9f68c610abe1bbc46280b9255601648ef91d101d2137c1fa88df09ee1e2a5b4c6ef18611dbe30c861b13aa0d3401c876f0c8a4b8c95180791966157a3b7c85d069a4a942bb92ba869b0cc41a643998c32186c092434d807249ac01c8399069a16f42df8699959a1e6461c875f0c9a1a649bf879509ee47aa1ccc34d0d720d341cc8e0b01190e6601c861b0c322754301876f1aca2a349f68011119a227c433802b190a32d431986ef0ec6171c4958931125224cc6308b8b1a5e2aa43dc8ef126e21d4c3a58f230c5601641cc821d1b961cac800476f8072186c30c89d524d601e40ba908f1966156234bc763207e24c21a6c76f033a0d3494b419d8c8a01440ce875e869b1dbc30c861b1cea094425a948b0c8a0d3486f869695eb16f45668aa08edf1dbca58803910ba17b49dc85bf20ce16f4566859502e6050409f93091543523c326807a8bd719142f5492f849644d23b7c85d0ede4ee242ec0390f311dbe01c85950f3217b430c861b04a2157c06986978f1a01e489445ef996a299a149cef313ed03163268d108073031401c8615160a3f24259829307c6192c39c91cd1b1e03ac86c43e384be137c628805d1ba90a4e06286151f9212cc2c3921d0bde342c6bd4039818a0f8c01c864b0e7217bc3b786190c361a5c09284b50526390ca5a86e48edf1ce4391c64b178612d47d246978072031456287390c96186430d892513aa04942af80af00f117be0628331958a1ce43258f1d065e24ba01cc3e3018a00e432286b70ebe0cc42f58bc318a202d457d45eb8c32186c6ca4331818a19143af86b7243a0676197949c8073067419880391ef20d3442e403986624a5c0ce83310ede031490e8f790c3212d41a690df0f1a00e4359434d8bd61252198c19d077a17bc2ac85eb0aba2564198819d07c6031434b8bc3069a3c3c628434d869a03648f394888d2f17bc0ce80c50c32186c35d83b923361e340088417896a1a5a16ed08322ee413c16e90d6866306741de84170bde156489382a90aba02e42e393b9243206741c983e30772466c787832f267217143af842f098e0cc45168a57140e286c1cb880d27d10cc63918331144a222c50943319a0e1cb431783c108ae0cc44728c63128621ac010848911fe4dbc368827b03e20a240e2882f07ea1f344dec1e308bd1c8e514888b142d1a9e0f28b5f188517be3b8819c882f06743b883bd0ab20ee48cd879127e50d4e1909259082e0afc1f8419d818a06741a986450d6e))) (q (q (ReplayFast.packedGroup 6 0x2d4c1a48759266a0c345a4899b12c134565068cc7143d34268a390b1198f0c345a94cc1888a1e1c03c81751bd932fe03e8081239a192ca4f4cbb84e609e411a839323ae1a42659cba30b8932be15189cc993f111c3ca4c73863e2f02127c449049e0ca41c84c698dfe18c46a94c3b94d22ecc5374c3999c22eb25f2c72720b92f5e9139014978311248ce4ba38a2e314201cd427007105de02e807702ed2bce11490a2851f11141474abba102425a545c72927920a2436749c1888e05cc7f649398d962bcc911402383ca0e6c01149238c92237c68988cc921719143af48c788920e4242ec5051ddd1e0e319893927351c5e9ba800d222d13a62748624869b360c3c542d78ebe0946326807881c71e0c7714039839a1e5200bc0e30e2e005c01c8251014e269442e85ed2342231a163c1710b89089e15987510c62476473c868f05ae304425287d081c71c5c42e82510072029c00b85ed0b7e16f446384d902ce46840b880611146193c3c58227058e0b2c7bc875f0abe1564105834d01c51c5e00b803922aa21742f687172661231e2f69457252e1244a238eb48e6f0c7c1c1c791072100e601c861504a2180c00b8383130626ec4f58d6514da29541698da70e82129c42284bd08f21cdc3cc48899f021fc48024845894e220c5ee8b0b179e3e1446b8bf71ebe15cc397862b0eaa14dc0d781e50d262b6466647378bda419c9dc92ab0b2a136406980dd00f2228c5f2438380721e642f687770a2a00e430a82510c36186430180170d8214fc2cc88890706318423c88c70e6e1d8c4988bdd27de24cc3dc892b1716352c4b789a722ee293c31282d30c6236249c29371097a18ac15b84a510891cde4d989e314a204a41698736918f4d3c8874737996a1d8c49889331a5e2f743dc84bd1e4618ac25181df024e232c48585e90e6e3d4a1c1c01711121e442f6861b0c321854301825100722a2c26c83830b2a4ee47aa89230c8e3c149a781a307b50e0e00b803904a2180c30a86190c361e443c68889151613642f6811f118e0e0c23c8f790c8e1c3c3af92af093e0cac4e043838bda419c06980dd114601847468382918f14fc50a8a37118e11e49ee4a8b8bda4c8c2ca853f0bda4aac8338479023e231c3b18931126a2f743db93ef13822a2c4d391771462283c16983a3097a131483584a518d12a2e3b18929179e24c456a84a71b1a2fdc07687550d2608d41d8838e93831d8c4988bdd27de24d43db8929155224ac41d8a771ad24b6496a8d4b1462283c759906b08620fdc97948c79366278c5288a15146e4ecc09483f717b20c3c1698cb522562d4c4988929031e2f745e784bd1dae128c73b48898f1a1e442f6861b1b4e495c78e849f0ebe478444487150dce170c1f0878a8d33129c07a8c3b1f7a34243aa87590a6e1cbc3498ac9028310e4549401790ba050400b8251007217b42df85bd12aa1a647c685850b12199c0e580b1118e515c7bc8f1b2479231e2f685bd0b7e05b4463915d088643049598f0f20cd1a665368a710e5217b431c89eb1376295434c84a71b821bd43798ffd11ea32b458e87b9122212f43a88479060631fc63090670c563614787860d023e31a245fc68d097901ce1188072828300e493581408bdf28546518a36844f1924113867c869b04fc1394141917e094400b85bd12aa16fc01c81411f1a16142c480b103963664333807b0a36496c3cc915d15be3de4a2b414180721e6401c88bf002e16fc0a985bd04a20504053834d0bde4acc70484f300fe1e54217844d24b61d7c483937525210f6e5b380610f160b2c33e434d9ef20d320a0c017007222fc2df85bd04a22b340b681731872231c4e083db0ebe1e2c4838b6718c2419c9dc86bf0ca23c3c1068141027e45c24e0c3eb226e1354094917700264cba463c3e115761e2a462c4450f2922fe01c87990102005c2de8e0900fa16fc128803920ce4ee49ec8197015a111484090c101c6050409f88bf16ce4e5c03c82250d0122fe222807d01021afc6af87948fb71d8c4988bdd27de24cc3dc8d2f12562e2c6b0897b136629ac53186ef196a3c8c5b487530c564dc4395876f83be32022f7cc610abe1564955859501ba034c71a8649070722949ee88c485331d8c56e8d88802f00e430a82510c06005c2e385ed196a17ba00bc01710b908462248ac0802f0a6410880390c2a094495285950ede11e400b8a5514e232bc5364017807218541088299254a16543b79011092211e41288383250a4dd400b816b16cd0e0e01c861504220a6495285950ede11e43c687910c36186412887db002e004c56f8f1b0416083c53b82ff060250949928767086224c449a8ad50f6e0e0a3edc0390c2a084414c92a50b2a1dbc808815309221e343c8861b0c3209440b5801116ce01843c583f505820b1c17f94250fb62b545eb47dba41e0c3c1d187671256215c1e7843104924c923b7cc610abe4aac06e80d328b62d9c324878b1b064dfa2f7ca7114ea1bc434c429990ba084428a861504a200e43c88051053211e473a90df002f233400b8caf117d0a662af85590b2a03740698b67242230e403c85bb08f9084630180390532084430d861504a200e42f7847920221f6c6b0876e8fb732fc7a7944d138117be108861504a200e41a6cc6118f21d8ca12893115aa4f7490742118072180c10882998b8e) (ReplayFast.packedGroup 6 0x92c89a8dbb14cd1fa65e78a550c96331c2b542558ec61fa404686150e82369c30c8d15146235045108255096a25c26a0c61512522aa430c8cc1873a10c46604d379b76293a68ac08d12522f3c32586031e7a331e24e92ba8fd3005c0468da7145e1d8c4948aa91a2a12743f48449198d3456325874113523c4c11a8a1f25960e7470d47e98c0624a45e780170c2a28fc2b980ed011a24cc3dc8da7198e2b043f44cc792522aa400b8a2f0c2a186450f92cb073a330670d8235096a26a242ec929179e15ac3aa89330f7224c4697892b1716217432e408d802e023430a8619054a0462584c79714e5105e1d7831f22c90a9635d8416811b0a940468b0895c70c843af8ae322312c263018a6d002e185452a8a49249229c2046c615054a005c301808d14a225bc4eb89a7147e294ca178763126224cc6978ad50f7233243b7d00b1cd21d44252876e811b0a9400b8603011a291c3b18a6b118f14ac4948bcf17ed0236152808d05a6180c463852b0ec624ac498892912662cfc6978bcf0f722dc42b78f3d1f1238c46398b090c72289c07d89b898e714ac3b18929179e15bc0768c729613185415288c70c061d8c4948bcf12661ee4718892b167e2dc44988ad51a5e0b4c5554ae382ea2ddc3cc4aab8a563e2479e856f264a03ec4dc8b1b28222ad24dcd00b1cd2128c62e86f513d1231e152808d002e180c52287290a6f1f6c25784ad0ec610b64e9896b126224a456a8aa9179e2ad411a85370ade03b456c842d143d14de4e9896b02822efc50f41418a6e1d641ce814123b91f6e7c28aa4843312b407d80f9273227c4381821918f910b618f88c684cb0b4c132426d8ec624c456a826d148d09963b189330f7238c44948bcf12622b54697892b171635849f387db04ca07ac610852b1e7a3a2c80586f9163612b43778729156a1d3487e8ad905af0c1455542a5854a005c16b86150c0609ae5388a670dde292452a852b13d626ec4c189d904d623844748b8b0bb6177c5e787b9121e31742b542d7811a0b5c3a280170c2a0b4c3018763125624a4499893517162cfc5548bcf0f721edc4dc8a4714a628e4805852b1e7a3a2c24e80ed085a513c5148315086203ec1ba82350d6a18bc3228a651c522c242518c41283926e604682d70e8a18543b18929155226e46608a31198e191469e875f14420c2c1ce843115c5331e4d38763126a1edc4948aa912560ccc5278e950dde32146638a21089245ea663cb8b073a0c54218889d06ea310487e90549983023416b89b90ec624a45e786031e7a127449987b91c62315432292ba98bb128c3a9876f8ede18aa62ac76312522f3c7458f3d0a563e2449589330f722e2c62a8ae8885b0c7c2164c55893a0b4c25192bb0c5618bc12881df03ca227404a831519992ba64ec8a349373005c301876312661ee471889291552166451789b91486191400b8a2f0e8a34f43af8a1f25960c2c1ce8ae386ea08d489a49b992d61d8c49987b9126234bc4958b5f17161bbc3d2907d10bb13a465a8f230ea617a41828ee685af1114190879916ee05d416b4515864e14543af45b79cde18922a3ca3f141a4cf45174515a72e52ac1c8443d842a16d2183c763074624cc3dc892b10761d6418384091eba2d4a183c72907463fac37686f30dea1e2c60883f52062315207bcc8504361d8c4958b8b0dde199437c86fb0f4a0f044948bcf11f62cfc2958f891e7a3a2ca318f2f12c2304407b882709323a84144872b08790bfe51f826d948629143948ed8839318cc9cd408d802e1854301858f011a072401294250ec624c4494893317ba2b545e787b9241e09941d183f7061e30845a989ed196a02e42a385430c56131489f81d9007a29445008c5d1d15072600b86030392171c13682a58c32185435c841684db32d4135ca7114ce29243128dbf13b107263cc826b0f220722135c6190c2a105a0e4c6b90c32185430d89d50e8a023400b824b0a2a0724125875f04a21e2c6c184df0b8605ac21283071b61072612587450c061bb46c881c904d60bfc16182a484d7163c180826b04da45948658697143228ec52a8a49145626e450245158eba450221ec6cf10ba26c2046c445002e185430187990b6e023421e8175065e2e2486f939d04f6131c1fa875f0c5e331a21ec4450f3216dc28a843c8b6f23e42db8ae28a2b185404684450f32145400b86030c5e1d749cb8c790ec624ac498892917162b545e7826527ce30846608787092e48442dd8ae900f133063c585618dda2ffa21ec75f065a01e2046c6190c2a105c3cc861b0c32185404689d5065a2b7c35f408d888a1ddc28a80170c2a180c2cc8cc1011a44e402f84e30a02131c2dd8079087a0cbc13d82bd05e64e741fa875f0c5e1584663ccc714e240945244cc78ec624ac498892911f62b545e7920f04ca0e8c6108cc701da3a2ca1786d2998f02dc5e080b9198e4b72610ca3f1b8229122b0c62f0c8a08cc2b089eb14e2299c52489d90dde122c4748b8b163a1ee448784c5184218aa2b0c32f0ec624ac494893317162f3c3dc856108820e441d880ed25a21fa47458d0993b2293a3f4cc1d13f115863b1892b171624cc3dc8e3112522f3c04a92ed14ee047c65a8561017202dc07687e90a8e3a2c8f747e9831e033c3f485e88ac31d8c495883b167e2e2c68a85df1a1234dc2b08a129a6f)) (q (ReplayFast.packedGroup 6 0x268c5178a1f062a0e7410c809509e2290c3b38251125624a4306860b15522a3c1bb8ebd253113c6322914084a30e7418a89d312d6194c3b2892b12522aa41bb825110ba12742b389a924c22272128c6ed0dde3a6452342198ac61d1482282f904a21ad404084b4811b005c30a86190c3602349e991770022004c01d821902320e649f684f119ba4de44e444f18f2e08621ccc6b70c8a522a10cc61b0c32023430a9177002e4f4c3018d65073204a410c8cdd09e22a346db90d689e3005c9e98129118e29fa255c30f17b20e8c1fb892b125224cc49a912b13da20ec5e787b90f6e0d0c7458f3d018612bc66680fd08661fb461f85b6843302346b28399002e186430d93d30c2a45dc0948763125620ec10c8365151a435c009801109564fb427888cd0c8e1c3c4e89445042a19aa278c7631252004c2958d99012223049cd84288957005c30c861b27a608641b28a8d21ae004c008889f00563664048861522ee180c31884ab0e6e3bc2255c76312522f3c79e84af126a1edc4988ad5061e0e8c1fb922f1a9110a65a78ef08433186430d90830c3618640088013002e4f4c3b1893115aa227c433861522ee180c4948bcf1d1603e479e84af095a03ec5498ab5119a24cc3dc8aa90056402c86190d704324fb4323870f27261e2c89b878d2871086607c84af095a03ec549876312622b544958b3f0a5618c471482190e6243821ccc08d1aca10a43c6861b0c3200440098091007626a44668365151a435c00b93d30c2a45dc44f88670056366430183990c5e1d743228391071a4fb43b1842f072632148328933126a44bc24684850f721edc18e831b2016310455744299aca186c30c9083002e4f4c1ce876712562e2c0088013012200ec4d488cd0f1a47244ec93ec815300bc666408d811a02a400b811904ab192c35d873c82d714ac4958929113a2f3c31e8f3d15a63a2a054c0a90f3103ce51f87e9145d02a604680170c2a095436f80f30eba191c327807902d602a422486031b4e00943b189330f7238c449a87b7170e24a45e7893115aa24ac41d8b8b012a0b4c214803309e229444b78a31149e402c255916d141d12ae18783a3182a41ac25544f1811a005c30a82550dbe03cc323864f00f2369c012876312522f3c3ae816b0c063a2c0768bc08853191c3ae862f0c2a180c00b8f3d14a21a4c11a839101da040c05889fb0b8634ec21484f10dae1ec4507416b802e180c30a82d3011a369c012876312522f3c49987b91c62220c49a87b7155224c4697892b10ae20ec59f8cc70066354c01980170c061854169808d1b4e00947188883012a1d042958b711d1603b48058d37015205ac2ddc4af095a430c96b416b8c06289c7268431062a034405b81530b7605ac451878b0dce0fd413d83ca9a6f3a2c0198d6914ee34dc25784ad2186352a69bca27142a10c407d8d151ae5331e00b86030c2a02346d380250ec624a45e7893117ba3cf469b40f38dbe09546a0808d198e32a400b86031b4e1854012876312661ee471889350f6e24c456a892b10762e2c1698d9f006603cc528896f1b1d03ce01984490ec624cc3dc8e31126a1edc4948bcf12562cfc5b88e8b01da093c6d084af1b6203cc1c9919881e7402c1b282d31b7e41ac0794dbf951e333464c81e50bb639bc64083f908c903ce07680f3158227ca6d8c09500f135263b18929179e3a2c4958b3f16e224d43db83f708a641ac6a48b529b431d8c4948bcf1d1603b44958b3f16e200cc50a8453158228026cfc76312661ee471889350f6e24a45e7893115aa24ac41d8b8b1e7a29444b789a71b1f283c80583a307ee0c3c60a906b16a6085406184ab149e3636387866b8cd63ad2255c6310955350604680170c2a095436f8cc70c06369c012876312522f3c9018a310ade03b41278f2b1149331e6638033002e180c30a82d3011a369c012876312522f3c49987b91c62220c55489311a5e35046a9ca5112de28841ce84311c361a343b74d418066005c301861505a602346d380250ec624a45e789330f7238c444189350f6e2aa4495883b167e2dc46a084af095a430c6a589a526a9352e7458d6914ee28241fb89ed068641ac6a4ced7199935063b189330f72180c8058929179e3a2c4958b3f16e214ac01989350f6e2aa44988d2f10761d046d382d3144e0e7421883151c3603e407d8d15142a27440548a63287638a43768c5c9a2b00cc1fb8c3f2062406c74f4cc7802e180c30a82d3011a369c012876312522f3c49987b91c62220c49a87b7155224c456a892b10762e2c79e8da114a225bc4d3839d08620c5470d8377201608ec6638a0f13a2293c318868f1a2a02a44434d15960e362462084e92599331e18a8431073a0fdc029834320d630fc04b8e9f0f361cbc3474883a406259c51b8a31143a15ac2b7839d01f203ec4f8863d062e44ba36fc08d1b4e185400b8255004a0b4c3018a3f148a28bc3f48449110618bc3ae8763126224a456a8bcf094e15cc36f86929107005c30182d30c2a28fc6d38a2f0fd21d8c25389350f6e24a45e7893115aa24ac51f89d312d6180c7c2856b0e5e1d543498fb5195228323f4c9a313a625ac50f92cb073a0c543b5892915522f3c70d8377047603e407d89f11f0a15ac39785352185095612a808d002e292430a8a550a56192c3a086030fd2220c95d849d12e3) (ReplayFast.packedGroup 6 0xb5c23243078e522f644988ad50d1e24cc3dc8929155234bc495883b0746268c4e9896b143e0c341bb8439094a2dfc21642658c7618f43cf80f9266d086630689ac83fb1e6410c808d04ca029c0fe83070b7701f404087410c8e1c3c6f592bd25be2572183c0170ac608641838265004a07f404680a70b761d8c495883b11821bf44628215045e1f02462c307010202349a684791c12373c67e48c1802e158c10c9425004916ee0538a3714d626cc4bd852b0ac60b4c03e80810ec624ac4988929126a20ec69787b711062084513944b08920c7c65b85ba904324a4554892b073a10c418a8d7306ee227407c863f0c822082441c9b313c625ec9d98a15061e0fdc835939b182a2d4c317863f0c820854061879f0cfa2a3c37688558e561d2a407c31f0b77185458a839083fb005c2b1821904ca009404681fd0e82512c3b189350f6e24cc3dc89311a5e16ec044808b1f1e272c4e787530c5a0e7421891b48b77166416980170ac608641838265011a00940fe874128961b043d8852b0ec624a45e78f8912562cfc5b88aa912622f7449985bb0c1a182c09387d5112a1f6c025880ba1922892025c60b0862430c003804a8fb72cfc5b8852b0ac628d450e86311c520e74a188965062e2e844f88485101516ee16980170ac608641838025011a1d04a25852b0ec624a45e78f8912562cfc5b88aa90ad616ec44147b18a561d8c4948bcf1f1224d43db8aa912562cfc4f18a3714c6289c714839d08620c541bb80fb01f2012c2b584a30cd72dc43358a8e8a2b29dc6b4852b13c628dc5138a15086235cc84983f71d062d640258d150ad507f610c80170ac60c1c13280250ec624c45ee808d0b3207f428a877ba192299230ac31f07123a9c1c84515860e005c2b1821904ca00942cc808d0dfa07f66b0852b0ec624a45e78f8912562cfc5b888fb17160b4c4f18a6b146e298c3d2939b0dde41ec50a8315063a289ca258c730e4e07f2132c307043209946d38563101d0da6190841b051d0996222808d118a0bdc8608727060e369c29582190ec624ac4988929167e34bc5e78b711f12099428a852b0ec624a45e78f8912562cfc5b8893115aa34bc41d84452182369c2b182d300fa02047c78615142e18343058f2f0ef6285c1d18a2906d236cc2038e9e8c2b1d8c4988ad516a914564f18a6b142a18343058f2f085b3c845da426584320c1c295876312522f3c7c4892b167e2dc449987b9155224c456a8265088a023446282f721821c9c6d382d30ade15ac71880ed0a2a10b430a8a29142e424c6d992c48c2b158c183876312661ee410c852b1b4e1114495893115aa2cfc5b88929179e15bc2b58e31011a099446282f721823e240768515085a34bc1698639155510b63b189330f7238c44948aa9142a289c849876312661ee4535892b167e2dc44988d2f05a626e2132c307088a369c10c801705a6185439382f7218210b4132477b864e3d441f9473d8a56279c5328a170c1a5014547442d9ac21d8c4988ad512562e2c59f8b710a5624a45e78f8910aa10b230dc763126234bc4958b3f17163214a02938d043d10b64f18a6b14c61be42164615888a14de046879486d32aa45148369142d10b65358a63142a183430586fb1e5e2ada132c56304c90c1e00b8537145e086404680a7060e182c52289a313a625ac524842d0c36291c30a87290892130450f461b802e28bc3a0910f1d6a512c5068215143e0fdc5c74615802e29245178a451346274c4b58563148e151c39484c122da287a260c39d0ed624c44948ad5155224fc861442d802e292410c8537145e0234183860b13a60b4c4d1860d0faa1efc522896b14861d8c216893112521d045ee8aa92896287c3bd90c3007e130229bc0170432291429b8a48851f2aec14788f88a6f005c6d386fd148d10b61368a48860f0c1c10c8017148a29242b182d3011a03cca2587270e82291c29b8546860f086400b8a45149202346d38a470e521f6c25684af088a268c4e9896b14921d8c4988929085a2b545548bcf141a2ad411a8141143e0c9c87383910f1203b4183856e828312b4257814115b215ba10cc0810ac61d14046904505f252c427882190a56112417a82d30c2a1834305873d130626ec4f58a3b1456299c54783150c36025475e85b714e21e4e43b88e113b11cf6305860d0102158c3a282f909e214ac224842f05a6166430d8095009628744cd8963139628945478763125624d459f87b71c5219ac1c98a7722a20c940688ac506be43d4514466b83161b7a025c60b0c1a14ac1ce8767125624a449a8b3f10ae2aa45e787b716e23e240c5936f0f962a3c3e8880502c619ac18a8e1b0e6e1dec0258c108e6f0fe422e82ab0795012e3e587e70ece24ac41d8b3f0096176c7398ec1019a07bc60a46dfa6de32043e383f908b919ae3b389311a5e24ac59f8a351c523af43e3938d0e0631f230dc0810ac601f44ea80788c330fe43e346158432158c046904508920be43a294b1002e020427886150c3212744d4826a8c331d14295856b11722f744b846158c2a272c3b18929179e3cf424e89a918aa28a230ac745073a1d9c4948bcf1e7a12744d49261073a1d9c4958b8b0f26170e5748a388b6f192c3728251a21a1e149a942198ac60234822844905ea0be4217874529621ddc00b82d301021664524896b13a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d046d582f505f228ec524864b0b6e26a48868079093a17cc4d285bf143236ec0a983f71dc22212102c0b102ae02340fe8a55040a0b5c04083e31c3d0b5e822874505f244d2102c20514cd09469e88a6c840b29c400b8a49010227641f188e9166a2c740e0c49d1b75055e058808d1b4e020468581572962005c5248a6d1b4e29c431c93d114cd055e02888da816302c43cc414581020f8c1278078816302c404680810382055c3a0944b05ee23146d5842f0a8a051403c8017096e30bc2cb81051669051604687411b560bd417782f9085e029c2dd944b00fa020432792af221a1bb40bf875f134a0c2c53b8765125224d455487b7028a29dc3b2892b107624d43db892915522e2c9b782051336282451283f71bd24efa102c08105ad0516102830b144e481c1bb915b04e203b40a285808163023404081c102ae1d04a2582f7014e16ec4628dab085e151400b8a37146a1d8c318892b12662e2c5c3856100f209443ae84b7166a03b4058829b020a16fc153878911f2231e11583608ac328d403e80810ac24aba2a2c017145e287c18a839d0a8a29fa462c08d0382055c0fe8741002e0bdc05385bb147e28c4a258a21149e29443b18931073a10c418a892915520dd45ee863121520bbc6dd848b098a3224346803d042a32ea36bc6d71e6d09463a0879505ea094490a42f7811a055c3a0944b0d8207041698017208a192c21782f905ea1ad488686e50b6e01e424e817f0be61bb438781ed0ebe26942df830b02a629dc3b1892b10764b6449a87b712661ee44988bdd1a5e215c14782f726de1cdc78485ef07ee41ac1e58e9f05160e7c41786250bb61f322f7cdbb14250bde4e98a1f148628343a9906f09864d4460d428f945e36ec51a4157810201f404681c1051e055c224944b196e41d47078e0905ee029c3b1892b126224cc2f7883b15aa2e1c51c88c5269a4e5c65482150f812316535944b0e4e112400b8d610d1e127459a80ed021645b41ef45ef810201f404681c1051e055c224944b196e41d47078e09098e1c9c17b80a7002e24ac4988ad50bde18e4347849d101f2cd42bf810b0b2d17be47d883b146e27945319397195219fc72b8a1482af070414782f70102055c51c944f14520c543b184310a8b24a455482d786ee03b470f415782ae29fc880415783820a3c17b893115aa24ac47d808d0102029c03e815705ae203c2f78cc9093a2afc59a84c71c1215122f7c929155224ac42b807d0102289c18a839d06ee03b459a8c5102a6482c2f783cf23820fd43ae8ce6901f24c456a8a37143a33241ce849d101e2cd41858b1524650b5e4988ad5125623ec053807d010210bc3ca82d7263e332424e8abf166a131c9598545962a49f45ea8c8a85af029c03e8081118e28da0abc93115aa023404088c5014e0b4c03e8d6112e226046d5842f05f20bbc0ab8cc9093a2cd42bf8b15022a04ec09e827682af24d43db8929155224ac5c5897b13c626cc5138a6305ae0c541ce8965190a419437c872b113a0dd462081ef090a15142a08e6b0f4630440ab81e307f6064a4c0c08d010224c456a80a700fa1c9c16b88c79992127459a857f162a231c08a497192562e2c57448c5802e291451792cb143e0c541ce876b101f24c44948ad5155233241bb849d13010bde14781c100fa02040468017208a1d14217844905f20f8c6288b350b0212742cb9135101e1d8c4988bdd29321d8c4988bdd02a6231417b84c2918b29dc3b3892b1716215c5748ca311832764509480f82a628bc50f839d0ed624ac498885717ba328c2618a0d05ef00f41db9160851f07040fe807d0102023400b8a3f14a628c414780a714a250bc3b1893115aa2ad411a82f708920c1c4078a0e860f1d8c4988ad5199224d43db8d2f125620ec4d389d712de0c3c1d1906b1d02129421642f794a2294c00b8a3f0ec624c456a8ab5046a33246978639285e288417b8307141e0da6117836906021d421b4c27104e60edc02043078ec624ac18a889d0a5e24a4554885713ae25bc2528da885ef50bc5b48a4e851f28c45298017147e269c4eb896f010241143a2842f08920be4510839d062a13c43b38e95149e24ac49489350dde32148328b8b10ae2aa43db8c41091a121470d8c5121fa054c8e783cf07f630420e0c799088a0234a588da707820b4c03e8081002e0da40e088c1060e0d948ae83270e4e32dc17b828f07e604d41c88b890f120e4c076807903da1d9c495893112662e2c59f88fb1a5e2b545c392310ebe042c2de80510c5e00041ef84c726da1a447c7823f103e3ae441488c51a7650144ff48c59a5e284c8a390f7060a2a2a183c8c1011a0da46d3808114ee1d9c4988ad5118a342c18384451b561c9c040808d1b4e342ca58807d1ac21a3c24e8b350afe045435f88c7827604f46af48c5811a0da453b81c103fa52c4460876712661ee44948aa912622b54697892b1076369c169896f13ae269c5298a0f144218e4a17830d0d1e3a043b78f21094a0acc7e08ebb0859230604694b1088a369c0fe8a511b561c9c0408d0b14d60b5c183c05100f10b5e5b48a628383005c0468369296211146d381fd05a625ac4e98a3f148a291c9028a0d1b560e8c5ec872905ee24ac4988933126a20ec56a8b870f6e1a3c904849d166a03b41838365021627344fc83f5226e07940e0903109c6) (q (ReplayFast.packedGroup 6 0xbd43a18157849a44d2099c2f7016202340ab83a70746072422581330b86285a099c017026616ec2e1cb95118a36622ddca1322e61d8a0e4c3930f2a1d0c981917b12ba27ca099ca43141a321410a813282af005c17b8205011a02c43b38929179e16ec0e4844b0f2a1c9c2e18157118225c45b4844b0ece24ac41d88af22f6284a457c30f07ee2574457497194a625c48bd8a1692e3279c4bf8453140625761269192918300cc017908b134d170e51c8b69146916ee00b82f7040a023405887430f2a10bc2dd85c31182231600b8b95285a04cc1118bdf00f523063b389350f6e4dbc281892b10762cfc460897f136e294c5328a170f82062c10d830f20d630fca14938a91831d9c4958b8b1a12140c3b389350f6e24a45e7892b10ae2cfc5c5852b16e23e244608783a6de0c3c1fb906b19464e2c9cd8b5301320c0c31f86411521170e3b389350f6e24ac42b892912d6268c51f8a471486321410a85c3141a04ce18f8b95049a49dc96783ab178a04cc80c826e8b870c3c5b283f71e4a1e0c6518b530fc23b922ddc76712562e2c2e18a2e83931d9c49493d3012236645a781c88a431f4455980f90a410bde10282f7011a2f0c17a87930c8a1ae47e28fe50b7616fa3c9c6450d723f142df816716ce0d341ed45bb82ce2d9a17bc017040a0bdc5248a5514e228ac5338a3b0a560c5431987928acf182c79e42f7802e08140468bc30eee02c42cc85670b7606ac46289b713ce294c51c8a2914ca513c29584310ece24ac4988929126a2e2c59f8d2f17ba2aa45e787b71c52062c17b890d862a10c42958de3189219aa462c8c5073a42c451286330ec624ac5c58bfe918b1a142cc8767125624a449a8b3f10ae2aa43db890d0e4e2da45278a35135e28944bb82f9118924363b389350f6e24a4554892b10ae2cfc04686850b321e542178bfd149e28d44d78a2512ee2316295818b062a0ddc1ba8821225e03e414282370c7e3ab41ea485d8ece24d43db8c85188224ac5c586ef0cca1be49b78929179e2cfc295818b16d21f1c3968c49151d16ee84191770022004c86b93ed062a0e743b3852b201a23322b3c96b13a628fc5178a472596287c5218315073a1d9431986ef125221dc55483770aca159c42e4545947210c451443e9806600bc64989a685f30fa451241c9a2ee004400990d727da3bc429581c9119909ae8f1848b1425081604680b1040a0d948ae83270e862a340b989c112b9081604680b1002e0814223826b0c8a1e3c09286b9238d09ae10284470162005c13581458e4e1d0c008814484d7005c2a288c504d60be400b826b05ae1514102844701620e744c08017118a106c190858f016224341f88e051ada25c41ad456198fe13122a2c0170162081421784470a8a09ac17c801704d60b5c0588205085e111c2a28763126224a46978bdd179e3e3c784856127da293c53289771426140c2958b650b6f08642164561802e02340588205085e111c2a2826b0ac22b3424585c7247d158622380b1002e05141e1c5b7065a01ea135c0170ac2231420d83210162081422385bb2252140c21789ad130626ec4f58a5514e2299c152852b0c6609ac4ec923f0786183447585df0bb6188c1c98f00935b15842dd80b1040a111c4c0d129002e0234462841b064252bc03d8af5255205d42f8822b21720d4c53c8971876e02e44b845618b76005c0588205085e111c2a291290a0615844c189bb13d629545388a6714320a9413589d9244e48fc30688eb0bbe176c3118f008ac3005c058808d040a10bc22385450ec624a45548017085e15842df85c51746171c359923f046a122c5129049142516ee00b858f040a111c05885bb0642106c462890d07e238146b6835b01720e4c1db897192e21d8c52a8a7114ce0a9429586330dde2d224b8c92b12662e2c5c393e113b24f7a486c32102da05d40f391f304ce09a41ae90cb01c9231620d8321149228fc5238a1f14861d8c6428933042a2e1c392cd6d06b602e41db802313f116ee00b80b1011a081421784470a8a15842df85c50b8e23e42f8923f0552137c01082a50a0629dc3b18cb5125624c449a8b3f17ba1edc784848b149e277c532818b0c1a1cb42438ab68ac3111c0ba83e50b6e3b8c53b85608b6f479c03d4561a436255c5fe88cc8a8b29244b589d3134628fc9e98a47143e290c9ac8a0d0ec6140c377906516ca24a459b84891552424c64042f994e2524c53342f79f1e2e342458dbb176a128c8f74205811a1e543a18727040a014417a817329510bd632286b91b2908160468d0b0162005c0a281730b7e2ddc2e3923f03fa0a943b18a7712520b5c554820503b2075c7f5905d01da4e8c8a342d7a1623f7a152c48b14cd08163b188d9126507f65248157948e2da45214145a7a6004c9f69493119902c604680170162046462290450e8a0bd43cb814502ae192c65f92150dd61adc3b68d9709ee1c942c085bf00b637520abc0b1011a051400b811900fa3114822844901020f8c2c0876d0b161dc4020890c828b005c058811901020a92058c7990162055c04681fd14aa01f40408205289611243a08cb720ea0512102c1fd0162295410287411b560b5c323870f24290b5e058808d03fa29540ab8a3b14560c54218820505ae029c00b87411b5601f40408c2f096e165c59a813b027a243216bca67002e) (ReplayFast.packedGroup 6 0xec44fd40c1802e040c00480b1088602348ae942702da0824393876312622b5449f8d2f1f1e1d1c281851b064e05945238a1707460304132876312562cfc797852b136e25fc4988ad51716358453288f11c5250d49cc4165802e040c00480b1088602348ae942702da0824393876312622b543a385030a360c9c1e08599156a08d409a8391072603b45a582f70182483c3b1893115aa18e49b68d2f01ee24fc7c7892b167e24d4797874b0de64e6460887ff02c90bde00b87631262023417b82658ebe09942e242f795aa0bfa104c0b1011a45743a385030a361c9c00b8a4514d64ecc50a80c105ed05b620d90c116ee05b40ba8615186a082415fc2bf05450bde3b3892b167e3cbc4988d2f1366278c4bd842c81831d9c49987b925fa171c54d40098206005c0608025145602c404681c100120e4c913839b14322814190841b245603441ad822300f5002604680b10206030400b8025038229545158a71001223bc5388dc114d909960ba924e8013140c00b802514da29545c58b3f04ca0bdc5e888d526fa002217bc017149214ac5368219001300242c9884a817b08bc1db835a801328641e08017149227ac4dd89830eee02f45338ae3085e00240bf85df16ce1e7460f80b911f208c46b640098e52002418c83170b7623dc65687b7122203dc3a58eb10de60c0c20a845c80131ca48ee8375000e002449f823d1d6232b448880f6817b106c19087290c7227ac4c186ef0cbe08541ad83b7140a079405e8c2c84cb005c5368a5514920c349fe41c18e8e327c77141659e5e05944b440c18206005c0608a4714a628a4a278a6b0ece24a45e781c1039312bc2b341c1802e291c3b38929155224c456a8a6b038236cc49f81c9047a10dc66f41c98a5624a45e78219125629ac4f389b712fe2a3c3cf826512c9070600b8a470a561d9c4948bcf043224ac53589e7136e25fc04687270e622a3c3f181c10f2a10bc287868d0d1215c41b7889c83831d9c4948bcf061a099489740c18206005c04680c1014e07044d38a3f14622884a178a51060e0c543b18639141e24ac4988b8b1a5e2b546d98ab5265208d41b48a4e8383070437e876312562cfc5b889350f6e24a45e789311a5e0fa429589e3146e289c410931f073a0864036872d031610b20e0c96b13a6268c5228a2f143e1ca4260806d0c161fa2060c103002e02c404680c112de275c4d38a3f144250bc528839d0ec624ac4988933171634bc56a8b8719922ad411e80f70392140c0e08a0f0642106c684822f1ada0d6c05c83b713f6079409580f1151e44b47378e72838350bc5288017147e1d8c4988d2f01ee2b546d9892b10760e744d389d712de0c3474081c11d3d07263a38c9f22ed070600b8a3f0ec624cc3dc8929155224c469789a713ae25bc21c93a3037a1dba07bc3050d0d0306060841b0642040c00b80f714f61dac4998b8703920fa420d832114f61dac4988ad51b82106c1908a7b002e2d2c3b5892b126224a45e78933170e072429589350f6e34bc59f833307821ddc058808d13c6289c0e082190a0616dc17b818b0e961bcc37a84151902117217bc41b064210bc17b8b7702fe05d411791f28b6f14ac3b58929179e08644f18aa9002e2d2c20d832106660234393872d151e1f543f18b270f2a10bc2878241045e0c5c1ad8ac9076e2802287c76b12562cfc49a87b7031614ac4948bcf04322aa44988d2f06ea0dec18c80f5019a39cc2e385db110e081664087528393106c1908a1f045e1c9207bc0c10206005c13683e9002e09b46b0841b0642072428180f7073a29e485890f3144903de37e876312562cfc5b8859908360c843bb8a63190a03dc10a842f1ada2ddc0cb817523e507263b1892b167e2dc44948bcf155224c456a8d2f0a5616646b08777016202343a381c1193e1ca46648ab51636420c9f68f8f02820e746d9823d01ee3bac40b861a83831d1c64f81288183040c53b808d0ece24c456a892903822f3c460892b167e34bc05881c90a060814060850f0dfa2852287c76712562cfc49a87b7031624c46978f8f0a062dc44948bcf15aa143c5138639127e16dc3a586f30dea32049cc8bb71d3916de3b389330f724df2287c18b1f1e2dc429585b681833e3c5b8852b0a1e086417b85df280e1e7450a80c10b7724fc5498ab48a1f1bf451342f79f1e2dc42958219086e2a3c3a586f31c81081604680b1020629dc3b3892b167e24c46978ad512522aa45e781c1118207242818b71126a1edc49987b910761c9c394872d1ab6278c513830d21262a3c3ea8b27040a1e542179049187e090473790310c5a11643a942058d8644ba0e4c747193e1bf409441c1802e308207bc767126a1edc9b7892b167e062c5c583c1190a1be442e8c4100d2183407b8e86826708f4870410385ee0814046813314aa29c408185bb0391040e04680b114ce040c50c917b0896170a081ca3b002e292434280b1011a1664080850f07260e8450291931dc61d0c92d89d9179623a40818037163a070463b450f87ee0c3c98b89eb1376260c126850f1dc6464c2298a048a1f0fdc4f589bb1306140c3a18ca72926276447088eb1aaa2c94421850f262522be49987b912522f3c3068e8b035e18aa0e4c33502ae1e4c5804133826607242ddcd3d05ed0bd619a824d02ae464c58041c982660bdc102808d0f26))) (q (q (ReplayFast.packedGroup 6 0x2c403681290382072632786db0dae4684a1188f88383053c6548a3713c628544318453076228020a7cf2b00ed049600b8009011a02c4025806d0ec624c456a80e301e61c9c9498a4281e70234058806d014e005c3ca9213089604a43b1893117ba09b400893d3219222ea036d1cd0e72192c22581248097002404680e3002e03cc39c80a7168200240798739002e038c0a783e90ec624c456a87270d8216640258a271db22892025c76312562cfc5b881c9062a14ac4948bcf043224d43db8aa9126234bc1ce84311ae64dbc0c5804b14c638a43d8806d046e07045b8874b09a61c0c72841c98a561d8c4948bcf04322aa44988ad5126624ac4e78a37146a072449f90e105fe2a4c18c90be829f005c3b1893115aa1ce4393896b13a6268c5178a1f148a290c716868f095e1302079c0e3001202c4046853701e6053c053826304db191c45442638ec624c45ee82631016289a131c599002e038c004808d016211348078e650ec624ac59f849b126a1edc4948bcf155224c45ee8d2f07d2171426381ab085e1b041ce936f04c6386c025826c893749a480f80b90b8e1e72136c0b1089a06ac59f8b71107616640e081ed046e4d5c28a4263946e432451a414f81c60024058864b029e1c3c454934f2829053e004864b01e614ac29b80b101c61134217826d143a28943b1892b125224d459f8bcf0f6e38a40a786af0d5a127479e860b04c629dc123935484c7272c4b1899b0356062c640938b250628220a7c0f30012038c29b842f01621134136876312562cfc29584b5001202c4071844d0c9626a40e3801704c2091c131858f029e407c9aa85c7287909b61ce876712522aa4325826d062a0da2136c39d0ece24a4554864b096a26a411a90492506282a079c08d001214dc05880e3089a403c2e284c7035610bc00b896b13a6268c5178a1f073a0c5424d8a450ed624ac4948aa91ae60ddc11e823b01f203cc4f8860b0aca130456c868908ee11e4788826c89571c3c9fb934f1151126e3258017143e28bc18a839d0ece24a455483699ae608d48a0404b873a1d8c4948bcf039224ac59f8b71155224cc17f8e1b098208f4346804b1e790bfe2188437151e1f5444887da83832cfc5b889e3146e289c98f8a63073a2cfc0c588570a5638a448681c10c6a12146468477176e12a464041c1862a0ddc07c87a7038220140b1873684db11fc52140e3801202c4046826d05ee038c39f84db15fe17140ba88da85ef0c1c771844705fd09b63cc8009016202341b4830704da45dc22382f6860f1cfc18342f79f161e548bb81731bf20bdc03b86dd17110da61b28443064e3e2c6f391e1151a23e426c81730b8109b6046800906d209b4323878f05ef126c573426d80120da439f872705ee0234058826d0ec624ac498892915aa2f3c25584470a1e04a2255c08d016209b425582ff0a1f24fc59f8b710a56420c008801327da072410c889f0c624e9487044ab85fe04a21b4c08d00120da43ca86470e1e442c37293771e090da60468c9f00120bdc058876312562cfc49a87b712520fa43ca8369060e0234885842f16e22f3c2958777078202c44ab9083243600443188e2903920e7410c889f10ee062c1868c811de2117487184150f160aa447c4369993e09b4094830789b62a6c9b58785052e1b9a17bc0b1011a005c17b873f1bae4f4c17fc1731bf201dc5668f031ab2126a17bc08d0162005c64f879527a6136c54d85c50f0a37c2136d1cd0e72192c223812509b65284a0988968413524c53441c18f9230443d1852101f23efa0b6c0d128b1040e05c945880e71e542258cf9153500263cc8073002e02c40048103004a02348ae81c10a360c9c1328c7882cb0eac03d8223048a4b3c80c827081831d1c8ae407380120d940818017016202342cc80c1014e01cc51f8a53285e29445188763060e24ac4988929141e2e2c47d8d2f15aa2ad40b2850302da50b4255416d94a603dc31c89a712de293c8f786ef190a121487e9055041105963a3944922ed01ce00b8103001203040b28365011a02c4053816d0a0609b417b8a3905fe0da403984ab87563ada1b4c009011a040c0608165016205b413682f70ec624c45ee877a85ff279c3b1892b167e2dc449a87b712622b5441d8b8b07d2285c3e083a307ee12ac797906b042a0bfc9a6847924ca176c3118ff885ff3584917873c85ef16641b285030ec624ac59f8b7112622b5447d892907d214ac31c8729156a24fca128209841221da136c01702060024060808d014e291c2a3826d05ee0e4ca168eb685ef005c3b5893115aa3082104c31d06361e7c005881f112a3094142823e82db1d1c3ca844b24262a820b2c08d016205942818017148a14ac5358a371366278c4bd80a70ec624ac4988929126a2cfc69787b702da285410482f706d20bfc039850f0f2a10bc0c585670e96320478c4567915e1d8a039c5c711f21e140398cfc8a1f146c2de42ff8e4e1cb43ca842f05fd0da618f8393216650b4117924f1f06472a17fc9350f6e24ac59f88af0cd50bde18f84e30bb600343ce80b9136908265c58d1682db215c41d8a6b136625ec19983a3061e1e0c83d8433110505963a394490251030600481030162023400b915d08860c9c393942702da03045078a3f14a629445ec893112662b545c39209046a04d41c880ed1a76) (ReplayFast.packedGroup 6 0x1fc259812109aa4412025c799029e0024046804b01e604dc88381c109b6191c79c41c1811a00240a7804b01e604dc78d807f0162070455f918f09aa4dfa0e0c08d0012053c02580f3026e04f405380170a2e42b42de413d80fe12cc09084d5157d04de8ae83270a360992079c14f001202340798115a20e49046d540f3801202340a7804b020e2cd402880f3027a041403d41078a3e145ca3e8daa81e712cc3a191c88097053c004808d0162005c025873f09b62dac54e8f8b060e44140a985c711f21e1421781c9093a0aa4373827b0ec624ac498893310ae2f743dc828f020e290c1f1862c8097005c0a78009011a01fc05881151ac204dc0e09107014e36ac21781fd098e145c59a918f01da042c3b18165125624cc49a88fb170e1edc15383df240e03cc394899d13ca012a0fed0171c1d07060468137029e002400b915d0a3e203a09bc14f0012023403f80b1026e441c2268daa826f0454004808d026e04f600b85971f2d04de0468009022a005c8a98763126224a45ee8ad5155207f423b842f03822cd42bf80ed027a04dc9d1826b08360c841ae41c1802e1274a4c8cc9038111de0a78009011a045400b876312622b5435f8d61016236ac393851f216a1a4459a857f046a04ec09e917083fb291c522872903f904560a7800901623f1c2598743166a04548c7838722d50456004808d029e12cc59a80ed1f8e10bc00b807f17860f0c08a86670a4e43ec90b8acd0b8a24ac494893311f217c43c484c711f62aa45c3835307e220041ef827b07d2426c9d191470da10fa698a8a1e878712cc59a81050785053e3cc808d0162002413683e9029e074470f414f811a02c400483e904da053c20ec1131c3d07066dd8a62829f07040468017001236ac058814f04da10745ab80ed02120b1c8a892171ad224a4499893515522e1c3db82a708ee313c84d4477a59603ca163d283134a1b6c16393d488a74c7c903441d896e0fa604680b1001207040a7826d002e473439c864b00da10bc0e8901f166a23e42f887890f0a1274154849325064fdc53b8767126224d45ee87b707d20a3c3b389350f6e24ac41d893117ba215c7f885ee87d328bc50f8a43141a306c1f1d06f18fe130a1e5c36523510706004808d016209b41b481c10f310da60e881cd19662cd20e0c08d016200241368dab0e8e0704138d19122fa2cd46c990750075070605880091b5602343a38727038209b400b827107c6314459a815302e21a9401d89a114ee1d9c49588570f260bfc1358ca308620b5a17fca39292628d2138c0b1001236ac04687470e4e070400b8a1f073a0f8c59a849d0d3e1a943b581fd150a24c2136c011292d053e9b58297083a07140a7866927a9070600480b1011a342c0719496829f486c9ea40e382e63142025d451228d00962bf81090b2d0026058808d002e0024071804b004a473439c864b029e136c6f994130dd6263435a849d0f32136c375827b085e28ec00b8a4904c607243c28dbb143247fc442830f07ee054c958414f8012038c04680170096009405887990c9601b48e68ee3039a10bc39c8a3b002e29242e284c704c64a0c50c8a2b062a192c52a852b244e0fdc98b814f16b20702131c4ab14cd07061fb883b06820d0c59f864b13d626ec4c18e290266087410d94630b8e30448d08ab32076091c5e68476829f0c54423836882672cfc41d8cfb0a910496398813280971e64004804b024a191c3878df4824b0234058800901c6012c0e4873f0f2a490421780170382029c092876307d224ac4988935171620ec6978ad50f6e053c4b789d71462293c5078a510c620e8c741938b20d62ffc3a48226829f005c1f4808d016207242818263011a02c4281873f0f2a10bc0e4876312562cfc49a87b7029e2dc44988bdd10ae20ec2cc826d2192284a136c3a3061e3cbc1fb8c1520d64e2c61f936f16a60c0c0618e9f151e07c45be81630795053e5b8852b13c6298c9d98a151c52062c835814e84c71d8c4958b3f16e214ac4948bcf12622b545c583e9139e28dc51a8a0b1c520e8c4788f2f182250c47e6831325422acc398893e83931cfc26d87952482496c03f81c90dae2a742e286e70f12482c43083608393136c39f807f28261bac79588f910c214948ff4125945e1d8c49a87b7125620ec2178a0d024a03cc1d1830f07ee4e2c10a83b10686117c1808271017207641c3858f27c50706004804b0e7e023426d864b1e71041e94385ee81e7283479289f88097002404680e30162012c51880f300da029c3b1892b1076041c32389d11d6a395c5074107802e012c51f8009011a02c4079806d14a21d8c4998b8712622b548bb844b0f2a1c9c52790e1046a43941c8838901da041c4fd8d3b0756283a079c04b01c628c4004808d14420c540798647073a1d9c495892910762aa46b982350382029c4e88eb5141e08548b341c18e7213c2079c04b149e002407180b122ee288400b8763126234bc4948aa901e6294456a8bdd14620c540d58a3f134e275c4b7839d1ae636ec24584a50d1a44b4964822681e73304518404b8012023407180b1009603cc00b806d014e2d02092ca2f228a2832079c00901c6012c079878f0249053e640938a824b0024046804b0ec624ac59f812516e20fa44988bdd01c603cc0e0826303923c7c0a74263816243249f641c1811a)) (q (ReplayFast.packedGroup 6 0x159e00489da8acb001c04c91591f5a141c26845478c0a002451145379ace157424885fe8a4b1e5c516452389f617fa290c25912a1115e22b8a5c8a2b016c2ff450f8c9633a227cc16513fd13c614283cc89bf0fec30c44db81da2e5226cd48f219d135652b85cd1499134e19191e68983002424dc49b03fa28fa25ac98f149912ae0a6854d0953122c534449b83fa368a23bccb113f5116e1fe877e889b155493643e3861a0f8a214c40b2079070e7f68d1b07d9067e0cf81c303cd0da62c1857f03a60da220ec37321f50fbe60d8b851d650f8e1fb8e8f18350f7e7628fc88787161c183437380fe074c25b8fc886d343ec2ad83538bea1252055c55d233602ac183cfb316090bfe38090bc85ef32b45e888490d310b5e1188060858f08541a442a789421294548428f9486172452c42719bb229842e48a4a84d7190444e4265a8de1532131c1d304a1097e3b18b39175909460048620841329b455a8a70839307f40e4854a83fb14b42958a4c83af37643be41c99bb2172453041c58446091413a408f874a0c4c04741c1842a5104317866082a303841dd858d224a05420d2c8ad167e2f7446984c518fe18b20bbcb9f069505ce2e68cf082e3090440f88250f3e01bc29a860b095215aa0b3ca3317b628420b2c5332111053e3c6878f03ad05168bb812913ba14cc3028bf7094e3cb209ec0090dd6083c7069087010201f48a441378afe160c30e861f016600dc6cc87411311048639f8739096d04560d881af06ed03ce31f889c81c700f426240b187362812053cd99012210a2046c741289501ce35c8fe480db4bd4110404b8022004c46640258c8a470200bc2870799002600b808d0162002408c8c45009600948e687390c9610bc07186b71c8637ac039806d201e39940538951238216fc2c08493042a171c2c5867b0dda35a40798115024241f477c8d7710d651fc6e84121a6b6282a08aca2f2706003c50640f39496336451e40e38012023400b8119004a1ce432591cd0096311405880e3201e399408a85bf0b0203cc3b686ae822b005c00480b1011a0464012804b01c6029a079ce031b2e263437240e38c9601b426d8df328061cea053c0170012023408c80250e7231143914025811a002400b81190096311401286b70c8a319c3af85bd0b8a029ca4140c1a4aa2502039c0170232191435b948d00e62c0c7958e7a814f005c00481190096009435b8c670c8a02342de85c51c064f940b3845b00c101ce00b8c4517860462012c017001204640468073014e0da468882710096005c004808d00e6344490c8727188a009400b8009011a01cc688804b24321c9c03f8c4501c6045417f40a7814e1e3c0608017011a0024039807f023203cc628817119b61aec54c8cc481e700240398017023202343558cb30396510a060c0a70e4e012c004921900e6005c622808d018200962e392fb0b7e3c540a984c701e60092060c0170012012c90c80a70e4e01cc03f8c45011a038c060811581e6054c628410788620e541b940f3a4320b5c8d1820914e5038e6838a4a814f01cc0468d1080e7005c0048c45023202c404680a70f1e01cc079917480e7005c00481190162012c04684f9188a029c226878f01c631dc039810724b6148c03d84d50b7218040d280b7070e1aec3594107802231440838e0e80e7005c62285bf0b7a041c00b8c4502321aec0394107802205dc26f40e3802e002462280b1011a029c22684b50a2e496c707825f0766002400b8119071a1aa479540c1a40628d46ae8a3c814f002400b8119016202340a2879480971e5c0044025948e290c49289e480131e6402580c11476005c5248009016202343bb8025014e3e2c39f84db16d62a740e4842f220a054c3c28a19093a12cc37383f7061e52049ff827b25d236ea053c0250182012c00480b1011a3b8c053806d0839029e7718a3b002e292451580a7166a04240e88a051b560b1ca348a18814f28ec5158315096e3b8c51d80171492473439c864b085e074480f8263166a17cc24e910d250609ec50c8dbb07ee4b9a012c04b018228ec00b8a49001202c40468025220e36ac2178115027a029c0718b35231e042c5028eab02ca2862071c13d014e045403f80170a2e16f485681fc804b012c00480b1011a3b8c1b48dab0e8e0094089917d1b26465446d40258096023400480b11dc60da46d587470e4e29c4060801701c6299c322875f004a19141b48dab002e1a7c6288b03238205c491040e3802e524c52440c180960024058808d01c61e64221915d002e29244f589bb05ee29c406087430a36147c53685bd0b8a2cd42e388f901da042c09b8a0501ca299c17e86ef27862862060c32722ba3b8c0608105a2fa015a071c799009628ac00b8a49001202c404682f701c601440908107166a03b40a784d50a3644dc9bf829b1b5607140ba8105085e0a8c50283531432309c4068d3a829f01445d241218012014404680b100960bdc00b8ee31a1600ec012c0251669038e17b8a7114ce18cc00b8a490dde038c59a812104a23b8c0768a2b002e29247e383c3085e281433390fb073617142df84d511f20d4c50c830d1a761fcc5548376824303b400b8a49088e2b3c0b981090e4e17142df8b77140a131c3c48a1907de34ec13d87f511f61b3a071c2f714e218cc00b8a4904a212cc0718ee281e7) (ReplayFast.packedGroup 6 0x4dd40bc8cd7259e02e4871904f1fce079416e8b9727a906f61c28ee3002600443b18929179e06e448a849f0012277457c81bd1de208ac2108cd706c24b3c8278553210605946bd9176837b004c00881b9122a2be41c28ee30ec624d43db892b10ae20ec02a87890f0a06f47f888a4837b1e24009801100b20ccc00481b9122a17d426e85f702f22be41c28ee3093e194c4ee803501224e445d483f100960af479985f3077d06e600489dd0b9200244ee852d070a3b8c02a80130022227c433802b1b3202440dc81bd12122a3445280a7169e0e8c02c83f71ce61d9c065892b126a2cfc41d889b113a04cc3db8549288a30fc2d5846d03ea13941a341bd8022004c0de88a5062a00244ee83851dc60e740dc852d00aa227c433802b0ece24ac4948b3f16be226c44e8aa90a924f5c2d685ab0c5e17c42368e1b098e139409481fb0c6218e471b93ed00960aa438782a0837b0e14771839d001227742968013002206f402c8e730ece02e44958b3f16be1524136848b117506f60de906d1de20e14771839d037200244ee852d002600447398767017224ac5af826d11760bc446f841b2456326482742f18a5a418a136d06d1de208bc6b693cb06c106f61c28ee3037a303c66e41bd870a3b8c1ce800913ba14b430d877707820e14771839d037200244ee852d00aa004c008889f10ce00ac30a8e8117b224ac49a8d23113622743db85ab08da18f43188c3f09ca0bc41a341b98012277429683851dc601540098011006a36640dc8909151a229405383a300b20fdc4f68e730ece413c05c893507621edc8a581468373004c008800913ba14b41c28ee300aa227c433839d1ce61d9c4958929167e2aa42a481b9114a1dcc18a8e1b037a025c44e85f108da04a43038a9283730e14771839d0ece24d43db8929155224ac41d800913ba14b473980b90026004413688df00aa0f04283845f08ba061c0d981b91882014c778906d083610320dcc00913ba14b41c28ee3167e152444d839d00aa004c008889f10ce00ac2eb81b918221f243ff87d11efe372c2348ba08baf002430389dc8a0f0f041c28ee3073a1d9c49a87b7001227742968e730172141c00489dd0a5a0e14771839d1ce606343b3892b12522aa413680550026004444f886700560bc430381b88a0f0fd402a840705623bc48368463081b48ac0f2904e837314b459f854911363a6c27285b11efe02640dc880316fa1e8c5478ba1046e0dd2178c39d1ce606343b3892b167e15244948aa9113e219c0158415182201648248e9d113a07ec2368ab284db00244ee852d070a3b8c0098011113e219c01585c512562cfc5af889b029a15242f3937b16da1de43be8a8d057213ac60887c90ffe12647bf84690a0e2e8426886c51139015600489dd070a3b8c0098011113e219c015842f05e233742e2892b167e2d7c44d8055122a14b42e9837f0bce303c9bd87790a920fd42068ef1151a13ac5c08c11086e10e40a987d11f5a141c8ac4055870a3b8c1788cdd00aa45dc0048013002200ec6cc8be1129a09b4827860319310bc602a9177070a3b8c0098011007636641788a8d073a1d9c49987b90bae24545f0826d0bb31c2482745d7870a3b8c1788a8d073a01548bb876712661ee400489dd0b92416c13642f1870a10bc7718d990026024400888a505e20e3c0538391076201641fb85d680ab10bc00480130022015446f86010bb2029c17845d99de2004c00885d916ee26140bc819b183d180600980110c02229454684370872004c0088059070a3b8c1d1800913ba14cc30c861b825217c42864619951a004c0088059070a3b8c1d1800913ba14cc44f886700561d9c4958929113a2aa45e7863b0c7a2c5c547879f01f2506a30ac38516a23b8a300c013002201641c28ee300aa237c2178d99012250cc1fb838f07220ec42ebc49f23b5015600489dd0a6610bc1c28ee3002600440158d99012217144958b5f1076015445282f107fa41f41c78b4f014e0e4c1d8944500b2413c15b889d1f7217c43cd812880ab0e1477185c512562d7c004842f0026004454684370872175c02a85d980260044778906d08fa05e402d84191b79175e1c28ee3151a0e742e28929179e24ac44d883b16be00244ee85330026004401d889f10ce00ac04889a902522c5c3e886011de217641fa840d081e2e0460881530bae16c427387788bb3004400983851dc600244ee85c512562d7c44f88670efa17642eb893d1821180644f886717e201642058a950bb2175c1a082b7182117ce009801100763664299852d22ee2f8448a45f18c5e004c008803b012226a4358804b0d7218cc45d43998c8a1ac21c2c01300220e1409485f122ee00244ee8605129e2f4446a8625129a408a1c2c013002217c48bb803b006a02441cc88bb0d762bec359838500121c9c37789dd0e964c2448883b3077a2f448418165209d17c62f8876d002600442f98035261117ce3b885f1802648d22f7c60519e1171600980110ece29fc2e1c3a3014e242229ac05b052e4432079c53501e517062ae84fb1acd16fe07c8ad90d2a1a4c3988e70857b246c15e826e8b7b12a47b18a608b771aec18f8b95230a33122dcca41091629841388fd28b6f093435c8645291a055c83a949d0652364c70892808b2713ec1b092790aae17ea2c7cd010ec515c626587330d95)))) (q (q (q (ReplayFast.packedGroup 6 0x141c3ae8ebe807717f401d45078b162a1c2598e6103aa3afc57783290656141a01dc03b0afa364a462c75d1a4e231246dc6bb0766236a2a3c547144123e62c683bd1a61237e35d83b30a52010446dcfbb17d20b1411948cd876634c2462c64d00ed230602e8d9126e910961dc8a8286b3068c1658359084922ee3158ce3191d0a8e1f8939d0545219e67b88668e173764385477b980215243bd89fe915f0b3ca3f8a08915323544a0930f112122961388a11141a171450d903519a20dfa44fc849107a22ac138830d184e061444b840b00a60d0c5f8809710f2251c3cd87b71881225e5038c01149522463d78a069107281c5168a1b149651a451e4867940e286c6a28a4a90bb436c501484b8e7e1d0400847938f26284a410c34b101727644ff47f39016291a2bfca0114b629142bf87f30b921862407c6bd0c924712406c6bd208e530a405ca0314ba0d2c50b47f39402296c8cf8a148fd3434403b47db946628bc4fb834b14151f0626591328f6b1fdc09747b1894e3ffc5fb457f94b614b452243698afe160c1b481d321f61572086ca210a66288a05bc0b700ed00de0868036806b0c8420d8d6d07e202b40cb80348f272764506478398be24420fcc63d113a07e4349477b891627e23b7c70f0c8e33946c685928e8f1ed43d7440d83ca0e6c206473d9132240239dc0091c491c963028d1e859319141dc822f00e609e4164822f1a051c8e322822f00e62d9c3c3935e8e2f108c5b3432586460c92384c0db075a0d722c9c5930f151bf600485fa81ab035403b46dd8f2e09c236dc49d06691b5e3d781e50b3a18aa16bc2d706b50c96192807685c31af402082e08cb71aec823440da0121eba1d2c51d03a600421a4c6710abd0cbe668907883233c743fc808f865e01da014cbfb125620ec59f80c9074a1c0c014801917721d64206402981920e94014865b011e0d240c890268dab1cbc3a544838f3e120c3e346c586420fc2361c3151fea386a358c6e50a361ba2355d0b706aa156c354c4fb0ab91a9606e81a70ab51a7e459894e8d3317246b546878eaa14b4530885f14b112ae46a88d311562d7c25590f906fd19ae5088a1b0b8a14b446a88d311562d7c2a48adb24fe11e43768d0e8c4316e452c461b885e380230ccb3f0c2b234c3d741a58e020692015c02b14c518063dc93da8be72e2c59f8b908be3111c22280108bb3290451f849b20f2338c5fb45d7922618922e2c7af13e5035e06b807683932f44455849b03924b4a2e1c5cd1f3a36e227bc63b1cb907a6325873903d226a224fc64b09ee056424f45b78cca25da283c03b0d6a03ac03dc1d51ac501e652c8c8514b901de03b807b00f2004224fc6d50d5910360c88ec28733486492285cd02cd0e0e0048a4c85e344c46e142dda14a1e52166ca31062a288215ec3ad1ca5090e10d800500520d040c68eda83d3263437541bd82ae16dc126833515de0744872838c837300240dc86e50dc6421c02f815883730024388871302b2421c37541a98c3e18740084185805e00c4121899a82fb173468341498e921192094c44b0021029e0be81e9035102465de854a80b30ebc1ae405594062974514853319e1012e60e8a00806b0c8420d913b218100ae3128bbd1ad5004e6e28a428023004c008803b012200d49f681410252029c02a804b0026004402c83851dc61d9c49a87b7125620ec61f8857066600244ee802b0d0a06142998149151a2294a2283f7194622741a180990f35061602583851dc61d9c49987b9002600440dc8915007636648bb893717c217620a4c9291552029c1c28ee300aa412411d823d27462f3c00980110012277444f8867212603e44f887d2814f02440098011007600d49f681410252029c8418ef1045e012c0dc8915070a3b8c44f88670292237c24f8cd7209e1dac498892912662b545548bcf0f721a648bb8709126d05260098011006a4fb40538009070a3b8c3bb818520da1d7c3fc894d1245050635c839880970e14771801300220e742e140358012277401a8cdd070a3b8c2e2892b16be36e401a86ff19b900d61c28ee30ca6004c00881b9122a015400489dd113e00d4433802b0122127c3b1892b126224a449a8b8b1a5e2aa45e787b7037a012c19983a300b205243c586ed059a09b413782bd0c0a04e43e982dd209e0ec4841904920e6424c07c90fd028205c216ec0550012277400980111e4a059454688a4857b004c00881b9122a0e1401d8d99012245dc9ea8be107064bb2136c2c9061105260098011009601641c28ee307460ccc3b189350f6e24a45e78aa9125620ec3298055006a02441fa911f20320d0c22e845f068209cc13780b90606086c0a48dff209d05260ec8013002201641c28ee3074606e448a8055113e00d4433802b1b320ec40a490830d7e162482493a3022a1a148bb80f902e1012e1c28ee3002600443b189350f6e06e448a849f006a3664778804b07ea09b482783b701be4e840a3426d870a3b8c02a8c6480973bc41368309037a0e14771801300221d8c49a87b712522aa44958b8b0372245424f865300aa002444f803510ce02443c586ed21c6012c6f28d910e42321489e84e3042a229466b826f259e413c1c9908303ca310470d845f21fa0fec966426d837a0e14771801300221d8c49987b90372245424f800900be016c11584210e2e) (ReplayFast.packedGroup 6 0x1c4c39c8e43192a25442b282010c0606e43ca47138a5228bc4fb893f0c3e28e437887b30e2611e45a18a0a8fb71f6c5058c5914621e5c2948a2f147a002451986050ac91f6ea3a87770fb6377451a83331392187a3edc61f0c8a0c341998529145e24fc98383950efa2cbc4a08215115619fc23c89990b16323451845298f2e28f449f852914162fc44a287b90fb62702431c64b10c514a630f88f90c3e27dc2948a1d214e161c5468a308a53187c294861f075e23e4020831f06ba48ec16586bb22f638cc5f445298a5201da542c1d1022d29de4d28076927f00245428a328fb723e430fc93f023228cc51785c9153624fc08c8a770c3e28bc519852d13ee1ebc46a88ab0fb6040e081854a95372a6c49f8119153a187c3ed4a9d927e28bc08c8a331536282c2e488ab12822fc4a3a4a9b8c3e2a6a2b2c5c90c4a235446988ab16be226c2b247258b921c9254dd4c314ed2a6608883c2927f24fc1dc8797147a4c1c1de89f7001228cc2e6902f16652a360048a330a6618146788a858b9a51d249fca770d7a2d6c5188a77150a158c00487971466329449f4a8594ee23b46528587150a28c2545d45914fa01da4f1c5cd13c52a1651b80090f2e28cc49e8ce3129d2a0e817913094ef00245198a350c3e27dc3cb8a3d226227b62e6902e93c71814677894e93ab16343ba461f8f2e00245198a3d0b9a187c4a080848c3f00245198a3d0b9a28dc6aa88ab17a2275451a8ddd0c3e282c6c48479129e35ac51891b7145d275635e904713a102169878779260a502c11786ed0c8e02124e8c94f146124b606c87f88c3f28dc3298a3d1bba2a5c4a08d551b1211e44a287b9128634bc5e8892d145e28f4519874b1b0217344a7872714721ebc51889f71da6427c84689590bfe02e402f84ff09ea1e8437182dd143a1d7430e861f1d7d27265058a3d152a25045bd8763147625143dc88ab147a002451985cd1ad628bc47c89c18f5e27da4b8c21b12e23f324dcc74b0ea60e7c16d87d0935b122c381830505c6243c3a949a1864a0d824cec3250ebd263e1928cd48acb259c29685c90a961df40c685490ef213ac4e782b9182212643ff85ab08d23434035c52d0b5a16ac2b2816100d613424c4c703080e08747ec49858eca2d8454b49818626030c1a249718eaa1d647364969904a09024aecebd0cbe197410d848292af1b3c368872d0e564c9a278c0770abd10ee18a87a30f3e1f5421d84f0929b298c537885f14891ec631887b08b7f03ec2df49398d8224e244fc8af1aed04de004813685ef0e6c17b445388a628da445c30d2945050e2b1814287c70e541f1458f8bba163a01cc1cf007107a639c81e88ae318e42b84107861e041a433c3291705109619184248e130c7c38442bd863e0af2195c739195505e60048e2a81b30ca40bc407781b201da0b4c16900ed05be0b780768223044403b40d381a601da068c0d100ed05d60ba8076816b02d403b40af815e01da059c0b300ed02b6056807682f30cac03b4095812a01da00ac01502f1045e00a81168bfb0c7c433861f0c3a03ac2fe4867863e219c44585fd871617f493e8ca89117112c075486790ce04449278ca890cf05b40208081063e1604117835b0b2e1db48d3416da50a05b403b47f1844a0104137471387360324445466b8b924baa213c52d0ba2121c69140e7814e1c3c3cc408d810201f4128808c814f1bb43878e7f02fe00240b380a704e2039c102ca45148228fc30285d881cf09c424d80e705c21de44a08943128a22ac69787b90a96007421393870c1a181430589ab0409109e52689d7134e182430382058bca0812170ca610c0a295a073c27101ce1de417040e784e233d2053c1670d7a04f40048e7f0e261c3c3768647208e1fc43358271208e1fc45d88041076617e421388a5260e1d7c185832b01ce029c03e844b0c3e0c243ca82790e4e085459783a102fa27f23f8c271143629845258a070ec30d2c59f88d311211c463f88dd08cd71af482386470dda1c3c004813d02ce09c43b0857f0ebe0c2c3358a0d0d4f40b44fc466b915e09c43358ecd0d4e27844fe46a784e222bc641852d1b723a244a0894510ce18f431d88ab1092227c3dc86090c0e3b2c0c293870f4610dc3ea41678d7a0024388864702ce411c2c388ed07861d7c828813682cf32944ab8647176204f4004870f0dda25340b385330c0a24f446a88d317a22d7c76485cd296d059e4b989db14c226ac4fe86a702cd255e09e80091cfe05fc38786ed115e253449f897313b628445308a5b1356288c25a89fd061a102c0f282f72056528c43688d50bc210e42328d851901253652b8a0f09aa40b44fd493f8a6618140a18bd111aa24f630290790c5617340a24937929228cc4fb85cd0bdf14cc2f740c19422298451180c112d90b865378a610e4a295a0a2c1e5140d050e5fb8e4c827b0cfc190831f00121c4c73f864707724d7411782e11c0e1af44068143027604fc1b18ca50cfe0664926813d0e4e1d0439f814f028924962188b5c9247292c5208a2f16ba27e2490d24122dd245668e807690c73cac78f8076865b17f44318076811f0cb404742c78f161a0c1fa82c6921b150432e41e98c9624840f449098b8e4ed2480c719092217d4280457d81be49ba283cf791c161b8a0eac5c71da900ee1da858b1cc22a1c259803b03aa)) (q (ReplayFast.packedGroup 6 0x29a472788f9149516465308bd111aa41e447c827081831c9c0358009076a25343cb86a70a42164452e88f90de209c452087b31aba11e452c8be3168608540604591801218142e6907911aa234c5e88b5f113615bc2b58b39226216b4076849d02a61acc72186ad041a284c3ae80d1016d14863538009076a03a44a687970e0a1484355859104e22ce43ba83b924fd1c1651682e1140e051445d452180d60ed43cb80090d561c1452e8a2313fa148449b4705876a1e5c00486ab0c0a173468680548d5700244a287b9127a2d7c2b38973135629744fe86f1124d1a9e393894d00d603a41da87970012130408684290a66298452e88f913fa12d41cd81e5126e14844a08945187a1ee42178c468a434a9c6ed8a1107ea0ee44628ce88853294c52b84d51a1a25143dc87af11f227ea1dac727129a01ac07483b507c72334555824d073216443ae813b11cd0ed6035894d0e4e236c1d7c3b513a90e667dd8aab049a0ecc5f4875d07120b1471940e98f2e01ac0748399129a254c0208b5b001209c457183af14c2292c448852d11aa22ac44b82c911490ebe035894d0e4e03a41cc8ae316b600241388951042a254c020930502ae0b2444f4399929a03a45ad83af12a600243cb921904e212641f183990c5e10a45238a6510be29ca214c2710eba10a452589f91486431c30a4429893216f43bc89450f723f545754399a4320e643c987f287c7486413886a6875f25340748775129a162c0748b5b133a00243cb875f243209c418580d9011e0e6424c88af110622943f9842907c6208455740e981d201ac4a68727075e191429086ae875f0ee43cb800901d209c41de83af24320e643c986a789320f8c343c6870ef5126659f88ab11a625043bc889087c71a9c525439984e223a45658b4d12861de45308a1b140e0d2c52540e98f2e00241de839300d612643ae86450c9a179c05c80ad053601dc58287911416070c0dc80e9028a286c1f18a2c81d3486407487110731179e2c38d6724ba157224cc94d00d61c9c3578499160a092c0d4449980d6253439386af0932091c14d44998b0e01ac4a687270d5e1e5c0048d670aba13ec2ff84951d5234b21d7c3bd07722c24501800919962caa035c06b0f2e2bea035c77f0e5200245a0894d00d62cac501871f001201ac57f872916822cac5018a831faa162c4cc89ec80d71ca4004894d00d6280c1dd8c5913aa2a0a035c0091682047c3d780090e5229744698b5f226227b446e87b714062d044a694611672356c3bc806b037235e46e39251029228a41c98a8a80d725340048b410e521cc446a8bd111a62d7c52e913113da2ce46ad87790e0e1c1444d88ab13ce25fc39783c1075e294c3558aff0a5a179c0a68549283a304430487ff093216ac234806a875f0c840048a5d0c0a015409c83af088638e23bfc009168229ac52d86f115b6280458a81e514a2181429985ef0c4e289c4698b5f1136116c59c877f0b5a28dc6ad83f502a6110c5c04adb80122d0456d8bf1128a0ef43dc894d0012296c5358b4120f2254ca174adb94d61bc40048a5b168225346ad83bb18b22754528832f15b52c56378872900122d044a6904714022c541dc8b5b205e2b6a58ac94d208e28040048b1514b52d0666585cd0e52296a59ccbf1254e332a58ac5cd023e2cac58a8bc90b892c562e68b2b162a3432595ca1717e22c561d08945128e1ee43db872703ca462c2178b2b0f291aae1908b5b0b0e1d7c3558b14966b14b47c34b158b0e2b4c2ae867106c12c0e326807691b70ecc555824d02ae01043ae864d04ea09dc1c488db045638ca132cb8b167e09943304affa8422912564ca1113e628240b28ca1159125363cb894c95071ca4a108a5d0e4a294a4f6ca630e5229924a6c6bb129905461dd8150929b1af40048d6124322bec4f6894d0e52299452e8a03077a332c6dc885f11ca2504a10847917a2253c529908d236e02e46ad87a1150628a24a6cafb243227b46b08a6314b628041de894d1b7217344a1894511ca34bc3dc847920f2294484691b70172356c3d091e51507219c06949ed9506296c4f68db895071ca45328ccb1506297257dca6f0e5229ca100c6b71c7d06f60de820095eb2a9c5fb4aef82a616c2574cd0d19c23322118cae704622dcc192835c95cf0c941af4ae3811e242a02cc31f00b12b6635a83910e8604a22c9caf90842164a569c64900ed164e57c823113422be42ab8ad286930c841a48af90bda1e14118859306c22b4e9e2807686930c8460f8b670e32038492c83490ebd2b363038e54957f023c3af460f849245b4177826f044604420cbc1970029144639584a30996183c2884abb8e6249ea557c9fd01922902555c6bb17552a8634982e50d1d2a761d69002953743a43be4a8d8966305a505c365231a30624e4cc77022127069b08b948c2f14cc2e68c050ad5184e30b8613002109ae18b826a927f03645e5415181be16340a89038802b4bfc0e580148fb71cbc8848f688e2702747b7470b83e6087a30fcb5f152d16ee205837e8acb1964830452981921c2a100c5bb11bd06f61d981bc8373002451981b9143a14a4517893f0c3e1e5c51e85650c0a28c401d89f70f5e234c5af80848373187c35d8797147a14a4517893f001228cc29681b91aba28d20dcc529145e0024519852d0f2e28f43ed861f0c8a) (ReplayFast.packedGroup 6 0x1e6a12fc02d0086223a0c2c0431525060e2538ac2829b0e345428388822f2c3c869844b022d052e9638a3a80671934087403181a24f340a5402f879a0f540c18eec805b00b40a689ba805b00b44d3802f006600244d585330c0a15b445c8bdd1e1100b601889b30cb600c44d9802d005e264c0f28f09111a1ff4097839b037a266a0a6c763165a3c22096c3b110cd00c61cc89bb0062266c1ce8566806305344d38185132e00c44d783bd137e15d44c9945901720e6412f89bb005a00bc0968b87126631aa2bad4590756219c068425f93760e4c1d38993163e46f42fe4031873226ec018803304bd0ef61cc89bb006200cc12f8185132e0e644dd89af077a0e9c1ce899302da266a1dec3bd13460e644dd8185132e00244d587650ba624c46068ad507fa4db44cf862f19d1159e1cc89bb006200bc3b2893112522b54554911126d90ef61cc8185132e05344d38031005e00cc2b383bd126224a456a8aa90aea266c5e383788aeb0e644dd8033006235f44d783bd12662e1c0c28997063e00b4017822f28b2335c05c812d1325159e4dd83a7073a264c4cd82bd0f22398a0c2c39913760e8c3b2893112522b54554936d030a127e3178520877b3b741ccc399135e00c401980090f2e26ac4df8c3922610a7e54f829f281d0e660a689a70d7a411c4c98797137e1a14016802f001226ac2e681e504aa265c5f883a10f6a250212ac6bd208e20341dc822f124e091e2fe9246829b00244d585330d0a00c40178033029a26ec12389bf0c0a15d445a88b911362b545d686930d2a26bc31786390e4e26dc05386e30b9a460a123c14d0f2e26ea0a6c009135614cc5538f88811719243534089862e3aba043c44707da19a40b74085853e05ba032c0651459019e1388686808f0cc435d864b0e721abc1238255008d01966ae8a2480c7180c21791cc808f192c39c86af0d5a00243af8e0d093e0564372805f131901160d491b88037010c00d802d156d010e04389ef0116275c0318065008a019c0218047010a27a404489e30acd021e043879713d5022e04389eb0732021c4f5808b0772271c1d989cb061a0ef44e1839308162534436886b107a2d7c1a18bef0172274c6768d668117021c4f5808b00ce01940318047008601140a68b5b0f2e1af44f793f10dfe159c3a98d9b1b710536042808713d6274c08c89db0b924e1c46a88d30f2e22ac5af89ef029a2db41bf8bf10172273c1fa89c7064225f22f7c3951115021604389eb010a0e663cb89ee810b159c2e68085010e27ac1c983b9138e42644a640858ace021c4f585cd12a20e644e980891faa277c316864511a62d7c5f8808519d2271a1ccc08713d6159c35d88f916b6270c02089d70bde0e644e549518116019c0328063008e010c02287270e725074378874f12a2245a4bfc5930abe124400689a092a71bbc7f5492d95a6157a043c9530116021c3b2842f126224cc69787b90ea21c9c3ca86031c6119fe569867e810f021c4e5895314fe2b849b7476982d20182041c38901060e42043c769138e254c045808701121d9c4968933126a25fc5c387b90f6e275c9c3936908c625342e383f507ee10bc4f789cf064e0fb488e8f0f138604c406489d30abe1e2c483875e925b254c78347698ed2254c496831f0116022449989350f721edc9b4846307ea10bc54e82bd13a6275c9ed856692ff18142b3492d92a61d9a3b4c9c3063e0eac4a9808701121da44998b87026202e41ae89530ed224d43db892c92a71d8c1ce89cb074e270c04489330f7218ac9c386030ace17243028f4913a525463dc9386929b102c9b444ab8a5a12aa496c3f526d106965f689ad0349148e1de80df20064314540855d0d4a148a493c6bd1515239e00f87ab0f9222ec40287a3113a14e40b148db8012297a462c631149d206e4dd8983152110065af8401166600245af84010efa231470b83a30012187c5af841312e610043be8bdb09da236c41d8b0d056e30443ff87cd1036215c03648c5801223145af8bdb0dfe3d0c52c48bb856e45fc45d48c580122d7c67588c5124e288c473877704e2161c2c684d5129227f2493cb5f08021df46ed892d1995239e41d8b5f08021ddc18786bd0eea0e4c5ed877d161a0d0c37685c7042a02e433e86450ab6046413848db96be3d0c2b348c596be3d0a45dc6571f4d11ae2358ea4913f1d8c4958b3f1d96348ca0390268ccf449c96d8fed0cce2c12041c3b10105225e19d8cce9107181c31243ff87fe4b9242fc59317d519ae304866a904318dc18d88768fe71cac5b447b3892a15723c9c81b04410ba649a87b716f60c0c82584330e5a0a1417442e3967e0b8c3808c2a8eff1d741858ad08e2318cc3e687c9105e1e8c2348bf913c91aae3d587c9100a1e8c2348f7e8d4f034c2ae45918c9e0ed2290c0d90ebd12ee89884bb128108c606f82308a37034c2ad442985821b9a1dac6e50dd2146c26e40e9810201f412894b08183295c51f8d5d149d01ae4a6806b01d20ed43cb80090d4e03045268a2114ae13542148a0f0a4201044fd87af11a62d7c89882c9149d10a626a8a5714a62ce42058395061a251459784290f72085451f86250f6635747b88e2e8a43135452b8a530776275451f87b31aba11e45a18a4e81831a9c393806b01d21e5c00485210182298417086ab1c8612742c8856a8d57))) (q (q (ReplayFast.packedGroup 6 0x1bfc8758d88881f23346988a230726351c41e804712822ce21dac5ef096a29042078a5b076a25143dc88f90f5e27f2207c08d14b21bfc2078a11096a29044b68941128625145af8d55195a34bc3dc88f11b1211e40468a590dfe1ddc4b98d810e961ebc3528a5d0e4e27f47698a4d213e115c28a947909ea1b8c32786a68d4b18c437f899f210a3b640ef81e30c43159c4db44578b0e427c4ac85fe881f12d4520808d14b20ee4207879716b6298422b87af13fa05448db80df172609a427d85ff034e0d8a22bc6ff1ef9103e52685ef011a296437f84b51482103c52d88f913fa25cc0f2899f008e2d7c22b440f896a29041dc808d14b225cc31884a70f2e298437f902915d230a43068a5d0e4e26dc3108775081e27f40a880df04d233541b191cb06421a94a07440f8dfe07943a3899f060a2e2c5af908520ee103c2b34621811a296425a8a410f2e298437f83b912e616343b689fd008207943a3899f06022e2c86e82788c37023431044b5896a17be3cb8a60896b023452c84138eee14fc2dc43b5811a34cc52c408d811a28441da82310082104c1dc892726b9104e0468a1115160ed60468a11025f203c11788bd05da010409f898e811b04bc4fe808d149a07562c58998811b07543cb8a610816023451183b5128220f402982151156158c18684131482126c646887908f218bc80e4413825e32944fe44118e4e396a0eac12f13fa1e5c0ea43b5825e27f43cb8a6108161df40eacca504e104be0468a230f2e29842058973023e07940ea8a4d096a17bc21b8439025e1df420884130bc2159c3e387ab0c56128c46a8bd11fdd04be0f2830d072a1e5c530840b1282251c3fb883d10921edc097805306f2119401e8215046a0c0435e827283ab1e5c530808d14460c344f08a41072a161c0ea87b9076a250441e8d470172156c305c5c70f5d0ed62c3840b0efa2ce454a85c70c8e1bb42ac8d670ebe12441da820f015d07561ca840b128a21043be81d51a8d02363cb8a61011a29340fe89fd165a29041388d5683fb162c476408d83fa023423c879714c2296c694888516be100459c81b9075f191c5d841fd8c8a1482046c1fd14821e5c530808d0d6e08045f183af0dda08544fe8a95074207944a08947107a1edc586918b0c3606e2046c1fd1482158c305872700d6191c046816717624fd2305c79714c2102c6ce86ed0de223cc52e41fd8ac61e5c53089730bba07f45f88941128625144558d2f0f7234aca0392fd13fa1794312860b13260bd452d87510ea61c1c3ed42ed845e1af41dc827504f20bb4164901918b616d25a4d4bd17ed0946040807d04a12d0e39687c0964f1e6c593823e96830a1414087c0883b10741e1451d8a3a43fa194c10f16090536194814c965b161c4764a859b662a121b9c37307852cae6b380b926e60f0a118c58d077608c2214c42921492c562ba89050e19244e489874a9613078c0ef87c095ff078c0ef842c95f710d43e04ae181be2be43c48ac28a2b017c28a4adb844649da568c31f15392b0e1db91ba8d371a6c8e04abb80ee156a55bc2351ae92ace3c292e111450b463c582d115f1175e2eb874a955f30744fd44f994b213e45124aab8b120112549c645190e529c25c4a9181be0edc1178ae6951f33c42e6800914212a2e11790a707722d0c2aa8ae6825311240944a858922018404a817f11cd2a0e32394410d012a061ac86809417244446a862b13de1d4a4f8ccb113fd27be0ef899293d707941d3909093cf32a41d58e3c8e3b1924068450181261c7428046138c2632cc7e449e393221de2108c10b042244524efc7311e19276e0a5887691b7295430288da93af16cc2d7888d0b9e15b2091c1e303be048c1de49d38f5e27ea4e7caf90f15272e23a89c78f4e20124e1c409137926fe5078533142126ee6e98a44918b231452849b984ae45c2473c7b50779022634a83bc805b00b40444043805a010c473481b8086206a45dc0431175227e0168043113d0b8e021802d05c51c46021802d0e211aae01680430d551f6e021802d0fb526de0168043157526ce0168043137110ee01680430875255e021802d12ad1f06021802d0f812576021802d12b9137e02184de805300b4021802885ff010c17f45f3805a010c2f94483808600b424142438086090a153c02d00860a9a4d7c043005a42ba2dfc043005a16fa4d5c02d0086409a0b8c02d008605c217bc04305ed089e021802d044d05ae021816a934f010c96646df805a1b7a4d1c02d00863ac2099c043005a04ca4d0c043005a3172216c02d008610b2422c02d008621124cfc043005a310a054c04301510d1e0168043068d266e01680431769265e0168e3a932700b40218c80931b00b48e74961808600b4a314951808600b49df4403808600b4201494d805a010c71b488f805a40ea20ac043082922360168e66911700b4021896090cf010c0168fdc8ffb010c4f847d580863f023e8c02d1cd51f360218e6e8f9700b475e47c9805a010c74f47c7805a010c77547a9805a1ea2005c02d00151e9e01687a68f3f00b43cf47a3805a1e8a3dac02d15651eae0168043151d1e6e01680430fa91a56021802d0fa1049e0168043024d1a1e01680430f9501be016804300dd174e02187aa8aeb010c3e6404d808601322b6c0430f91159e02187c6877b010c6084399805a) (ReplayFast.packedGroup 6 0x107478f8a9885c3486419482e12431115e1388a4b11222ef42de437380d61c9c170c587096a0b8427d80ab14ee1572170c009092a115a169c2e11692295a0d2c19d028229a45038009011a0694539806b243208063a5890f122e23ec3dc86d713c906960238a6e833b06745378009011a0804525852d04e2050453485bd09520692100c19d14de0024046820114e601ac31c82d305c2295c9a485331a710b4e0ce8a6f04020504539863900d60024046898714d248643a58911121e245c6aa8cad11f61ee463a8afd0d422c1c23c82ad213e171c1b98603035218a41698b0886e74d047e44201833a08040a081098212179c32780d282130424283832986e6212a084c00908ae427c02f84f528f21b8c961873f035200440848b04840306745378009011a0b8452b93490a662d244a781e303be22d445c8bd117162f7456a88d50986395401e815114360504537898714d230ec4788620833b23e45258141008e29a4539806b292505060a0819d025e286a0cec6bd033a411c5038009011a050452582710ec10676004808d0282292c296827105c206744598ec8833b295c004808d0282292c13886bd0c8a011c035907911aa235c4558d2f191a11e46fe874a82830024046814114ae14cc17086bd0e3e116c0a086bd0e3e191419441418d7a1c7c0a28b5b0b0e0ecc1dc819d0c56224430185c7160a156c20e8fab0c8a011c7548140833b1af45ad83b914360ecc51685870e3e051450388d511ae23743fb8d51195a34bc3db8c1b147a0644539806b1e421d2c15986ed033a0804055419d80a22d6c1c98009130e11e40ce84bd165629bc25085151509050635e871f0cfa08942f0858702821fa41e145e1801202341708a570a660ca422dcec917a22354004893d01190ca6004808d14ae14cc35e8e45049a1c120a0c2250c8a1af43ba82591c8a32540a0878d06522c02191c07d088e11f20f5c32315d904fe004808d0c0a04fc00481eb1c5e1af43bb84d50bc2116c32380a71fca1cec5f88941107a01c4290854688b70024046813f0bde31b422d45e1801207ac71786bd027e08541be845b0de2002409f81eb1c5e1af410a837d08b61ddc26a85ef24ea1de21bec647014e19f20f5c13f0bde0024046863106fa1cec37f8a97081625044a1893b165235546568d2f1b122de40f5839f043618243cd87ab111a17848d285ef164e1a4a2f0c4670f3e0c4c43b437d827e17bc004808d06fa085425d4197832e0162202c3f507fa01640dc819788862ea40cb8b6e86fb00240468605066604fc2f78653001202343bb86030c12181c14f86ff0976250c49d8d2f164a277c3cd881906fa151c62d927707ea068c202821f03e607c42f0872702f917868ae87950372169621783cc880b1ddc1548c7127d610aa1bec009011a181c30486ff027e17bc3298777053e250c69789df0f3620643f78941195a21246aa84bb0c62180c20287270f2a10bc1be82af855e1d4a1bec21f123a401c002837d1afe0dd2202c69118e2401a09fc009080a12e47178009011a1aec2028b3d0772180c09d8547008e116c03586530dee17840dc80e9064216941ad835f203209e409f80408b4b0024023845b011a18cc2d2859d042a318a2d2c4050c06002409d8547008e116c035808d0eee1694111822b045e38bc90c85e10c6606e449c832107ea25f405682a28b4b10141dc8603001204ec2a3804708b601ac0468777097238bc90c85e10c6606e449c83210ff512e6545812e880b180c004813b0a8e011c22d806b0d761a1439d86f108162ce44a08943107a212447f839500e2351c1868b21080a279436586cf103a18fc32082ad06f2088404b87b51029101610a845b001201ac04687770996167426685a50c5e18cc3208e2f17c619f475484fd00c20aa411088150f6a025c433438f8186032c473413b8d760ecc202824d119a12e4020858d02760f8c3c7838e8bdf0ed452845e38f5225a22f0c3fd1c5e18cc8d185a91271116e52983b58c0a0e0e004808c85ef341422d415982b212dc28f86e2852b17d457c85ed052a1642162c3b126c20e3214fca57149e44c41c1427784ea0b1413b41178c9e0a7a046c7970c36045c4fe808d14b223e452d8631076a171c3cb8a610dfe0bdc614874b149a2444648909e85ef045c4fe808d14b21e5c53086ff076a178c2f088f914b616342e389730e4e01ac398872f05ee12d452684a7081e183434a89930f761d4c01f8674896b427c6b383c323d2141a207c4a70c56211426181df07bf00fc3df879a85ef023452c86ff0c6223546aa8fae822f047c2078a110772010417b81170d7645ec5f482ef0971045e17b840f1422047c02083b50b8e023452c8a5b0c620f7c52684a7022e49dc10a855f08f219844748b1d0979045e2078a11023e010417b83df00ee091408b43df811a29641dc8a5b076a171c3cb909f0786298423c86ff1b12183c47481a9163a0f7a17bc11f076a171c25a82f7149a107620e8d6685ef023452c84b514b6288c1da89730f2e29842f085e303ca0bdc37f88d5122236143a99365132512d6511840f14220ee435d8b5b149a17bc0468a590772047c4b986ff008e29740f28937133e0c84863440f881e29340468a5912e61e5c53086ff03ca187c4cf440f876a171c3cb8587213e359c53084790172103c52d808d14b2)) (q (ReplayFast.packedGroup 6 0x2d221bfc37f0d7a2894164852486ff1c7c194ca1f00561492178c55b0ab2034c06e84910c920f6a164c6530056287c3bb86ff0592289c0048a230b9a44c40be8941128a01ac5e887b9129e1ebc510810913e90b261c186ff02fa011c03542c7863e2b1213fc49110bd095659a8a48847f2c4444641fd847a10dc1ba41d5926a1edc4948aa90872045422f41b18eca24d43db893115aa24ac41d8b8f06823f5c188922f047e1a420cbc749136e059e22e81b108c9056638e945882770e74186892b10760d0c49a87b712522aa461f93a31bfe15b404b8f3081d703ac097ca45005651b2075cca514021e5c0048a5b14de173453787af11a62d7c5f88a152832191c0538aac81830c347df40718b961eba032c55f01720b1a02ac8e318824eda024c4910012059c323875f02b204da01dc7a3112500ce04b8376805700ac0248333006600ec004808d0a5a17743bb82551faa01540328a6312ee0be40dc940b07360ff418a8941127622ac43c8b250a9618ec31e83cf02be056c06687a70fcd01560158009011a00cc024825507720c8402a858b0a5a17743bb84ab0c5a076401891fd084a0fd405c8bf50ef901562ee877700aa12ac3d7406789a23dfa015c009011a00cc024813f00ce06e429f812f0a5a177429f8777005636dc06040678a7e1ddc0248321027e002404685dd077204bc2558624809303ac03381d5009203ac0198009011a14b42ee853f2486029c32385c511aa1af445581fc809303ac03381d5027603ac01d8009011a14b42ee853f009222044a086bd061a00cc004808d0a5a22ac41e8879069601c431c821506fa280a024d3cf009250f209dc0eb00ce00cc01d8a27061a27840ea8a0081d70024046803b0066019c2b1813b01d614b42ee8a6312ee289499a82f1072a1e844f089411276251c061884910f221d43db863b0c7a1e7c3d187ed1006065c2d6827f022a10e48c5427f81fe3acc0c041978fda181c30487ab01fe3efa09dca1301d717747ea406786fe019c09f819680f7234c9ed40678066002404687251429016627c8a4e80ab17747ea89fe8067016429f8033027e00ec004808d0bba1aec02a8645097212d42948bf107c627ea02ac04700b200cc09f803b0012023429685dd1322019c199806b13c6170c4a08943127625144558bd111fe21d43dc87ad0a9615242d68477201613a423485070132015427c87e10fce2bf43da827f0ba5019e02380590a7e00cc09f803b0012023429685dd212a278c4a08945115620f43dc854b0a9250f465889f312c201c2019c05900760024046852d0eee14fc2fc85dd0d76011c09d8991008200cc259849709c2126403385010a960ee48538f75064a02e42bd897d016e42dc9b14033808e04ec4c8805900760024046852d0066019e2ee87770932152424590948067019c3a28743002206a42c28033008e04ec4c880590076002404685dd0a7e1ddc24c89e309de33a44a081b91aaa0e6c19440678d76016429f80470276264401d8009011a14b43bb85dd0d5a1acc3ae824b00d612640d489e30f5a152c03387950b0a250c4a280b9094201ec0758e651a5e1ee44be85030cd642dc271862d0e9e078c4c9413b8d76016402082c915c600ec004808d0a7e1ddc0dc88a51ad2115c64140598d76011c2ee9047027e04ec02c84b906fe144c67940598bba01621f1c60112890dfe09f8a0f032f102c202413b8bba191402cccf513c500ee02c819702761e3401d853f0d760f8a09dc059032e00ec09d419780b2065c1bf8387a31a06a21bfc0591bee065a0e4c4b3139216120cbc059001202342ee838706fe1de41fa86ed0392105c62d819710c24c1439c8e98839317741c38009011a0ecc0e443878bba25143dc813f0c4907f6866854883930dfc98783f5064e110ca3d8ba880b307f409f8009011a0e1c0fe813f0012023429685dd0a7e1ddc1fa862511aa234c0e4889b017216b402c815317524c1a202c009011a0e1e2ee8cf506fd07f61c3851503fa0024046852d0bba14fc20284a10ef601242dd440587661dd4004808d0a5a1774202837f128222ac2a580b924ee2b6c12e8111161d0e1e28a81fd0012023429685dd0eee0e1c29f831f064e229445488ab0ef50e1e3b8851500821db498881fd0012023429685dd0a7e1ddc2bc84430892502c8b88941128a0e1c45587b90ef6152c2e280b926c602da2bcc77103fa17741c58389022615e4124801122de26444f1806b1a0914562c58a871f6239820fec1fd04aa14fc004808d0a5a17743bb857f0a2a1af445288a90a5222ac42e8549014e191c8664515864e0024046853f0afe1fe4921852910b906f601d81bc8a0f14b44a0893b128a22ac43a87b90a9616b4658900b013203320c0c09903020582277cd6b144912d64f98a0f1412144c45a8f7288af10c418a83c10b920d9429f852d00820e6c407895b05da22bc4f983f7168a032c3cb814111523d142008a9b115606cc303886b0bca115a1cdc39b08622d74254c797028112864f98a0d1426116e2e486191ad5115e4c9845c8653280c40589f885a7174424384c909dd069657888770d961b3418d819d899a132414088e6828b02642d64141834a0674004808d028a050452b853305a50506004819d0282115c0d28685140e02341b982e10e96243c48b88fb0f721ebc36b85c718ea) (ReplayFast.packedGroup 6 0x24c469789df126a1edc49987b9170e24ac5c5878902d618bc323879514b20254301865d0cbe1b5423c818f148247442af830d067a034c4fe81e51bfe04ac0dd806e831f402c4a8416b808628cc3c08a9e80530a640144085811a297c0218a3317760a741d1808482930fd40468a5f008628cc3c585c707461d944958b3f17760a7414b8af91482225c042c0850dc618bc897879503522932042c08d14be010c519829d0cd20e8c3b28929155225cc0428ba90f2a288c30181a903fa05ac5264029811a297c0218a33074625cc3b38931125224cc6978bdd15521ee401483f5080e063c316814908a21164221875114461f6c82484eb117d063e3768c4d14c10526312862d0c0611646da87508053023452f83a30ece24cc3dc893117ba052401484ed09d643bc3d78625098a12f40ef84a70a16184446787c3007d05260468a5f07461d9c49a87b712661ee44988ad512e6270c0f1846505b218ac0a4862d037e063c5a9875706220c4c25c4029811a297c0218973032e0e8c3b389350f6e24c4697892b107600a41138b14832f023452f83a30ece24d43db89311a5e24ac41d804312e6065c113c8e3060a0adc159816700a61cc4397806e832f1d9c49a87b712661ee44988ad51a5e15d40268567120a232c0cb870d0bd2089c7b38cb485330a6452e808d14be010c51983a30322261452c42e386261e8a14cc40b011a297c1d1808d1bde297a014c48b0c621d8c6448299125624c410e821b17ba0b8c26280290f9a2192277c763166e24cc22c88d8896727348ae829d03511266046876314bd112632789a514220e9602184b2864702343cc41cb83960e1c1288323049a112451983270722074c1d29163135231dc97f847c88930c8c021849886471e440e5c24d011a297c0e58a330086284418f8323074e13e2191c1cb146602340218a11080a0c8c3ca8449025213bc32589a90f32145c19586eb0f0e218496744ef839628cc0218a11063e24d43db83230f2a10bc27784f993fa0eb41c691e726c113be0468a5f008628440f2845f07ea055c967821500f10c8e0218a110e8604a48bd41cba9620c9c221915d239a1d0c008824d0722072c191864d176112e6153868e83bb0774078812a896b4e9c00c44b3957e28ca255cbcf1ebe129c7c285730e5e16fa250c3ad16ee03946b64499a2f6284224bd2ff0721021614e8297010a004426b876888d3023452f849908d2128452c822f011a297c24b877704e24b3c1fa8b628943023452f84970eee09c437f8c08892f023452f849709330e74511449788d2023452f831f0ec624ac5af849708d20e4c54890031b4a296224bc3a713f911a60468a5f0746284222bc0f90ff910fe10d8c7a882710e43d542d5a1fa0c5c1ba41ad882629020b1c01b26e218b2036c3eb07e6107c00a4043861e0fdc0b1842f011a297c1d18457125620ec1a18c1512661ee4200804308aa0c1403686030f2a1c9c0468a5f1fd625cc31690ef031e22ec2e9889d1192150c2f4404387ee058c2178457126a1edc0468a5f0746119402186030c462f943ca406d88aa18aa021c4571256010c0b18431144610d40468a5f107630541d1830f07ee0d0c49a87b7126234bc42b846503ca27f40c3865305ea296c03682b7055a1d341e9843f136d01b63a88753032e2df440b806c8087058c21a808d14be0e8c18783f708ae24ac41d8343182a24cc3dc89311a5e215c4b98a5904360874315818708aa1d4c17f87010cae209c44e86ef25ca0274021416387ee023452f83a308ae24d43db845f061e24ac41d8343030e117461f8c1510ae0f3465181f1035a026416a882d02c6200c40288190d0e0884395895288af02345ec8a5e887f02647744425860601ba20bc63d0f451016046876714bd0f8e2428659005a21da1edc54d259203321c1c97f0aaa2b4c340406f80de10fa0d2c89d063a06920cac72d0f5504361c18a290012288c0a18a2b12c604344fa83a703ca1dac4988933126a34bc3dc87b70f5e18ac2e785cb0c06181c304842d132606521cdc5cd1a2504361c18a290b12047c2a38009021a2884511839b126224a44998d2f179e1ee409c87d3245a12742518e55028628ac4b18f230c5606bc1ed80a11e6628948c4809487b703f405487ed0e5a0acc2b3439b828644021c1c14314560e0c2c48547154e0dfe0048a230736235472a891106fe28b40868a2112c61f4c916849d0e72192c95d90791e46268456285c70dda1e2c45086e48737050c5ba8a2a86ff0024511814306fe28aa1c1c9f5028628ac3b189350f6e24cc3dc89311a5e00245118963074e07943d78c1d00e2173c30186070c12264c4cd8195832a118a059c0b30ebd0dfe2e68cb481671b94371820f12aa02cc2c243298c622eb45508b2685932d6c2c380ab0aba0d5c33f41438a4a0b240158a1f02862a2c504837f13ea050c004804714464a242e6902c82870dfc4fa814303ca289c00483828287050c2e3832906fe10720a1c3db0f2e050c516880d05930b24512414386fe27d40f2839b0a8e050c510439b8f2e28b4194839b027e180c7e4849d144e0dfc1ed880d144a0dcc63443db8f2e28b41bf89f5205e4f3a1cdc39b14420ca41bf89f503ca1e5c5168cd30c4e102c4698a0916be203417087788737158c004810c8287189c46a8bd102850e0e2a38a21021a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25cc21782bd14460754381856d0fde1e8c07f837903de3222021c03b0046023452f8a410ec624d43db89330f7224a45e7893115aa24ac59f8035023e002c50889731c52227418580431446259418b870300ea02760f18ab880eb15b44d587e507b5010e0468a5f1c5225cc0e583ad14b6010c5268b1f057a08d4217812923b2117c22e88e30a06077c0f182db0111010e0e58a5b011a297c71489731636010c03a842f07160e2407682351d1610448ec407588ba238c0c583bd0d2a412c16d91d88087077c03a845e8077008c0468a5f14821d8c4988ad512562cfc01a800b14220e7451181cb14b618c401d8ac709362c7c0858235049246c454485848077023452f839d1446072c52d8631001628442348a610726008c52087631256215c5c589290dda25cc2e385df183e28cc17f87ff007615043e892f50cc100ee1328821008500d60468a5f004629040058a1107ea00d41ce8a2303964b3c52d82150c62322201ac00b004606b45308a1107ea023452f8653006a171c3c5802f07f20ad401d93af00f100be0468a5f14c2002c1fa85c70f161bb40118a410bb6177c3b3892b171624a44b98415077a00bc4108637121900be41387ff011a297c3b38929155224c4697892b10ae2e2c4b9802f0cba010e242898c805f1d5c318863314b6072c51184310ee641cc145802e806b008c520808d14be1d9c4958b3f1716010c01a8e290eaa1c045ff404392562cfc520818d1a8500d60118a41011a297c3b3892b0016047c4b9848b006900ee5088a33064248aa01acb3f171615242a787550a6203343f385d3056a0ae433140238646002c50880230c5e2672011c08d14be002c5088023073a0e9c51189fd006a2b7424c4023811a297c0058a110eca24ac499893517162e1c3db802314460c7c65483ab006a27f40f2804306b649dc1fa803b1816117a021c215040e08ac3308af908f213c201ac57d01be0854115866115f2312a011c08d14be002c508876512662e1c0118317062a0c645198035085e0db401d8d6d05fa085457c811d18f500ee05c80df18a627f201aca11011a297c3b289350f6e24ac5c58973006a31ec32e8c41043e205423f87b4806b1bb43778c1f006a2972011c08d14be002c508897300461bb43778a5d089200ec5198c1f006b2be414b822b006900ee37687651256227449a87b712661ee44948aa910ae2e2c2188d750ee6028c01d866108d6010c22f83f51bc1010e380870303c6048c17f83d503ee1ed201dc76512522aa43b980ed086224ac42b8215064a01dc1b08ea3016d008e0468a5f001628443b2892b113a24d43db8929155224c46978b8b12e641cc63d865d042a11ac0118a3308621dcc62082d5014600a63da90528047023452f876512662e1c4988d2f0a7e0c846b680b901be27f40f281dd004604ac051875f0a7a2c0c3d586d514b5002e0468a5f12e6010c1d18a33053229840148a5b0396288c186803b013a1d94520892901ba21dc005816b087d03760218a330c5e2afa005c08d14be0e8c0218a330396288c186876512522aa44988d2f12562e2c4b9809d14821d540b590730cba11ac06e8a5d074a193404a800b0f4620d484987f30f3503760468a5f07461d944958b8b0cba11e44988d2f0396288c1868929155241cc41d898912661ee45c380431466192c39c853515f2157c8e880b907ea10249da80dd13fa079409881dd02c60e7c315416b8dda1bbc52e864b0e722b1429a86e507ba273a04ec3a30ece24ac5c5883b1d0226240b58971013a1f4417f416b87461d9c495883b1d022e2c4c48971013a1d5429889ab0cb902764b8883b167e2274714889f0c6a15941c78018810b08540f0406d8f160fd48e8403b8052296c52c804315c628ca014c29914c2023452f804314660e8c4b980290d8218e404287650e521bd437786f3125624c44948a5911f634bc56a8aa919922ad411a803b228611c40368a231b660524051809d184e2d4c227875082930e8c3da87a9102a0ef44128221081206c2036c443064e0e4478d806d25fe04447f6847d1b160944a25403b808628cc4b9830b06220c4c1868a2308860e44036827b0da61414237803b099d02160468a5f07463bfa014c08d14be010c51983a312e629740148765125624c44948933126a20ec6978aa90f721edc4ef8085085e11142238443138627745118503061a309c8248c3f029205ac047817f0ff229620bfc89d17161974235817e82d71a243a541498eca24a405188770d123faa042c08d14be010c519829914c2297401483a30eca24c469789df12661ee44958b8b12e605ac334818f010a101c20481490e1e2964318865d0cbe1b5419c889d08d602540bfc6310cbe086c32e895d12a21ed400587ab106a0ef430684e8810b063c0468a5f008628cc1d18765126234bc4ef89350f6e24a45e78973010a1d641888313061a288c8ae84b30c0629342b5856f0ffa077c0dd845e810b063c0468a5f07461d94495883b17162d4c0bf81971482030c4a88a590e1e02120cbc08d14be010c51983a3032e3c148e88a5908f236220cbc785032d05fe0468a5f008628cc1d1817f1d02228c52081bf8f16065e5dd829715f1063e0468a5f07461d944e2893082d7023452f829914c2297401483a30eca24c46978c9b011a297c0218a331b0e107c1fa83a30eca) (ReplayFast.packedGroup 6 0x9c40a0816f07ea1df44a287b9005605d683c8a3e82df02b43cb81410056311424d8271027e00540a18a3f19e227e41dd89a5064203441ae411b8ebe1d740c540ad815a3c7408d816f1095046e056818f0235053e0a7884a82d341e4527411b811e32f455f40ad811e063c6c387f9015a0fb40b4811b1576156424a87971bf5046e3cb818f1b0e02b408d81c3016d046e2c3818f1b0e00540b481bb0236074c3ca4169831e02b41f68d8702ea0a5c0d3806102d2072c05b819904c61e520e5c175031e0a5c57c80ad038505a60c78d8702ea0a5c57c80ad07da069c030801500fe05a40e1ca77038505a60e580b6815b05d400a818f1b0e1d7c32593bd0ff20a7414b8169015a0f84030897d1236077427d855d0b1a07420eec18f1b0e1d7c3258015015a05d414b87f907c225f448d829d277a06ec2ad81d180821dc49964175831e361c0e8808f02ea0fca0e8c18f1b0e074404780ad07e507460ee81d109fe13d437341d1831e07742b481d083bb157c0c894ba83a32afc0c780610eba191c6f385ff03b9063e3cb818f07ce3c741f280ad0ff2073442581dd02d205d40e885ff09ae444c37341dda976157a0c7cf1d031d074622384450709063e55f8191011e063c004800b085e0054223879702821e442e681410286074405c829b01a61e845828a0f0e7626fc54789f283a305043178143016e03b42f3811b0b1a1a9c23c8d3f11ca284a0e5c1990236163435481ba8333161c2e0418f86423c746748a77016e07440c7884b03320f644be41998d8a1b9c88990b6831f1b8436290b709ea13cc2af401580120c9c22183b328e63a4c1c5818f08fa005402d8199195d063e00587970282110c19383b3071603b4749819725fe4d8409f8ba907ea17343be8941031e25120ddc58d0a3506c647c88de835b13d44ba41979e3a04420c7cbd10f7204e423b418d864e2b120c5c6d902d20fc20bfc30f02ba05e643c941e82d724444d04159872a264c0b1886d10de2dec697876702621e5c0ac416393260e542328371080e02220acc7530ea21bb4393878b0f2a0f5c48587f914da1ca45384131837228ea091c43118363c2c651411d95a601e206ec4cd0992239a06dc315125624a449a8e5f113a2aa43db85330a760dd43b9879f0fda207c12080691b963dec07f40cd842a3392063c3a320e1028e3968f0c81371294046caff0c5901e62af897f092219e49ba4043846a26a201ec6951c8d00d601a87e1006603340c689bc8067026c01940358fd61a547ac82e506f500be1d6831f001a1c2416b400b80160c8a011d3cd17c1002e0118a59001628440468a5f12e600bc519803507ea0034271803d001628440118a59005e28cc01a800d008602740468a5f02b227f40f283a700f21d9a04ec593092224b203cca41126a1edc49987b912622b540058a11004629640178a33006a010c3238a5d0c8a296c00684e307ea25cc232845f05b20c14664862b013a1f52021c00b1422008c52c802f146600d400684e307ea023452f8973195200f6511839d14fe0c54218892b125224d442b8aa90f6e1dcc1e683cf08be1174155809f024500d61928035011a297c4b983a703ca08bc1b092cf0ede02e45118a5d086210144988929126624d456a8aa9170e1edc6ba8773026207741b88463046a03bc01e830104e61ae452d823b054e3322017c00b1422008c52c841b069200bc5d4807501ca5162017c00b1422008c52c841b064200bc01ac0bd13f900be0468a5f004629640058a1108360d245208a2314fe24d43db832114f60f043bb8973023e079401a802f0562118c2178b8101ca00ee1178d6c806b079408f808d14be288c53f89350f6e0c8453d845f085e2e041178212805f00bc2ef85db082900be5ce8a7e804700bc01185b8805f023452f803513fa31ac49a87b712661ee40f283a7001628443bb803b063e0c845118a330862117c1fc802f0c5900ee0118a41011a297c01a89fd18d624d43db89330f722e1c4988ad503ca0e9c0058a1112e600ec1fa841b001a119422f8a3309c60b6421784311446072c52d8631060a0eac1c5838901da08d409586930c56031c3ea403b811a297c01a89fd18d624cc3dc803b0dda182c3c5403b804629040468a5f006a27f463589350f6e24cc5c3892b171607941d3800b142225cc01d8215186e0d8405c812b01da006432e848d0086126c2a08c990c063bf2021c89d1ce607cc2ef89a680331d5432c80188077008c520808d14be00d44fe8c6b12562e2c74b4035811a297c0118a410016284401a803b0b1e29840218a330642106c1db808d14be194c520876312562cfc1ae835b0172036c10a8c7d0eaa01e4484854a80eb0c841d684430e122ea400a838a808700d40118a41011a297c01d8763126a1edc4948aa91256215c5c589730086288c0e58a5b0c622ffa021c39d062a10c43b9845f08ba0f3c1e682d503c6027c155882d0df2048a01dc00b14221c043768035011a297c0118a410ec624ac42b803b0c5e1d543ab86310c6605e432a8a5b14ba171c13881cb183e288c3728a3304f6453201dc023148200d40468a5f0ec624ac49987b9126a1edc01d804309360274297852b0a621d644948aa910ae047c0058a1112e601d422f88e303be048c2b683cf0fde28cc07f83771446110c15e407592522aa408f808d14be)) (q (ReplayFast.packedGroup 6 0x4543cb814105c2173417b4115809e0544004800b008e358403580050372063c3038609022a172414785cf148e25ac377842d28ba03aa08ac04f02a201ac04c8a4713f2290c08a87ae831f054402780090f2e002c0a0921904e245a467941518772010435e8a7d05d905160a283b9009e011c004800b0f2e050409f85cd02a2249c90c916911a6243c65891f6828b12a40238143000a06e40158145031e00c451f418f800a06e40238143028a013c020935d027e35842538315193a14cc0c5c00900150516500894914a1013e0278145008e04640c5879701570504055802b2705062e0028047009e04640a2818b0dba1e5c0a0802b281640bc4fc418b863e0cfa0a8c02b000a06e45b689450f7227e40f2813f0c4d013e3cb804e827b173434f404f8772011c027813d0b0e054209ec775027a088c03b855d24ba156a09ec009000a04f43238677288206b42ac41518012002c0a88647045224520a8c141027e17340028cf52815013e573804f064a0d6a027c0e1001200148f683510856013c160859100ed051600283bb028a05444ea858d01be08c43cb826906c647b43d941458d821e5c00281b90012002c023814104e200ac522896b07fa2db44a08943127625146aa8bd11a5e2c943dc894f147e162c45e8a4313762de45948f9f0dfe239484287270e5e1d4c23f81170c52180c30487950f56264c217882902b63ea4201411783c627ba084cae1172503d64eb85cb0b5d03ae3668b410d95011e3cb8047000a06e40a0802b01d628fc09f88f9155e234c5af940d1516293a075c6bb028200ac00281b918b206f41dc8b5b13f24b2c9c1800916ba002a055c141005600140dc92cb1245029e00489250015011e00281b9008e00240058797028209c41978b6c808f002402388f9014e03b45ca80a7001614cc0a180f5015602b6322899c815700140dc8143062a02b2053c00b076a04e445a8bd116be235496887971b9a0502024c401095100c61b280eb001200140188647014e1af41be867b2882408428c892080630d94075804912de00140dc80090016231452787970282135414f86ff11ca250c8d18031091234bc0ae815b0e5e264c3a940498b0e042420e80490bce155c53b80aa8093161c35e8049059104263cb8ca5021103ae07587970012002c0a085cd028201ac08b8005037210c40a0836524322034821904d0785045e00282f7037103ae5298009000a06e403587970282135437882f6802b080c15f40058f2e00140048015001601ac018c17d0281005600a8653000a1e5c90c4015806203ac004800b028a00143cb8141002a31b452940158012002c0c587970282063c0a2813f006200540a18ca500824d742538617022d063e0a2800500d600c46b08a4f132230a20c5c099006203ac3cb81450012388c13885d881d703ac53141458f2e05040a280050012002c4c88db9128634bc0a28797000a050403589910e9505ce05c85e6828b05146228031000a00543cb880d028200ac5238a45141a102c13892750ef905160288145011e161c00281730536156c0c5805b034e0a8a0c5c1730536062c2c387970a6d062e0b993cd053601042c3855b0aba05140478031000a00549a786670c261d7ca4282ef0ce209ca0b9c58700620c1a0a2c03100a24bfc1e14059861a265a018c031000a01643cb90a7151605042c38991001204fc00591690b9a33ca02cc03100b21e5c0a088f9002a22bc00281430012002c57189911b7225044a2883d0f7205142f380b91a8d05162e685c480b30024571803111f21e5c00280150286050400589911b7225143dc8941027e016408bc00b137e283c0b989f280b30c345e8800b0b9a016423b8bd10a66059443c8633140504563778912815b01ac4ff8a030c661bbc7c88836806300c404cc02b095100c62548005148e3114005806b0de205f2002c797028200ac0568005008e2912002c03107ea001419080ad0f2e05040158099188a002c00a8685101a290c25d821523f100c60028321015a1e5c0a0802b013231140058271002a1df44a18d2f008e20345228a430dfe12ec10a811507264e0c1ad858b08321d2c3938acf022e4e8401841158f2e050401580ad000a005404c8047101a290c5228143188a002c138877d128634bc4a08cad0dfe1b546aa8d89097604944b58115062e0c640a2843906d61e6c5d68467005905163be89470f6e2a6c62081df03c6120c3d54115815a31140058797028200ac138877d128a1ee44a18d2f1282212400280990ac625ac00a81430d0a07f44068115148618c437f88790daa14e429d879b030a1fbc1bc87af01fd00160568797028200ac04c856312d631140058271002a050c1e08a0d061a2fc420583950f4225044a1893b128a251c5978849195a34bc43a87b90f6e011c52281fd022a05bc21781450c06181c3ca879b0f561c9c40c8b7d030200140c58db3047d062e43c85b103ea11d43d14005861a001429d88790c6231c41104145831614ec0a2418b831e32c40c580ce831f078c314418b8fc2220c34a416f941a0e541f489c3006637fc06790bb01fd045608a8439153502663cb8141005602b44b58c45001609c400a81430782126c09f8a3f02de28341868bf108160e543d0894112762cbc424887910ea424c0fa85ad0b5602644e5818082df02b4622800b0f2e) (ReplayFast.packedGroup 6 0x284c0ed8765125622742998a0f0a5a283429d8a1509ee24cc3dc893115aa257c07682ab093a2ecc5d68aa10e5e02a4159c62b0b3618b2054c1df03ca061405442ab8b0a2f843018c1d13e500a63b2892b113a14ec27b89350f6e24cc3dc892915522e2c1ba823b0f6a00a458382ff0413078c2e7862c80530dd411d8c410051076e1048150836710d40ae83d1079e117422f82ab050e1d6418e81db036603742d942b18c721ccc59841a59256069449442258a662bd2073c151142a257c0c582110ed624c449489331a5e2f745e787b9129e283c11282990e4e356c07382b10c06189431585c903ca28342c489f28563191c05942998e961d441818299094a0a2c304879b0f7e0a9408b81e51eca4bda152c62d21de0a8e2e7899285331d4418182b3098612f47b28c7f054508960a882110ed624cc3dc893117ba34bc0c58299098612f411282b30ea23d9463f8303054718ac31686090c0e173c00d422582a208443b5893115aa285414c8cc9142e039c3238727044a0a7e4aa86e28533062c50a815104221dac4948bcf129e283c49987b9126234bc24e84a50532356c07382248533257c3a88dad05150a3e08b862c851718ac72a8116844b062c50a815104221dac4948bcf129e283c3938d5b0c8e160c1458681044a1fa2145c6e309e604dc3af42718ece0542134c18f035a04c40e985330d85000e188800284cf02c49ef426580b63e82131c5990bf509762cc84dc84871664270417b8b3205ea005c5ed0015007600e86aa8007000c121413382662d1212ac66512b903ee07d845680f30e8c4c440758b2601e2004c00900e9094637982d2847f00741c7423181b20b12114c3b70e45008601089aa803f007c4d341c587560712113cedf037501ce32280728443513c0dc4213a29e06e2108c3a3041308241088a0e8413080c10483a713e6084c06c911c8427080c11a8393074e27cc085893f27660e04109849d0ec624c456a894a8427080c124810b23621612104c203074e27cc06c82088423158c39d8213142a2a942b1820307262f3c108856f01da24fa109c5630ec624a45e78bf7042300244df420982163532103c649022108160858ac0800b001412a4203800a2f5a0f0c00511b5077600289da829700140a541d7800a206a0e9c0051e4d074600282a48397001463041c3800a492a0dec00525d904060028100837700144c141b9800a29c20d8c005077d06b60028a2a834f001453a4199800a16520c7c00514a905f6002859682e700145244151800a28620a1c005140905060028a6c827f001435f413d800a299a097c64b096d04664d2800907560c7c0888a77016e0e2c1ae81cd236504560f293008053227427b853b005104260d487911b91009e41387b51f52009a058c00522a202c45154107800a0842055c005195a2dec3b28208814f2ea407281ea8133002409c800a80d709741338134809300143cc4047800a260c51d8a7102be056c06e403188360d22015c3151fed003e3c1874a800b02640358143001e00143cb8141005628fc47c803114a100160078099000a06e403580a707ee050c21889fb009237fa007c06b0286029c1ca8005037202ac42480470012002c2188d69072e14cc1bb80f9020e0424500879702821734444800f073221e2084c107000a06e403581430862029c1ca80ab1092386c004800b0a66011c04c8d69021221e43458115025d04261da88b6820f00140dc806b028610c405383950156212470d82350012002c29983b517a2011c6b486bb154502ae00281b90012002c05383f712822ccc25440a780d6050c02380ab059e029c0838a12815701ac0a18047000a06e421880ab1426011c04c8a0f000a01ac6b480091592041e652813e814f01ac0a18047059e011c04c8a0f0012029c00540ab808e0264507806b028600140dc84311ad200240058ac9014f393c50688f9027a2852024c04910d502663cb8005037202640538685023201ac0a18563008e0504138802b260e075c9658a0d1282251c1ca87a110921edc835816e814f0264097809900d600243cb865b015502662b1806b0286026434280308133029c04c86530ac6002400584a9000a06e40358143072a0fdc21880471ad210042e689251536211c43587a1165e3e6c0ef900503e220741108107102a1fac7ac40a7808e2854023806b028600140dc84310f2e196c0a089f30012002c98385cd081902660358143008e00140dc8099142a1e5c32d8141115e029c4f9409980d6050c3cb81410012002c2e681730f4101ae04c806b021205440de8a4482a301ac1e5815082131a140238151021228320a8c06b0a2a002400585870f2e23b40a082e106e605f2084c06b0d0a14540048005037227e43cb814104e2100430a406b8212026451f83b500d60424023813f81322832084c109027e04f60238a0f0e760024005813d095105162538533193904fe00281b90012002c3cb8141027e3d1a084c145008e042450a414591f201040a24109822a010408481458766011c35d8a930361045647c81098bde01ae00281b90012002c3cb8f470281013e4a680f4808f011c08481190dba011c0848119022a013c62c80990409013e35e804f0212011c08c800b0f2e01ac0a0921902f9042608a858d02120c942914115809e011c00281b9028a01ac0a880090016))) (q (q (ReplayFast.packedGroup 6 0x17c94d41778062106c1ae835b01ca0bb2048c0910c060bdc0c5802f02860794109813d04c205cc2e48177027a054411783ab048d0986185825904fe0bba12ccbb11216457498592be81230bdc1858213027a1bb4048830702a20c3c09880491762110c103838b07220964130868323aa12442a89138860f02441858213027a5164569875e8123062c0178143042604f40b9809101720324a2c815085ef084c09e818f03c21d6418581b9121639240a0427f8262052c1878151008f164c08e8ca8805f084c09e804702e60bdc024830b005e110c3af864926c243b2017c131061e054413f802e85ef011c0b98213027a06b40a5830d02a200c4177c1f3034d029613d913707d5011e17780470616084c09e81a7014a0544187830d026206b40b6c4432239029618580a502da052a023c7590616084c09e81e105de069c17b81510316172402388ab0a9602e4a2c814b014b106c05e4047831617240a8811f0eb206e40dd886d118623542d685ab201619ac05284cd060e04c4023831506360f1c471879f10a60ea2183c0a503760f0420d81610012200c01681ac85ef07840c781b90376416417b82fd8dea1bcc1de42f783c2063c82c8313062206e40dd87b50dea0c4c18881e1031e06ec0c587590b9203742d588c311562f447a5854885df1ddc02442ed8d8a4e7400a42e188362ddc07289b4812314b42e480911961073e0e7817a85bb193493842db864e106c54e408983c6077c04442d988360c8457242d7879a0f5426f82c982ba1eaa109c6530591011e098831b008d05f61d6831f125624a459f8bcf0f3a15bc05c80ed24de0e34054c25b028d028605481cd009a0c7c162821302fa0eac050417d85921dac635817d13fd084e164831f075a1d8c050cd61031624ac498892915aa2f3c09c80ed16320e341c582350252110c28180a113da50fa050cbcf0fa604e444d86050a661bbc3818701113a29ac51c80a1095a208478b898b009d07360268bbf01520134376805b059206a40c581cd163e398c11a80130ec624ac4988b3f15aa1a642f541cd8dda016c18f875f027e01040e2865082fb1bbc10941138dde518202dc1a9063e062c0898f1f14ee044405b89e70b0a073409484430f1e145c0bd805b05b9044e18f817d10961e3c08983ab071505f60d487950252457478f81110b0a160428b817d08520b740688ac2857f182400d40a9857e013405486ed00e60b3c0e4818b058a1d8c4948bcf05a7136c09c41c982521d0c1c381c8859f06e437686ef00e604f2164c1b90dde04f2162ca530dde293a160c64d13810afe8bd804c820b0e1c7e38795208a041400841f38de206e2054c2c7009b0134376818b03e6285c0a8821112be1d9c498893316f634bc3dc80a904e33954073cf23057d02a60a8818b009a1bb41088767125624cc3dc893117ba34bc0f98a1701ce397c054868512be18243038605166e028c4d982a30f361eec3d7887f007e461a026c1f3142e054410880a90d0a257c0c5876b126224cc5bd8d2f17ba1ee41388e55173618ac79185c903ca0afc37786f50ace01343de887d007e123a15fc855141509c60a8876b12661ee44988bdd1a5e257c30486070c0a09c459b89b301461eec3cd887f05461ebc147803f0992204c261847b09610a8e2e582a284e3181c30481510ed624d43db89330f7224c4697839b1436257c0ca862d054a3eda0cac6f50de6078c57f8567032907ce0a8821101521a144af818b0d821dac4958933126a2cfc3dc87b700921ddc0f986030c12181c39d91cd085e0af437688e304e228342e48699084e18b40f18b1484e302a432592150e721d7c13885c71556171215ec76b126234bc59b874b060626ba138c6e50f16485445041f380920544108876b12661ee405487390c961b04342895f03162e6c31585c70b92079450689f30366283c7ab875f0b122acc372820f01a506ce3b589330f7218ac0ef8b9b0b8e3c8c0c58e55126a1edc4948bcf126234bc3e984a31342266c4d782e7110d039e0548151042209c449580e70c9635c2073c0e70616054410880a90316242c47d8b8b142e1d5c0a8895f1426451c3b2865f126224cc69787b9014606cc2e585cf03e61b442ce82aa83e707cc156801e836705443b289311a5e028c49987b917161d5c32f81f311f6257c0d982bd0f5620a415f86d1271a0a2215fc4c9051f0a3c59b42bd82a21d9449987b90573077c304862883671d9449a87b71136215c18e81db099a1e8c3cd84ef0365076e47d889b0eb21d5c36883c90b61039e05480e7142619146b840e78316181c3ac875702a208443b2892b12622e2c44d8d2f03b631ec3a9874b03e60c1428485ab26e2039a0edc653061602a4562914681cf173c00f40a98152039c509815103b61d9449a87b712661ee44988bdd1a5e2854a1b895f03160a64393872f0e620aac30186090f2a26dc34a842f102e01540c487490e1631ea0c4c18905710aae315828b1e46077c15e40a981ce05440ed876512661ee44948aa912622f74697892b142a50dc0c5889d0a5a14cc5068a0f01520afc24e82ab0a66283c4af829905661a340f2837913e6042c50442bf8316039c509815103b61d9449987b912622b545ee8d2f142a50dc4af8bb315421cbc159906f03be078c4c982bd8d2a0ae617f87528153062c073943702a2) (ReplayFast.packedGroup 6 0x18603a81d3005e06e40238061031646fc0c7853303c204f40d681bb01621cb4395811907ea106c006814b0262138c2188179023b05740ad87ab132625e436f411981be1e2c07ece0b0abd02c629981bb0e96175c488890f0b9e35545e888fb043203ac098865f042a0b62030c14303ca062c0d6804700c202c41fa841b08be052c09880e390d621c442b87b9062e1032058c18b0f1608b44ce89071606157a030c0751182062c0d6842f086204c420d8321183e0fac3af82c300c2444c581822c808f0e4c05880fd028e053407e85f5072602c40238147063e1d7c08e862f00be0ccc0e6810501c645b418482bf042a31f41d389fe81c7051c05880fd008217d41c9831f0ebe0474082813f038a062c22181190416017418f80e2829b17d40cc814d1575067e0cc855a828f02c418f83930afa037c568822326c202dc0cf814704b608c20d5c041027e0afc13a8249203103f6058831f072600341ae835b01c24eb2023c2b101be02c4568857d08460b6c08f8047048a03b418f83650666088c1d488510fd6025405b80fd035605ec0c542b18162515457c82cb0ab6062c158819885970e4c0de841b06b20e4c0588047048a03b45ca9455063e03b41c58e33057f010409f8278848b02c418f818b28aa2be43af824501be46f4160855f031e050423c853325e10916058818b063e0e4c0208245020a0ac409f931100ed09161c980b1029a515457c819915750536122814c85630c7c1c9923b06ba0b2c20d842315f2038e2ad855f15b60cb4088844d02f602da058c2df01c602c48de818f01be0c6457c855f08f20b44158818b1c3a22e45e88d2f17ba235469482ef0281038e05880df06460c94076839306be088c05b815307ea46f416882bf035a063c0a5813106ce062c1e780e310b50c8e0588393064a400a18cc42115850bbe0c590790c56171c0aa855f0dda00bc7bc832a81c72c743dc90790c56171c0ec855f028e11e407142df816246f416882b10ec60e74498892912662dec4b18d2f179e1ee40c5837f1caa088485880e685a307841ce8546857f106c84e42b1952202c2153c6310e5e2cc214ec681042a31ba13fc033019d098630487aa84b310dc209413b874624d43db89c30275006e0c5876b12562e2c00d423d8c120ca200dc01b14d6298c377926280371dac4988bdd097a13144998b8700021ee46978d610532129439489ed0e620aaca30928f0f8a362430490ef0b9e4e3400d422d837200bc0a081430e521d2c487891711f61ee436b8c8a842746f41b484b700fe1472105c0af10e5068e0308af90ab6068c3c5419d8d8200bc0dd86cb033a1b320f9c173148626ec63e41bd864a265403b41b58c8a34620d3c29d0e821b920accdb30d221a3c11e82a68253162405286b915f20bc205fc1bb0d2a075c05f83bc824714b43b185c917e5024e3a2892e811703949ca929a805f07cc0d38213027a09840dc812902821ca43798639031600bc376808b1222243c48b891917a223ec3dc87b7129e063c04982cf0de61bd40dd86ed028607943d786d70c56171c2e786d30c12181c3c583bd054a0fd434a82df08c1024e13081290282062c3768213027a00bc0f981a703721bd4379808b122224643db89170f7232b46a881bb035a1cd415880890126048c13f815104061194611840902c5048e0dd808908f218b4262862b0b9e0afa049c12902821bb4109813d005e07cc0d381b90dea1bcc130808b122232b40dd81ad0e6a0ac4044818b122e1ee431586090549022e0dc81410e5218e40c58751028a09640da80930b1239640458af9045a1a02049c27f02a206b40a0818b037206ec0a181e50126332447a88f70f721edc316862b1836171c2e786030c12181c0ac4093860209fc0d8820b028607940a881ad0282062c0dd849d094a048c09881bd045a2be43c5855f226e107c7d5915f012506f60de93bd04ae0b440408093226d09fe2c9822f070615620dac1ad0e5206ec23c827f093a129457f82ef036a054403ac075250a01da0dac041028606b4180818b03760ccc0d881230262023c3af93190ce209e2091c3f708620fbc091840d036a0a8a105cadf04161fc2177ca9100462f84076815100a20fbc0984259831606e40a08639028a096478d8479060e127413fcc33199109660dc814103160b3c1778f1b02861d7410391d503ca0c1c24e8577096e332412c851f11de23d4098879510ae1ee413f842f0f5e0c5e315859f079d0c1e06c8111178206a42c242ef8d022ec41168af90f160d642af42cf820e398a130c1b9025205040c5802f01350236469890f1106023204dc1730b9214b439481bb000a353c469890f013505160f08145031d055e6618fb11cc504a6109813d0dda00dc16741058392041201bc6b904c2055c12683350e862c0409480d9006e0e42167c2cf042604f40dc81ad04062b8c37686b902a2191433d8131086211e433e82150de61bd417742f783ca3c94206812310e2167c7f042ef87ee2af441f883b17ba21ac2628c7f08bd090e2498be70699024e0498243120109fe1fa83f719720542130c6491add091e1038390814b191435c8fa28123002c4a7818f0b122ec408591d4809f0a1c027403189c6029473e402f805e0c2c109813d0dda02440d6814b061a054411781f3034e00c460f841b1ada49e437e80e5272a)) (q (ReplayFast.packedGroup 6 0x3d7c07c84a30f961ed40eb82591b960622070c30d031614cc72a83311e4606ec01781d310f205ac64e40a98e02315a04cc0010422026405489770162293a054c00104221d94495809912661ee44988ad517ba34bc41d8b8b009a062c0548ba70162294472a862b00f20a9c14c8731011102c60c5876512661ee406f8929179e04e43e989311a5e089404e40a981d202a4193818d1762110c326847d25fe304a054c00104221d94495809912661ee44988d2f113620ec5c583c1009a062c29f8227016202a45578a211caa32d43158079023e0c3421c84370006173c228845505560ef42b68b530ea214243ff888d030216ca054c6850eca24cc3dc8929179e24c4697818b0152037e0f185cf17a502c61138765126a1edc49987b912522f3c4988d2f031614fc4e180b11442395465a862b0276171c1fa84590f161bb459b40b18d0a02a60c581390fa6089c04ec18b1caa18ac0d984a3134206bc0ca4099800208443b289330f7224c45ee8d2f125620ec5c58935078201340c586030c0a1824303896f149e01e404c88c514a20a6439389b7285e1cc48ae88290f36151c146830d09ee227429d888d030a086c3ef40998316181452786030152151c04c842f239a02743ca40998eca24d43db89c3013102a60c6915d013b294c393895281331d94495883b1716293c03c83c103160c341988a4f12de1d944948aa9125623ec5c58a5323de0b14799848905aa14ec3884061899a132c0eb40478f36086c44640438a1203d2013c58105ba4f32006c55f0cda1482005c55905e2124433991388003011c030800b001a108c2fa809d0002037c8df876b12562e2c013831f0afa0eb410a804301da02645278ca90abe18bc6d740998ed624a45e7809880870e2c1c6844b03ce02a2013c061008e002c00685f5013a00048df876b12622b54494841b07ea010c3608027016228842188a3081632f3c0c58605016210c44b1894f0365009e023806100160fd420d800d0bea027400080430d8246fc3b589350f6e24a4554892b10ae2e2c0c584e308ba117c070896f149e288451882cd03c6386c6e58305079e0f341de815f004d0386023800b07ea018400685f5013a00043b589350f6e117c22e841b00861c544948bcf0316138c0f181df0fa60c0c18280e109464fc2070d1bf0ed624ac5c580df039611e47bc832503823352058c18b0c0a259c50e84ab0365010e8df876b12562e2c02182f90a8a051c3d24043a37e1dac49a87b709c6117422f804312de294c52787f3022d010e3b589350f6e117c49987b9126234bc5bd818b09c61814021818b0a6643140868315064a2004767404383be259c51c8a350fe606540734001801600342fa809d083601840238001063e062c0588043020a006c23c855f06b20d540d540b18016000400683ab029901d6303862a80870c7c211841b1e3e29dc3af811100ea02da000c00b0836011c03083f5001a17d404e80b100860a4c3b58933170e000449a87b70f72062c0f28465134a2aec08684390f5e18ac30382a28087138c4d28abb021a1dac4998b87000224d43db8929155224c456a8bdd08ba117c18281e5022e2ebc63f89f7054e130c70d8a01093a010a013c1f7004d02c6005800d0bea027420d8061008e138c1fa80e105f20a4c3b589350f6e0fd42a281e508ca0c046429065042a11e42af835501620afa070c76b12662e1c00089350f6e117422f8305060651845d787f3011102c61a880b0810318c4218802880ff173c157801e80fb06141ba40778eb216c203ac1cf02f6161403f812e801701d457c811d001601d457c8325118d002e03a8af92856002c03a85530b2601dc109400b80c2011c03a876b12661ee400585c70c4a18144e9407580ea3c1407e40758f1601d418f875f120e157c1d581bc80eb1e2c03a8061008e038c70586ed237e157c03b813f02f2180c4ce804101c2020403e84b721f616120bcc76b12562e2c2db89330f724b4491b817909d226c20bcc76b12661ee44988d2f16f6039a03bc4d300ed038e3c580750316018402380e301be072c27e83190e41038e376876b12662e1c0cf80b904ce038c0a3c4790395038e3b589330f7224ac5c589b123de181496840e181c20d5c11189b881c309b4139820d04ad018603080e301c21e2404e8787027a06ec0c5805b031e078429982c7028218c4253894f0f622d2469c8bd105ca079439788d5081d038603080e3028e038202dcbbf00b5038618f80e12769051ea158af881c70184071945515f10276006841b0e32124404e81199502157a071c02f0372018407180df1eae063c1a78141058232a2071c061063e062c11681050332134c55d40e181c226d2030c06101c62b8406f8f57031e0c9408c411b86561ce426c41198316157c56284790282253c7a08d2881c701840718af90f1208ac1928a7706c1038e0308075008e04640c58131035a10c40a5814303ca03f41fa80e308bd03f69da878b01c203f208cc41b0642307c9da871501c24964111811a80c3018457c8119023b037c18c41198286018457c82a90b8e06e40c5802f00ea04f40d681bb008e08b43d782010e8e235446988d70e5a1cac6aa8857113608ac08c814b026210c4206811d07f618243e08993091220ca08ec72b0e5a26c424482d7023a1b1c2d74119864235b4058cb030ebd) (ReplayFast.packedGroup 6 0x325a023cd610a19010e0008211001e01340c58685008e1b040218977146a0c3c1fb80e10796293c3b385330c0a24ac494883b113a2f3c60a834303ea1f4c76b8473023b1ea432140e180020134021800f146a0fdc023864b0422062c29f82f9144a03843af805d015e045c4f589fe81c325dc52787670c0a24cc09d87b91ca9010e0238863008501c631a888f0f521f84417807125c9010e0238001001e010c562805d015e062c29c85330a761d546b486c10d0a0844026853f0eca24ac4948933126a2e2c41d885715521ee43db8b23018e038408b811d025f0fdc60a8b53043622343da882b0fc24b942d385a319323e62070cb23146228841fb8c151aea086c0704043808e000400786c10d0a0844026818b0a7e017404a8d690085047650e89f70152039a08bd08d06a63d5a073c1e506e201d407340438eca24ac41d80c7164624cc3dc88571f9a227431a888f0f521e9c3f0882f100a045c495883b018e2c8c44d8a1d023a07541a19069057a060461886070085047620483bd05fe172c277405d958a192c39c818b041e483488686eb00ba145c12e411787ee4b941a18071929a01c47cc40e1a096178a023c68500020844007804d031614fc02383cb1ad203844bb8a3505f2299451283f70ece03cc495875510ae005c06d40f387ee1d9c49589291266075409d883b10ae09ac72f8aa90f722b341a18c27012e10ea070c04d031614fc10887671ad2038429c853b125620ec59189350f6e24cc3dc89311a5e044c51c8a290a8a0fdc0794113990a1fcc377821b014622343cd8609055503ce4e18dff00b103863b3892b10762c8c49a87b710ae22747998635147228a42a283f7138637fc058cca302be0162023c00f00020844026818b0a7e011c058409981b219340c587d302721274076824f013102c63b3892b10762c8c49987b912522f3c5278a3514ca181406f8533061e30541fb939b01e60d0c0fa8ed70f6a1f8460e80ce808f0004007804d031602c41088767125620ec59189350f6e28c49c48e9514a6305483583f7113a0ba43f9804681630004108800f009a1d9c0c58605125620ec59180b08133094c56c401b83161814058400f8132003c78e8331003616240118089896e1874a2f4027811218b431585cf004d012e0928ad703f9006e04c800f066204fc00d81411e3a04f40dd8001009a062c0208143022606c40f281ad01c2238447488eb16161ee43db82a70f5e012c31585cb0c12058a070c13d01c21bb42da911f046609dc12b948505f606fa070c1410c6210f432f400f803604f40dd809907820004026818b005e06e40e980e1028208b439482cf0e96003c10181ad1222243c697821d04360c3441b884911f622340fe86cd10560a22070c01b027a00040dc81d3005e026408b858905ba038208bc0e3009a06ec0c58041028606c40f282010e4e1cac567811711d22e2c3dc890f0f5e18ac3a986090545045e0c582010e561cb40f280a90cbe1bec10a80e711ae34bc3a9830104de09e412586a30d3a06a42c285270ebd039e025862b004f159c130401b80360004108876512562e2c0138ba7126a1edc49987b912622f746978099009a062c531829913da039c09781131449012e2e7905e8037009c0008211013201340c5801b01ce055c02540e78b123c74070c51b0bea1254353404b8eca24ac5c58ba7126a1edc49987b912622b545ee8d2f10762dec6b080790152012c14c82a70e621ca415580891452182408e862c809729ac51386ef0fe60c34073828f0b36227200dc0270002084404c804b0226006c24480e08227110c1938f1d032e0e441248307035204848ae40e18eca24ac5c58ba712661ee44988d2f16f6062c08b86030c12181c089915c809700041088027013201343b2892b17162e9c49987b912622b545ee8d2f0316012c0868a2713ea0da414c82a703ca127439882ab056607e411e404b8eca24ac41d8b8b00f224cc3dc893115aa0c340258631054e0494054808905663b3a025c765126a1edc49987b900962804304860703ca1ebc1b880710b9e27a2013c00104221d9449a87b712661ee44988bdd125620ec04c804d0316038c0708a25266a04bc2c480270c0632d43158e550b8e156c2ac80b908f20d145a984c5056a31fa097c977175e48dc57580750c12172c08ec5cf02c5038604c80e101c70c9c08240e186620004026822704221d9449987b9126234bc5bd8099031603842c480270c06038c3b2892b10760c3406389330f7224c45ee8cb50c5639542e38e5908f21582071ca29216209c2070c2270eca24cc3dc8929155224c469780e10c664b440718a2881c3062c1e0822701c21d9449987b912522aa44988d2f12562e2c5bd80a9022e038c51489f51e6607941594117a5a21bbc07340e38316180c304860701c61e54089c72718621d4408982a481c710bc2f88a8d274503863b289330f7224ac47d883b17161d5c1868311062628a485889f5015201e483287af0b9e1c4204cc001009a062c04c81bb027a063c0f080e30282038407ec3930406040409a40e38a66253c25386311a422d2445a8d390b962e2c398872f11e20222070c1e10d0a03a40708327031a2ec4221864d08fa4bfc080839081c3062c0c78533027a06ec0d6830d01c2235446b88dd10922f4443c8fd11a5e1edc8498e1d0ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x62c036808f171a0a6465a87270e52180c8ae879514524a3c21785891dea309a047c76712661ee44948aa9126234bc0c5897b14d632d43d788830c5a180c3048a01032a16247308b370b02289c22a80ed184d01b6052896f14a2294c37987db053101963c583f5226e023c248855f0ab201b403280b9061a0a74086864908860a6c3e7409d8316037c04e405196ce1e1402880bb01ae157a05dc66d157d02965288eff14a502760c58605129e04e43e9897b013901a6571800e80b3013402c86470e1e1e2c1fa91370922157c05c829c80b3191c387818b15f217d414b82650d620972023c0bb01de04aa021c31105c500ae0528af8801f00ac021813d00b205043188001009a003c09883f7061e062c0dd80470742050c167818f03c214cc44e887b10f220dc477890f113221645658f17015223c4034843315421cc411c81c3095a39e44a640698c6214cc44e88ef00d101d60dd802f03721ca40754047808601640158001009a003c09883f7027a062c058804710d6234c8358157028607940dd807500e307943d782a308c9011e0238001009a010c09e800f026201640a083f7061e20ec1a0821b00e102a60ae8c0280e300040268b8b11e2215c3608631061e062c0dd84f7113a02a403840b1828218c41fb830f0376063c0f08533113a21ec41b886b11de2264565906b028e3c5c478806980d21c0417f85670d2a26dc2578bb280d318c443d8899113a243c7c986d50ea60a8c4c984e50b55011e0218059005604f40a08631000201340078131031600bc0dc8729008e0b3c116404782820c3c0dd818f03c214cc7c3887b10f221ac44c88fd20d63c5c075402b808601640a08001009a003c09883f7027a062c29f8203035a10c4015818f008e211c43587731bfe03b40a18be10b12474a023c131086218c41fb830f037620ec42b889d008e070a015c141035a04c4187804b086218c41fb81bb0a6643540ee86c3113a00ac0bf8869107208ec47780fb01f2270c1a18bb3019e1f8c4db405980020134021800f0262062c02c82030796063c0f0853310c6017609e802f03a60174469890f02aa18aa02ec1b9005e06ec5c58857113623ec32f86fb1e2e01a410d80b080b3003c021813d00020164423886b116a045c0e986370c6a01741e581e1031e1a140c58101135212746ef405d826201341fb81470d0a06ec0d68d750bc6017404a411780860004026800f00b221ac48788d3022e04c41e5818b10c604d20a3c4331f2904d61fb906b037200bc0f081bb026a1d4c3a584550e560a8c3144135837200bc0f081bb08ba1d2c395828a822f010c000804d001e04c402c886b20d622d442383f7061e062c0d68431183637fc22e89c303b2050c18181350e72192c08b8839164a070c1e6815304f61b948868785235d045e0a18685061e04f429f8343068202e410d8117035a063c29986c304fe090441187e6826b0c0c1828131035a10c41fb813d037600bc0dc8135107e20e456588ff164a03ac0e1872b02be09543d541358d0a04c41fb830f027a0d0c1a080b90436045c09881ad086206ec0c78269006605c202cc001009a010c007813107ee0c3c09e8b8b1076215c44d88fb0682087410d80590796218c0e98134827f09ec2d241358316063c29981e11e2e04f40dd802f037202c4034c0690e5a03aa058c1b91e2e06ec058815f19462bec07a40b1837200bc0dd819d01ba095439582c90b650166000804d008604f40078131061e0fdc41d83410436087442b818b037606b421881c3079a09ec02c862f03a618d483486590e72253437585cb098e20c202cc85700020134021800f02620fdc0c5830f035a10c40e1883b027a06ec29f889d008f056c0af843107ee14e42d385a300b23c947b68cb08087003c000804d031614fc1088043008e28d4531830f07ee1d945a9892b126224a449989351076215c27b8d2f15aa2aa43dc87b7182a02c424f906b07ee0c3c4bb9121245e14ec09a888d023e1e6c15b86d4826b14cc52781ef03e21a4c1e9849d0b4e168c66189f0823f1ed49c740b1946a20ec60a830f12ee0be45128097187e00cc1cc409787ee0c3c41d885709ee227460a834319460f3429d85a702b6168c0f88c990f4e1f9c9cf4071861e22344a6882b07fe15b2023c04700860004108800f009a062c29f80b10d821d94495892912662e2c41d8857179e1ee45d38135061e0fdc08f80c7068618dc318807102be446c04b8ca3140204e421783b1065a231209ac001009a003c10880430eca24ac5c58ba712661ee44988ad517ba34bc41d8a3700f204d2097c631025d04d6318818b025f0a64398813e816301346b08765125620ec59180b1023f01341fb830f031614fc41d889d182a0d0c29d8539043622343d387e7026a1d941fb8933126a1ee43db906b08be10cc03a879a816328dc3b289311a5e28e43778ff2808f003c0008d6900860844026818b0a7e011c3608765125624c44948933126a2e2c41d885715aa2aa43dc87b7174e031c058889d0a7614e4097818b143a051c51b40b18c6218d451b8a2708a64c7c1fb811f138602c20a3c1fd027f02a4153802681c322344154047801e00046b48043042201340238765125620ec591883b031614e429d853f12661ee407083f7182a0d0c10d87a70fce0acc09ac1e30e25038651c8a370dde) (ReplayFast.packedGroup 6 0x323c9d889f880170004005800f063e0ccc0c580a1002625dc5218a65146a17242968763125624c44998d2f0f7200b444e8d61020a05a2016c5c911060c740ed831b099a00b2009c33301420c7c0c580130ec624ac5c58123017249dc10a8e96802702845238a2f002613040828c971489004e3b189311a5e028c49589330f7224a43f9863312d6062c7998821063a004c0ed84cd0f3e1eac30492c080271d8c49987b912522f3c4988d2f12d6062c2e785cb034a1ca45228105147e1f4c30289a0801f0c7c000841b08860024170400b8316000400589771486299451287630a5a17241ce892b126224a449989351ce6215c44d88fb04d634bc55487b90f6e19ac441800f05f228d40428e1b00660c547c38e5f011e1e7c3da83f90f560bf406e872d050a1b3a007c18b0b92220c335839d0a5a39cc05c8a6512ee106c1908d6d05da054c2d884c9051e0654316400b83161d8c49987b912522aa44988d2f12562cfc005852d1626004c1e088210b92220c02f8a29044215143358315001e195483987aa80bf14b42e48d23090a220c3778f33063a00b63d180288027062c3b1892b167e002c589800d0a5a24cc3dc8929155224c4697889b002628a41108a39024619ac2e4841b064202e469188831ada121417681530b62134444a8893024e00b432a90728027062c3b1892b167e002c589852d12661ee44988d2f171624a464286ef0f4a004c50e87f307c600a6051866b0f35004e0c5800b0a5a3ccc1858c85042a106c6b68a790172455a005c00103160ccc3b18929155224ac5c5896b148e004c50f8633190a0e7410a800b145e10c418a802905aa036a005c00108360c846b6835b0016307c93c86fd00be0edc045400b80023644005408f862a051c1e7815f0bc5022659f8ecb167e14b42a484851f9a271c034408583c60fec22f402d8eb2301c0164075913614b42d58069099a010c40140698a5a2cfc03440719716010437d8b3f0c6625c43e8889d062600842a6833d23e101a644d854b03023eb2032c30d0a19010637c804080b34f04a034051844e257a022d00b1cd20ef2020c6fb077900ae29685d524cd008e26681d680371eac34a856705fe12346c4400b88360c846b6835b076e002a008c39d1ae9003e2968765126a1edc4958b3f001a137c36f845f0baa061c739400d8a5a389a005d39501ca3f9a000c00f0016191c3af80d9001e002c323801b0ebe000400681910022062c098870f02a206b40118589005617d414a8089026d00ae00d800d000205440c5800f0016064409881ad00461624323875f00221c3c7828f571b06034c0d1813712aa4ab200dc00d0002003c005819100220504323870f0316063c0f0853317ee348445c85c717ba3c146948479023100460c581310c8e1c3c0a8873900b21b941e5890b041e06b401180af0b123d5c022829115f1002e006818b0002054401781b9001604c41fb8011028218e4394874b121e215c47d80a90ae2322ca388075099a13241428281050e078c2e7815b017e064a008c001001a05440058131031606e4007801100360f2c0d68129004710c41fb82f70285006e0f08645031600dc35c801a80230004006800b0372003c011800f12160f2c00080930d7201940d4826d15561d0c02081b10022456c8b8810f1ded008e322875f03c219140c586b901b2006e0c7815102620fdc0dd8203035a10c472282351aea247c426884f060a0c0c3dc85111caa009a005c18b001a06e4017800f000205440dd83c100d205041a78729045a1d2c0c78911121e16245e888fb001651c457c80910552080c0d680ab061a08ec7f480e11f0d00360288001009a0844007800d0e1e191c0158765125624a449a883b15521edc6b8801b0ebe008c1fb8b530efe124406c8071026e048414f4071809a20ec60a82111646062c29f810d0b1210c40198453012e30fc1cc40238c8e1d7c3b2892b10762c8c49987b912622f74697870f031628dc14c87270dca1b8c059820f12aa180c31581e5004627da00dc765125620ec59189350f6e24a45e78857031602141fb8c150152051c10a8ce508f21d9449a87b712661ee44988bdd0316006c26284bd14a2129403883de810b274451b40598c8e1ae408d400d80a20004026818b0422003c29f802b0eca24ac4988933107634bc5ee87b916460164042830f07ee2d4c05c808f03163c6c00680d9022202dc01c817b0bee4892006c71b15f20032047c3f7061e2d4c3b2892b10ae02a441d8b23126a1edc49987b912622f74697808f05321cbc39489b700e228a470a87e31f31023e1878a6b002e289a042ca37147201b6394829880b31d94495883b164624cc3dc8929179e24c4697809d14a21d9449987b912622f74697818b00360a643948a5280570164015401788620fdc3b380f3125624cc0ea813b0a7614e442b87b9159a005c21d402b801e19143af830b0ec6003c015892b1076003c3228001009a08443c583f5010a0d0202cc00f0c8a0144000804d04221d7c02c86ed18621c9c032c71b15f22d9c04986b9239206a406291790f2a035c05a81c72359016632291ab0ece24ac41d8b2312522aa43768c310e4e006c5188a21156e44d2028c00f0002084402c800f00020844026806900a21d9c495883b00ca2be415485c7126234bc4948bcf12661ee404e8aa917ba)) (q (ReplayFast.packedGroup 6 0x14499a830d00e228a201ac009042201340c5800112d6291c52180350ece24c44998d2f0f72044a01cc009042201340c58001098200d401c8e9504221d9c300893280731d9c4958933113a1ee418693db144100d65238a1f148618cc0324011843a101c029400b87ee10c40478d74801300040058011006a0022007c4790199002600480390022003c323870f035a04c4218818b029600040b985c90a5a08bc672924d08f21ba4371854904f61c9c45388ad167e2c9469788d31a4a0f3201cc009007205040c5800f0296000404d81b8807302b4008400f80120044190800f02821fe4004802f037218e4394818b0642106c000800902e600442e4852d045e02f46b680b901ca152c3628fc3114d00460058001001205cc199813d00220c7c08281cd031617240a0852d17d9004e45587d68023062c000800902e6172409e852d00260504008814b1eb50046004813d031600040b9801108b6050a009c009000205cc009850f005b062c2e4813d03a21a644d688ad167e22ac5ee88d31b761314316849d18fe07a438084c71021004e00481b9031600040b9801302790056303826080271a645a389d88017000400481730316063c00981e10b92002ca2c8d3d0172060c0a040138012063c0c5800102e6002c009870f00e61c940a04013831600240058013029606e400a81410c72051200ac0090316063c005800102e6172429681ad03c233c41148142802700240c5800102e6172429681ad031e0784678814308360c8405e4011876e106c190922b06b6088c068400b801204f4004818b000205cc727818e8013002c008831f0ff21d8c0058011002a0024009831f031624ac59f802d0a5a17242a58549017211e40278ca9040e02dc01c817b0846066c1b0866f0f1500d61d5822f0bfa2c7c923402d92661ee44988bdd1a5e004c0c5800112d62914a108298802b1d8c000818b0022130400a800b12562cfc2e48102804b24cc3dc93db14a100563b18001031628fc3028013098224a45e792d280130c7c000841b088600244e68ba9014e05dc250801505e6125a009c0111a7a002a008c18b002214b400580130b92348c23c822f19c90046000800b00261c3c0398647031625ac50f8a45073a1d944988929126634bc5ee8aa90f7233a45178011045e339423c84bd0d1a0a62009c763007600b40c58025002624ac4988929126624d46978bdd15521ee43db852d167e152c2a48b13006a28a41108a390a8a29ac33588831aea0c54019846b030900d62968b3f1626016c1ce803480b701b4513403580da28dc98f8011010a00d2027c1eb0e2e2bca01dc0250016062c20d832114f6455c05c803a805b002c0128013031600b44958229242d00b62968b3f23861522012c0130016062c0008a47143e0e743b3892b126224a44998ad515522e1c3dc802d004a29140278f871cbe14ec02aca45148e25ac4418ab505720612027c001148a0c2c18a8a2f08362ad41b7822f017a35b408a89f8804b000450f8645001e28bc6ba8773046a03b401285850d6a1d140d44035862a397c47d889b10ae09ac44e808f07f200d40af815d129a0f1406e86f312ad00d62d886c907a900b61ce876712661ee40ba4013831617240058001031625ac5238a1f073a1d9c4958931125224cc49a8d2f17ba2aa43dc87b7002601b452240139136215c000818b143e0e742e5896b0d0a003c51792cb062a35d472f80130b36168c2d08737009e0f52009c18b062a397c42b839d04d6023c1fc84df129a207c1ea82850481003e190890a8017062c000800b00260c7c0078a430a5a1d8c2e4892b167e152c05c802d0002004c0078a430ec624cc3dc818b0b9214b4527860517a600d44f8402d80b61e1c4da400f805a062c007805e806b07640be402d801e004c18f800b0666062c000876312661ee40168174801f062c2e4800b00260c7c1998001001e1304016c2c7134a073402d8a45276e1e1c45180d515ed003e000800b0ec624c469789290316004c0078a2f0b960c7c1998821005a2b140e68a4500fe4eda016c01300021d8c494818b179e28fc302802d15ea2912016c2d30315004e00586c103160004009803512ee290c51282f9146a1d8c29685c9073a0c5449589291266455c44e8b3f15521ee401985491c3619ac441802d08d607ec08e40358026002c0008055006a062c02fc52d15610156009800b031600042e480358666062c4b58a1f145e1d8c1ce8315125202045548a4500221ce4325823513521a6c357401380160ccc0c5800108360c84043884b002625dc5218a250b921d8c296839d125624c44948933126a455c59f8ad515521ee43db85490cd6220c00f85630212143c3ca8a63085e00cc01687af006a0562016c75708da01f200fc5c902d1004e009818b0a5a2ac400985c90315004e0008a1f0026007c000800b0ec624cc3dc818b0026220c49a87b712522aa44988ad512562e2c1ce896b08360c84043884b066604243ca842f0a1e291409280550c4a182434a8815005a1c04013402d83e60b5410f401f8ec624cc3dc81750315004e000800b0ec624a45e785c7003e1304009401f8b8e307c376841b001600040c585cb0b9e1d8c49a87b712522aa44958b8b073a0c84043884b066604243ca842f05aa143c52281f300aa007a009c41b00020c840c58a3f0c0a) (ReplayFast.packedGroup 6 0x2c4c015852d12661ee48ab85c90cd6030c2a484790032005c5148883003e397c44e86410f3e1ed43d582fd06062cda00fc18b001201341d1876712661ee42e4888312562cfc296854922ae030c3358b13005624d43db89311a5e23ec44d830b0eae35a41878311112e006c181872d08ba10bc3a780310dea007200dc7c900de3fea00bd15701861d9c4958b3f005624cc3dc892915520c3400a80168033000c38781b4802f1d9c4958b3f0a5a17242a489330f7219ac5898929155224c46978685110600e401d4015861a19ac2e48b3f06962c4c2968e5f04d61e7c3d193db0fda200c07f8eb31f7e005403440118002002402683a30ece24a45e78003031600441e58035147e181436d856a802300040048003002e0044523401780060004387832b249a06d2008c04d143e0c344b583a30316005c5718a2e801b079402383710f3e00543154003800604f400c8141031600040b985c9001a004444288d3006618b2008c003001201340088001031604f400c81410c6205cc2e4852d167e152c19b889c802300040c58009009a000c09e801900220d940b985c90a5a006c43588b511a623bc487866b1106007c01081e3138610240208465061e1092010c18b0b92220c3358141001a06ec0108993005a159c4db8750801b1c042469467001900b6478821d080e34d2010c18b11060c3c0988cff061606ec39390e11cf208d44c980570e9a212c017401f831617240c781e1016240dc09c8131028603b4193844321d9006e000818b00120134001813d003200440a0863102e6172429681bb17162cfc41d88f10056003476585490ada222c242802100860d040f683f507ee04c419384431752273413d81ff046a125a008c14102e6172429681bb035a080c186804b0082007c469866b11061a5400883bd00362d1c006401191e22cec008401f82e614b41868041009618c40dd8b8b167e001409985f311e23b2c2a483f705fe0084445882704760a340ff40198316000400181730a5a00240268685003203f4101813107960784016805c8033000c0008009009a062c0b98019108e234c487801f0796013e2e49079031d007e0c581730b9214b40d6830d003e010606584091689007e0d6818b02e61724441866b003d00ce24589ad0ac1007e1868685027a06ec0c5801f0d8200e473c899a803f0c34296813d037600bc0dc81d320e61a5443b88e1008100660c5813d167e1a62001c009042200cc0278003009a006400f876680a314b43028bf6803f24c4697818b12562cfc589802b14c624cc3dc866b0b923a7429685491106016c028801e80b718ec31e879f136e00ea028c18b167e0d2c4ff852d113a4484185816d146900660278009042201340c5876712562cfc015852d12661ee441d85c922ae19ac74e854911163054028805b018e006202dcb3f0a5a17242a48485001a00ac589889b0086022440188930c0e019a028cb3f00562c4c038404f80020024026821100661d9c49589311a5e2b5449987b91486062c5c58bdd12d6291441d8079025d00ce00180090422062c019804f0ece24cc3dc93db0796293a027c0330002000c0048211009e013200cc76712562cfc0158b8b00323f347678313004212d2027c03503161d9c4958b3f00560034589883b171601e41de85c922ae3a742a48961111e3222019c001000600d40198a42806b0f2c260403380020024108876712522f3c0c58033049a26a424e87d3147e07241c391cc80672f3c0268a470c663ccc9cd830b145e0414221824d147e03a4041809908f9000e0048001000600d2005c9330f7224c46978567002a26dc314800b0ea1000e108804d03161d9c028892b125224cc55487b90006013c2968033266a289453185c90cd6220c0fe8e9d0f3613dc20b889c8067013c2968032809f1d9c49987b912622b545ee8d2f125620ec5c58a1f14862914008812e8017115422c813a800708443b389350f6e24cc3dc89311a5e24ac44d883b171624a4028804d03161a1439c864b001614b450f8a430006078c2e789c300c6189a001c5390a7614b43ac875515521b040278883000639e431286090071000e0088aa9077a159c3da886704b2000c10d80f100b60b52027c0110a5a1d542cd85a30b424dc407a80e70005002e026818b009e002a02dc6ed0dca220c13d8695046e1f72027c2110d0a1d9c4958b3f005624cc3dc8929155224c402886c100664cd451285c90cd6152444180391a5e00ee7b2899a8073378c4d740338ece24ac41d8b8b1f9a172403c889e803f24cc3dc801e80331d5c3b3892b10762cfc00680c71f9a18d411f80190689002e1088051143e290c026830d0d0a1d9c49a87b712522aa44958857031622747e686350066002c5174033831601343b389330f721ce4104876712522aa449987b9125620ec49a87b712622f7401c80330c12395201cc76712522aa449987b9125620ec34289350f6e24c45ee86c100661c0456682bc80670c3406383bd0ada039c44787bf007200cc2178d87012900e65cc803f0cb2131201ac18b007200d42b18009009a08443b3805112562cfc015803b0ece24cc3dc8929155224ac59f852d009e299451285c922ae0d2c3358e5f04d6220c74e87a30f3e1e6c3f68f590181013e3b3892b0a5a227441d8b3f0c6e18d400680c7047e455a01dc7671256))) (q (q (ReplayFast.packedGroup 6 0x3b2c5a288a7116203f457888430c721ca40188346802f06e400b863f003100863ab83130622006200dc18b037200bc2e481e30056032c80588a71162078457887d9079616a46458140803306e401785c90a5a06ec00c40118902006a002c173001e06e40c585c90a5a2cfc1a5854b028600441828005066e00840b38f6d0cd5008618883c10372062c2e481bb00ea181c010400583160bd400281408043062c2968b3f0a963b2c47d83c1037200bc0dd8757067a01d4404860304fa45740eb8727099a1b2a008c18b0b9214b459f802b11f6226c0078443064e0f040dc802f037600440f680210c12077c33585ad11ba054c0db87b708fa117c1c98440804319040c5802304f60a0c1f987c115dd003e0c581b9005e17240dd83f50812101c5d489cd02a609ec00788d30cd600841e0818b037200bc29681bb005218e431f8641002b05040718014805320dc47f80238d9a2d0c36840218a5a0c4c188833b01ba152c7108076801f0f040c5889b11f600447d686410c064fac366400d8016062c00081730a5a06ec004804d035a080c18685c9001a008409883f708622d140078e91108e21ac469877320d6051c22e88830f361a5418287ef008a18147ac400f8316000400581730a5a000c004804d167e20ec2a4800f00a50086006819100050036004804d0316000400581730a5a06b418682030b9201040dd81b9001a04c41fb8431168a3a44061801d108e21ac469906b028e1174441879b0d2a0c143f780450c0a03fc759401d87ee17242968b3f10ae226c05483cd05020a1c142825f0c0e268a006c00b001201340c5800102e606b410180030782003200cc0dd002e00642408e9b003722ac40840198ace174c3d588050e5a0584365873d0b61005e0dc802f0146075a008c52d167e152c2a48ecb1136008474d801c801b06e4296830d0b9206ec329800d168a032406180110c7218fc32081410f3e005c42388d30cd6220c00c85630029005e2968b3f107615240298479042a415a00ac5c90376063c0f0801680230c3429685c9037200345a280c3005e06ec41b88790eb6005447f886d11aa210c335888300a630fc1568217086e008c4ab400d8a5a0c342e480410376101c00a863f0c82006c2b180210fea211c43588d30cd6220c00680111d96229c45888751086260401484c90c5a16c4228809f06ed00a62ba8792804314b459f889b1d96152c3d180dd10063dfa00dc52d0376063c0f0801b0cd6338c10c401b8b92005e03d8b3f00d23b2c4e340158a5a0c342e48041037621e443d875b05d6230c46a8b4d109e19ac4418ecb0a96013c2b1801916fa159c2648f7e80231e7c00c400b8002002402683a30ece24a45e7892b10762cfc001818b002e002c296834b0b92152423c801500361c3c3238ce50cf6085460a834107ea3c14008805100d628c454189f7021613d4131819b0342053c9fb86e5040a2182008c009009a0e8c3b3892b1076000c59f818b001614b42e4854908f2006c6728215182a191c00a8011176228da00dc009009a0e8c3b3892b167e062c005852d0b9215248ab80c312661ee4335883b00b2005c96c89311a5e220c00d8009009a0e8c3b389330f72062c00585c9002224ac00b852d1106455c0618b3f1076016496c89311a5e29ac72f889d0c821e8c3da82fd00510056004804d07461d9c4958b3f0316002c29685c90a9211e48ab80c312661ee4335883b00b2005c96c89311a5e004400180150d82339410a8341080e220c00d876712661ee42e4888312562cfc296854922ae030c1a58929155224c46978a2727b600e400c8f650acd00563b3892b167e14b42e4854922ae030c49987b90cd620ec02c8929155224c46978883002a006e02d889c802b29ac00a8a2680170024000804d07461d9c495883b002e24c456a8d2f0022000c005801b0e1e00841a0821519ca090c012c3af0005008600186470012013400083f7176228ba00dc001148a002441d804d07464b6400186530316508452392050d2203dc7c38e5f046a130429d801b145e0fdc60a9031023d006e00183270886091c5d8400b802200045228009009a0e8c3b3892b1076005c96c89350f6e24cc3dc8929179e2aa44988ad517ba34bc00186530316287c0fe801b148e1c3c323800b16a60754010816f004a10c40d38a2e8043037c0104025943e062c51f816f035210bc3ca8727053100863028b1702ca3b5c01e400b800600040c58009009a194c00883a30ece24ac4988d2f15aa24cc3dc801710764b644948aa9148a07f400d8a4717ba0fd420484071e0a171c44186250c12002c3cd862d0f7e079422c84510ea21a5c1ba84eb007e1a3425f401b948a1b047c38e5f0e5214ec02a80f71b66172c0a44017801201341d18767126a1edc49987b912522f3c4988ad5125620ec59f801103160c2c3ab830d061e0c4400b805922ae0d2c2e48b130cd60cec010888300360c0c825845d085e0b9c3488a01223a0092010c66b0b92289c441922f0035005e18580030002291400b87f9148d005e004804d061a000450f830f145e110c185800303162ad411a839101da04e451f82070ebd004600b83cb0316002402683a30ece24ac59f801112661ee4001834b27b60bd44fd401f80061c3c01b40198fda1eac07f80c0802f062c004804d07461d9c4958b3f0022) (ReplayFast.packedGroup 4 0x172429681bb00060024026802f03720014098830f07ee003c00383050502005443588d30022220c5a281470f56030c00b879f042e201c1a04017831606e4017863f099a505c368401585020c141fb830f03762cfc42b88fb10123b2c1e68217086601844ab400f8cd602a459288d0800f0024026800b000a04c41fb81b9005e062c0008173001a17240dd8003000e21ac4698883003600440a3800f0c820a1c013802315e20942008c18b0b9206ec02683a102860bd40a087290119003e2e4888307ee0c3c29681bb168a051c06187c11346075c0088026800f0c3c0c585c90a5a06ec59f889b11f600ac765801d08661f0464585ab02820f2c0f040058316002c0dc802f000205cc00685c906ca14b40018009009a0f04007800510d622d4469866b1106005c003830508ba01bc173827d0032008432083c1031606e4017852d004218e431f80148043505c36640198eae1b3447e8903115651dc15d401788860c9c026818b07260e841c58143223a03b409c818e800f001c000818b001201340058173001a0f040018005121e234c33585c91106003c00d8021037200bc29681bb0c8200a443b81f121e1001e000818b001201340058173001a0f040018005121e234c33585c91106194c007801b0042110c19381b90a5a06ec00b80070186)) (q (ReplayFast.packedGroup 3 0x4c323810b025a041c99982a08027002c000818b02e6001c469804e80230c142e483f7061e14b45a2845d019210bc0a180d927b644740c7400f831601340b9813100220fdc18786c10b9214b40dd800f162a13ac27390ef27b618942a481d903ca063c30188a70286042c59288750b62054c0a786e5027e1e52007c173026217247e585c91106003c1fb830f0a5a06ec5a2814701921a5401387bb007e121c262401187ee17240f1802b0196056c009400780120134005800d000a00940c5801f00061c3c00081730b9214b459f889b0a920d2c23c81431506131c2d5860303c2042c9994005831600040058173001a) (ReplayFast.packedGroup 1 0x24800b0eee000400480030ca60034002870f0c8e007c012800710d62214469890f001e0aa40c58173009a04c400883a10286)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h36 h44 h48 h52 h56 h58 h59 h61 h84 h97 h100 h105 h120 h122 h123 h125 h127 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z4026,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,(R Z2381 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3647,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1013,Z1698,(R Z2592 u122 122)⟩,⟨⟨Z500,Z3808,Z500,Z500⟩,Z1163,Z1952,(R u56 Z2765 56)⟩,⟨⟨(R u6 Z638 6),Z3930,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1359,(R (R Z2219 u105 105) u123 123),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3501,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z868 u20 20),Z4067,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1525,(R Z2430 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3688,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1051 u69 69),(R u36 Z1749 36),Z2627⟩,⟨⟨Z528,Z3839,Z528,Z528⟩,(R u121 Z1249 121),(R u71 Z2004 71),(R Z2802 u120 120)⟩,⟨⟨(R u70 Z674 70),Z3952,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1387 32),Z2281,Z3320⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3569,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z921 u20 20),Z4114,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1571,(R u57 Z2506 57)⟩,⟨⟨Z428,Z3735,Z428,Z428⟩,(R u70 Z1091 70),(R (R (R u36 Z1823 36) u44 44) u52 52),Z2700⟩,⟨⟨Z569,Z3876,Z569,Z569⟩,(R Z1291 u58 58),Z2122,(R u127 Z2847 127)⟩,⟨⟨Z709,Z3976,Z709,Z709⟩,Z1428,(R Z2326 u125 125),Z3355⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3602,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z986 84),Z4138,(R u84 Z986 84),(R u84 Z986 84)⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z466,Z3775,Z466,Z466⟩,(R u7 Z1126 7),(R (R Z1904 u69 69) u97 97),Z2745⟩,⟨⟨(R Z601 u5 5),Z3908,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R Z2169 u122 122),Z3052⟩,⟨⟨(R u48 Z752 48),Z4002,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1462,(R u48 Z2343 48),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3454,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z4048,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1493 32),(R u48 Z2386 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3656,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1025 u5 5),(R u36 Z1705 36),Z2607⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,(R (R Z1213 u96 96) u120 120),(R u7 Z1974 7),Z2770⟩,⟨⟨(R u6 Z647 6),Z3936,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1370 u123 123),Z2253,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3519,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,Z4072,Z880,Z880⟩,(R Z1530 u96 96),(R (R u48 (R Z2459 u40 40) 48) u64 64)⟩,⟨⟨Z391,Z3708,Z391,Z391⟩,Z1057,Z1757,Z2636⟩,⟨⟨Z538,Z3858,Z538,Z538⟩,(R u121 Z1257 121),(R (R (R Z2063 u100 100) u112 112) u120 120),(R u56 Z2807 56)⟩,⟨⟨Z682,Z3960,Z682,Z682⟩,(R Z1399 u20 20),Z2291,Z3325⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3575,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z929 84),Z4120,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u127 Z1578 127),(R u121 Z2523 121)⟩,⟨⟨Z437,Z3746,Z437,Z437⟩,(R u70 Z1099 70),Z1860,Z2719⟩,⟨⟨Z575,Z3881,Z575,Z575⟩,(R Z1295 u58 58),(R (R Z2138 u44 44) u58 58),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z721 71),Z3984,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1445,(R u48 Z2330 48),Z3375⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3614,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u84 Z993 84),Z4151,(R u84 Z993 84),(R u84 Z993 84)⟩,(R u1 Z1647 1),Z2570⟩,⟨⟨Z472,Z3782,Z472,Z472⟩,Z1132,(R u6 Z1923 6),(R Z2751 u125 125)⟩,⟨⟨Z612,Z3912,Z612,Z612⟩,Z1330,Z2188,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4006,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1471,Z2354,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3479,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z837 65),Z4054,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1499,(R Z2408 u63 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3663,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1034,Z1736,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z516,Z3828,Z516,Z516⟩,(R u57 Z1225 57),(R Z1979 u40 40),Z2785⟩,⟨⟨(R u6 Z653 6),Z3942,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1374 u123 123),(R (R Z2271 u100 100) u112 112),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3528,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z4080,Z889,Z889⟩,(R u32 Z1535 32),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z405 65),Z3715,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1071 6),Z1772,(R Z2644 u123 123)⟩,⟨⟨(R Z553 u44 44),Z3862,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1263,(R u57 Z2074 57),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z694 7),Z3966,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u84 Z1409 84),(R Z2301 u61 61),Z3333⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3581,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z4126,Z937,Z937⟩,(R u32 Z1590 32),(R Z2537 u97 97)⟩,⟨⟨Z450,Z3758,Z450,Z450⟩,Z1105,(R Z1875 u5 5),(R Z2725 u61 61)⟩,⟨⟨Z579,Z3898,Z579,Z579⟩,Z1301,Z2154,(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3988,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1452 u61 61),Z2334,Z3382⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3618,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u84 Z999 84),Z4159,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u1 Z1655 1),Z2577⟩,⟨⟨Z480,Z3787,Z480,Z480⟩,(R u71 Z1146 71),(R u70 Z1935 70),(R u56 Z2755 56)⟩,⟨⟨Z619,Z3920,Z619,Z619⟩,Z1339,(R (R Z2194 u44 44) u59 59),(R u128 Z3097 128)⟩,⟨⟨(R u1 Z798 1),Z4012,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),Z2363,Z3427⟩⟩⟩,⟨⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z852,Z4060,Z852,Z852⟩,Z1513,(R u127 Z2422 127)⟩,⟨⟨(R u1 Z373 1),Z3672,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1041,(R Z1744 u97 97),Z2621⟩,⟨⟨Z524,Z3832,Z524,Z524⟩,(R u57 Z1232 57),(R u71 Z1999 71),Z2796⟩,⟨⟨(R u70 Z667 70),Z3948,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1379,Z2276,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z4085,Z911,Z911⟩,(R u32 Z1540 32),(R u57 Z2499 57)⟩,⟨⟨Z421,Z3721,Z421,Z421⟩,(R u6 Z1077 6),(R (R Z1796 u97 97) u100 100),(R u84 Z2677 84)⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,Z1274,(R u57 Z2081 57),(R u127 Z2843 127)⟩,⟨⟨(R u7 Z701 7),Z3970,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u84 Z1416 84),Z2311,Z3341⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3593,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z979 84),Z4133,(R u84 Z979 84),(R u84 Z979 84)⟩,(R u32 Z1601 32),Z2551⟩,⟨⟨Z457,Z3762,Z457,Z457⟩,(R u7 Z1118 7),Z1886,Z2733⟩,⟨⟨Z586,Z3902,Z586,Z586⟩,Z1312,(R (R Z2164 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z739,Z3996,Z739,Z739⟩,Z1456,Z2339,Z3388⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3625,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u84 Z1003 84),Z1693,Z2586⟩,⟨⟨Z490,Z3801,Z490,Z490⟩,(R u71 Z1153 71),(R u70 Z1946 70),Z2759⟩,⟨⟨(R Z628 u69 69),Z3926,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1346 u59 59),Z2203,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4021,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1483 32),(R Z2376 u112 112),Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z4027,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3652,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1017,Z1699,(R Z2593 u122 122)⟩,⟨⟨Z503,Z3809,Z503,Z503⟩,(R u56 (R u32 Z1172 32) 56),Z1958,(R u56 Z2766 56)⟩,⟨⟨(R u6 Z641 6),Z3933,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1360,(R (R Z2220 u105 105) u123 123),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3503,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z873 84),Z4068,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1526,(R u48 Z2439 48)⟩,⟨⟨(R u1 Z383 1),Z3699,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1053 u69 69),(R u36 Z1751 36),Z2630⟩,⟨⟨Z529,Z3840,Z529,Z529⟩,(R u121 Z1251 121),Z2005,(R Z2803 u120 120)⟩,⟨⟨(R u70 Z676 70),Z3957,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1388 32),Z2283,Z3321⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3570,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z923 u20 20),Z4116,(R Z923 u20 20),(R Z923 u20 20)⟩,(R u127 Z1573 127),Z2511⟩,⟨⟨Z431,Z3737,Z431,Z431⟩,(R u70 Z1093 70),(R (R (R (R u36 Z1824 36) u40 40) u44 44) u52 52),Z2701⟩,⟨⟨Z571,Z3877,Z571,Z571⟩,(R Z1292 u58 58),Z2124,(R u127 Z2849 127)⟩,⟨⟨(R u71 Z714 71),Z3979,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1431,(R (R Z2327 u105 105) u125 125),Z3359⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3609,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z987 84),Z4147,(R u84 Z987 84),(R u84 Z987 84)⟩,(R (R u32 Z1612 32) u64 64),(R Z2566 u58 58)⟩,⟨⟨Z468,Z3776,Z468,Z468⟩,(R u7 Z1127 7),Z1905,(R Z2747 u125 125)⟩,⟨⟨(R Z602 u5 5),Z3909,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),Z2170,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4003,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1465,(R u48 Z2345 48),Z3413⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3458,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z4049,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1494 32),(R u48 Z2387 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3658,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1027 u5 5),(R u36 Z1707 36),Z2610⟩,⟨⟨Z510,Z3825,Z510,Z510⟩,Z1216,(R u7 Z1976 7),Z2771⟩,⟨⟨(R u6 Z648 6),Z3939,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1371 u123 123),Z2259,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨(R u84 Z882 84),Z4074,(R u84 Z882 84),(R u84 Z882 84)⟩,(R Z1531 u96 96),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3710,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1060 6),Z1758,Z2639⟩,⟨⟨(R Z550 u44 44),Z3859,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1258 121),(R u57 Z2067 57),(R u56 Z2809 56)⟩,⟨⟨Z686,Z3961,Z686,Z686⟩,(R u84 Z1403 84),(R Z2297 u61 61),Z3327⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3577,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z931 84),Z4121,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u127 Z1579 127),(R u121 Z2525 121)⟩,⟨⟨Z440,Z3749,Z440,Z440⟩,(R u70 Z1100 70),Z1866,(R Z2721 u61 61)⟩,⟨⟨Z576,Z3895,Z576,Z576⟩,Z1296,(R (R Z2140 u44 44) u58 58),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3985,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1449,(R u48 Z2331 48),Z3376⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3615,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u84 Z995 84),Z4153,(R u84 Z995 84),(R u84 Z995 84)⟩,(R u1 Z1649 1),Z2571⟩,⟨⟨Z473,Z3783,Z473,Z473⟩,(R u71 Z1139 71),(R u6 Z1924 6),(R Z2752 u125 125)⟩,⟨⟨Z613,Z3917,Z613,Z613⟩,Z1333,(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4009,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1476 u125 125),Z2360,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3486,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z840,Z4056,Z840,Z840⟩,Z1500,Z2419⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3665,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1035,(R (R Z1741 u97 97) u100 100),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z519,Z3829,Z519,Z519⟩,(R u57 Z1226 57),(R u71 Z1988 71),Z2786⟩,⟨⟨Z656,Z3943,Z656,Z656⟩,Z1375,(R Z2273 u100 100),(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3530,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z4081,Z896,Z896⟩,(R u32 Z1536 32),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z408 65),Z3716,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u6 Z1073 6),Z1789,(R Z2645 u123 123)⟩,⟨⟨Z555,Z3863,Z555,Z555⟩,Z1269,(R u57 Z2076 57),Z2818⟩,⟨⟨(R u7 Z695 7),Z3967,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u84 Z1410 84),(R Z2302 u61 61),Z3335⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3582,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z939,Z4127,Z939,Z939⟩,(R u32 Z1593 32),Z2541⟩,⟨⟨Z451,Z3759,Z451,Z451⟩,Z1110,(R Z1876 u5 5),(R Z2726 u61 61)⟩,⟨⟨Z580,Z3899,Z580,Z580⟩,Z1303,Z2156,(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3993,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u61 61),Z2335,Z3384⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3619,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u84 Z1000 84),Z4160,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u1 Z1656 1),Z2579⟩,⟨⟨Z481,Z3789,Z481,Z481⟩,(R u71 Z1148 71),(R u70 Z1938 70),(R u56 Z2756 56)⟩,⟨⟨Z622,Z3921,Z622,Z622⟩,Z1343,(R (R Z2195 u44 44) u59 59),Z3098⟩,⟨⟨(R u1 Z800 1),Z4016,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1480 u125 125),Z2365,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3495,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z854,Z4061,Z854,Z854⟩,Z1514,(R u127 Z2424 127)⟩,⟨⟨(R u1 Z376 1),Z3674,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1043,(R Z1745 u100 100),Z2623⟩,⟨⟨Z525,Z3833,Z525,Z525⟩,(R u57 Z1234 57),(R u71 Z2000 71),Z2797⟩,⟨⟨(R u70 Z668 70),Z3949,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1381 32),Z2277,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z4087,Z913,Z913⟩,Z1545,(R u57 Z2502 57)⟩,⟨⟨Z424,Z3722,Z424,Z424⟩,Z1079,(R u36 Z1803 36),(R u84 Z2682 84)⟩,⟨⟨Z562,Z3873,Z562,Z562⟩,Z1275,(R u57 Z2083 57),Z2844⟩,⟨⟨(R u7 Z703 7),Z3973,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,Z2317,Z3351⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3595,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z980 84),Z4134,(R u84 Z980 84),(R u84 Z980 84)⟩,(R u32 Z1604 32),Z2560⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,(R u7 Z1120 7),Z1892,Z2738⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,(R Z1317 u122 122),(R (R Z2166 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u32 Z742 32),Z3997,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1457,(R u48 Z2340 48),Z3390⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3629,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1004,(R u36 Z1694 36),(R Z2588 u122 122)⟩,⟨⟨Z493,Z3803,Z493,Z493⟩,(R u71 Z1155 71),(R u70 Z1949 70),Z2760⟩,⟨⟨(R Z630 u69 69),Z3927,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1347 u59 59),Z2205,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4022,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1484 32),(R Z2377 u112 112),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z4029,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1491,(R u48 Z2383 48)⟩,⟨⟨Z315,Z3653,Z315,Z315⟩,Z1019,Z1701,Z2594⟩,⟨⟨Z504,Z3816,Z504,Z504⟩,(R u56 (R u32 Z1178 32) 56),(R u7 Z1971 7),(R u56 Z2767 56)⟩,⟨⟨(R u6 Z642 6),Z3934,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1362,(R (R Z2222 u105 105) u123 123),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z875 84),Z4070,(R u84 Z875 84),(R u84 Z875 84)⟩,(R Z1528 u96 96),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3706,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1055 u69 69),(R u36 Z1752 36),Z2632⟩,⟨⟨Z532,Z3841,Z532,Z532⟩,(R u121 Z1252 121),(R (R Z2061 u112 112) u120 120),(R Z2805 u120 120)⟩,⟨⟨(R u70 Z677 70),Z3958,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1391,Z2287,Z3322⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3572,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z926 84),Z4117,(R u84 Z926 84),(R u84 Z926 84)⟩,(R u127 Z1575 127),(R u121 Z2516 121)⟩,⟨⟨Z433,Z3739,Z433,Z433⟩,(R u70 Z1095 70),(R (R (R (R u36 Z1825 36) u40 40) u44 44) u52 52),Z2706⟩,⟨⟨Z573,Z3878,Z573,Z573⟩,(R Z1293 u58 58),Z2126,(R u127 Z2850 127)⟩,⟨⟨(R u71 Z717 71),Z3980,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1436,(R (R Z2328 u105 105) u125 125),Z3372⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3611,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z990 84),Z4148,(R u84 Z990 84),(R u84 Z990 84)⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z469,Z3778,Z469,Z469⟩,(R u7 Z1129 7),(R u6 Z1912 6),(R Z2748 u125 125)⟩,⟨⟨(R Z604 u5 5),Z3910,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1322,Z2183,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4004,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1466,Z2346,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z4052,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1496 32),(R u48 Z2389 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3660,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1028 u5 5),Z1710,Z2613⟩,⟨⟨Z512,Z3826,Z512,Z512⟩,(R u57 Z1220 57),(R u7 Z1977 7),Z2778⟩,⟨⟨(R u6 Z650 6),Z3940,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1372 u123 123),Z2265,(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3522,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z884 84),Z4075,(R u84 Z884 84),(R u84 Z884 84)⟩,(R Z1533 u96 96),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3712,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1063 6),Z1760,(R Z2641 u123 123)⟩,⟨⟨(R Z551 u44 44),Z3860,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1260 121),(R u57 Z2070 57),(R u56 Z2810 56)⟩,⟨⟨(R u7 Z688 7),Z3962,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1404,(R Z2299 u61 61),Z3328⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3578,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z933 84),Z4123,(R u84 Z933 84),(R u84 Z933 84)⟩,(R Z1581 u96 96),(R u121 Z2529 121)⟩,⟨⟨Z442,Z3756,Z442,Z442⟩,(R u70 Z1102 70),Z1869,(R Z2722 u61 61)⟩,⟨⟨Z577,Z3896,Z577,Z577⟩,Z1298,(R (R Z2141 u44 44) u58 58),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3986,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1450 u61 61),(R u48 Z2332 48),Z3378⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3616,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u84 Z996 84),Z4155,(R u84 Z996 84),(R u84 Z996 84)⟩,(R u1 Z1650 1),Z2573⟩,⟨⟨Z474,Z3784,Z474,Z474⟩,(R u71 Z1142 71),(R u6 Z1925 6),Z2753⟩,⟨⟨Z616,Z3918,Z616,Z616⟩,Z1334,(R Z2192 u44 44),(R u128 Z3095 128)⟩,⟨⟨Z792,Z4010,Z792,Z792⟩,(R Z1477 u125 125),Z2361,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z4057,Z845,Z845⟩,Z1506,(R u127 Z2420 127)⟩,⟨⟨Z368,Z3670,Z368,Z368⟩,Z1037,(R (R Z1742 u97 97) u100 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z521,Z3830,Z521,Z521⟩,(R u57 Z1229 57),(R u71 Z1993 71),Z2787⟩,⟨⟨(R u70 Z661 70),Z3944,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1376 32),(R (R Z2274 u100 100) u112 112),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3534,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z4083,Z898,Z898⟩,(R u32 Z1537 32),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z411 65),Z3718,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u6 Z1074 6),(R (R Z1794 u97 97) u100 100),(R Z2646 u123 123)⟩,⟨⟨Z556,Z3864,Z556,Z556⟩,Z1270,(R u57 Z2078 57),Z2819⟩,⟨⟨(R u7 Z697 7),Z3968,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1411,Z2304,Z3337⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3589,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z942,Z4129,Z942,Z942⟩,(R u32 Z1595 32),Z2547⟩,⟨⟨Z453,Z3760,Z453,Z453⟩,(R u7 Z1113 7),Z1880,Z2729⟩,⟨⟨Z581,Z3900,Z581,Z581⟩,Z1307,Z2158,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z732 71),Z3994,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1454 u61 61),Z2336,Z3385⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u84 Z1001 84),Z4165,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u1 Z1659 1),Z2580⟩,⟨⟨Z484,Z3791,Z484,Z484⟩,(R u71 Z1150 71),(R u70 Z1940 70),(R u56 Z2757 56)⟩,⟨⟨Z625,Z3922,Z625,Z625⟩,(R Z1344 u59 59),(R Z2196 u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),Z4017,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,Z2372,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3498,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z4063,Z863,Z863⟩,Z1516,(R u127 Z2425 127)⟩,⟨⟨(R u1 Z377 1),Z3675,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1045,Z1746,Z2624⟩,⟨⟨Z526,Z3835,Z526,Z526⟩,(R u57 Z1235 57),(R u71 Z2002 71),(R Z2800 u120 120)⟩,⟨⟨(R u70 Z670 70),Z3950,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1382 32),Z2278,Z3318⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨Z916,Z4088,Z916,Z916⟩,Z1546,(R u57 Z2503 57)⟩,⟨⟨Z425,Z3724,Z425,Z425⟩,(R u70 Z1086 70),(R (R (R (R u36 Z1820 36) u40 40) u44 44) u52 52),(R u84 Z2688 84)⟩,⟨⟨Z563,Z3874,Z563,Z563⟩,Z1277,Z2086,Z2845⟩,⟨⟨(R u7 Z704 7),Z3974,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u84 Z1421 84),(R (R Z2323 u105 105) u125 125),Z3352⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3596,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z981 84),Z4135,(R u84 Z981 84),(R u84 Z981 84)⟩,(R (R u32 Z1609 32) u64 64),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z460,Z3764,Z460,Z460⟩,(R u7 Z1122 7),(R (R Z1900 u69 69) u97 97),Z2739⟩,⟨⟨Z596,Z3904,Z596,Z596⟩,(R Z1318 u122 122),(R (R Z2167 u105 105) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u32 Z745 32),Z3998,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1459,(R u48 Z2341 48),Z3408⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3641,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1008,(R u36 Z1695 36),(R Z2589 u122 122)⟩,⟨⟨Z495,Z3805,Z495,Z495⟩,(R u71 Z1156 71),(R u70 Z1950 70),Z2762⟩,⟨⟨(R Z632 u69 69),Z3928,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1348 u59 59),Z2214,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4023,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1485 32),(R Z2378 u112 112),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3452,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z828 65),Z4030,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1492 32),(R u48 Z2384 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3654,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1022,(R u36 Z1704 36),Z2606⟩,⟨⟨Z506,Z3820,Z506,Z506⟩,(R u84 Z1190 84),(R u7 Z1973 7),(R u56 Z2768 56)⟩,⟨⟨(R u6 Z644 6),Z3935,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,Z2252,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3517,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z4071,Z878,Z878⟩,(R Z1529 u96 96),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3707,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1056 u69 69),(R u36 Z1754 36),Z2633⟩,⟨⟨Z533,Z3854,Z533,Z533⟩,(R u121 Z1255 121),(R (R (R Z2062 u100 100) u112 112) u120 120),Z2806⟩,⟨⟨(R u70 Z679 70),Z3959,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1394 32),Z2289,Z3323⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3574,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z928 84),Z4118,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u127 Z1576 127),(R u121 Z2519 121)⟩,⟨⟨Z434,Z3745,Z434,Z434⟩,(R u70 Z1097 70),Z1852,Z2716⟩,⟨⟨Z574,Z3879,Z574,Z574⟩,(R Z1294 u58 58),Z2135,(R Z2855 u120 120)⟩,⟨⟨(R u71 Z720 71),Z3983,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1440,Z2329,Z3373⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z992 84),Z4150,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u1 Z1644 1),Z2568⟩,⟨⟨Z471,Z3780,Z471,Z471⟩,(R u7 Z1130 7),(R u6 Z1915 6),(R Z2750 u125 125)⟩,⟨⟨Z610,Z3911,Z610,Z610⟩,Z1328,Z2185,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4005,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1468,Z2348,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3477,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z835 65),Z4053,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1497 32),Z2393⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3661,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1032,Z1718,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z513,Z3827,Z513,Z513⟩,(R u57 Z1223 57),(R u7 Z1978 7),Z2784⟩,⟨⟨(R u6 Z651 6),Z3941,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1373 u123 123),(R (R Z2270 u100 100) u112 112),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3524,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z886 84),Z4079,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1534,Z2488⟩,⟨⟨(R u65 Z402 65),Z3713,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u6 Z1069 6),Z1763,(R Z2642 u123 123)⟩,⟨⟨(R Z552 u44 44),Z3861,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1261 121),(R u57 Z2072 57),(R u56 Z2812 56)⟩,⟨⟨(R u7 Z691 7),Z3965,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1405,(R Z2300 u61 61),Z3331⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3579,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z935,Z4125,Z935,Z935⟩,(R u32 Z1589 32),(R u121 Z2532 121)⟩,⟨⟨Z443,Z3757,Z443,Z443⟩,(R u70 Z1103 70),(R Z1874 u5 5),(R Z2724 u61 61)⟩,⟨⟨Z578,Z3897,Z578,Z578⟩,Z1300,(R (R Z2143 u44 44) u58 58),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3987,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1451 u61 61),(R u48 Z2333 48),Z3380⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3617,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u84 Z998 84),Z4156,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u1 Z1653 1),Z2574⟩,⟨⟨Z477,Z3786,Z477,Z477⟩,(R u71 Z1144 71),(R Z1926 u40 40),(R u56 Z2754 56)⟩,⟨⟨Z618,Z3919,Z618,Z618⟩,Z1336,(R (R Z2193 u44 44) u59 59),(R u128 Z3096 128)⟩,⟨⟨(R u1 Z795 1),Z4011,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),Z2362,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3489,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z850,Z4058,Z850,Z850⟩,Z1512,Z2421⟩,⟨⟨(R u1 Z370 1),Z3671,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1039,(R (R Z1743 u97 97) u100 100),(R Z2620 u59 59)⟩,⟨⟨Z522,Z3831,Z522,Z522⟩,(R u57 Z1231 57),(R u71 Z1997 71),Z2788⟩,⟨⟨(R u70 Z664 70),Z3947,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,(R (R Z2275 u100 100) u112 112),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3539,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z4084,Z909,Z909⟩,(R u32 Z1539 32),(R u57 Z2497 57)⟩,⟨⟨(R Z417 u105 105),Z3719,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u6 Z1076 6),(R (R Z1795 u97 97) u100 100),Z2675⟩,⟨⟨Z557,Z3866,Z557,Z557⟩,Z1272,(R u57 Z2080 57),(R Z2832 u63 63)⟩,⟨⟨(R u7 Z700 7),Z3969,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u84 Z1415 84),Z2306,Z3339⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3591,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z950,Z4130,Z950,Z950⟩,(R u32 Z1598 32),Z2548⟩,⟨⟨Z454,Z3761,Z454,Z454⟩,(R u7 Z1116 7),Z1881,Z2732⟩,⟨⟨Z583,Z3901,Z583,Z583⟩,Z1309,Z2161,(R u57 Z2927 57)⟩,⟨⟨Z735,Z3995,Z735,Z735⟩,Z1455,Z2337,Z3386⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3623,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u84 Z1002 84),Z1661,Z2583⟩,⟨⟨Z487,Z3792,Z487,Z487⟩,(R u71 Z1152 71),(R u70 Z1941 70),Z2758⟩,⟨⟨(R Z627 u69 69),Z3925,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1345 u59 59),Z2201,Z3158⟩,⟨⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1482 32),Z2374,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3500,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z866 u20 20),Z4066,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1517,(R u127 Z2427 127)⟩,⟨⟨(R u1 Z379 1),Z3677,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1048,(R u36 Z1748 36),Z2626⟩,⟨⟨Z527,Z3837,Z527,Z527⟩,(R u121 Z1246 121),(R u71 Z2003 71),(R Z2801 u120 120)⟩,⟨⟨(R u70 Z673 70),Z3951,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1385,Z2280,Z3319⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3568,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z919 u20 20),Z4113,(R Z919 u20 20),(R Z919 u20 20)⟩,(R Z1560 u63 63),(R u57 Z2505 57)⟩,⟨⟨Z427,Z3733,Z427,Z427⟩,(R u70 Z1089 70),(R (R (R u36 Z1821 36) u40 40) u44 44),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z568,Z3875,Z568,Z568⟩,Z1283,Z2117,(R u127 Z2846 127)⟩,⟨⟨(R u7 Z706 7),Z3975,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1424 u96 96),(R (R Z2325 u105 105) u125 125),Z3353⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3599,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z984 84),Z4137,(R u84 Z984 84),(R u84 Z984 84)⟩,(R (R u32 Z1610 32) u64 64),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z463,Z3773,Z463,Z463⟩,(R u7 Z1124 7),(R (R Z1901 u69 69) u97 97),Z2742⟩,⟨⟨Z599,Z3907,Z599,Z599⟩,(R Z1319 u122 122),(R (R Z2168 u105 105) u122 122),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4001,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1460,(R u48 Z2342 48),Z3410⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3645,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1011,(R u36 Z1696 36),(R Z2591 u122 122)⟩,⟨⟨Z496,Z3806,Z496,Z496⟩,Z1158,(R u70 Z1951 70),(R u56 Z2764 56)⟩,⟨⟨Z633,Z3929,Z633,Z633⟩,Z1349,(R (R Z2217 u105 105) u123 123),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z814,Z4025,Z814,Z814⟩,Z1487,(R Z2379 u112 112),Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
